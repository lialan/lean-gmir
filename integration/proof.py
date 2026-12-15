"""Portable evidence for a single rewrite. Replay never invokes search."""
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path

from mir import Invalid, Unsupported, evaluate, lower, parse, sample
from worker import HEADER, ROOT, call, canonical, digest, toolchain


def dependencies():
    files = [*sorted((ROOT/"GMIR").glob("*.lean"))]
    files += [ROOT/f for f in ("GMIR.lean", "Main.lean", "AMDGCN.lean", "lean-toolchain",
                               "lakefile.toml", "lake-manifest.json", "integration/worker.py",
                               "integration/mir.py", "integration/proof.py", "integration/cli.py")]
    return dict(header=HEADER, lean=toolchain(), files={
        str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files})


def local_step(nodes, src, dst):
    if src == dst:
        return "sameValue"
    if src[0] != "n":
        return None
    op, widths, args = nodes[src[1]]
    if len(widths) != 1:
        return None
    w, = widths
    neutral = {"G_ADD":0, "G_SUB":0, "G_OR":0, "G_XOR":0, "G_AND":(1 << w)-1, "G_MUL":1}
    if op in neutral:
        lit = ["lit", w, format(neutral[op], f"0{(w+3)//4}x")]
        if args == [dst, lit]:
            return "neutralRight"
        if op != "G_SUB" and args == [lit, dst]:
            return "neutralLeft"
    return None


def trials(widths):
    # These rows only propose witnesses. The kernel checks the exact assignment.
    def binding(w, n):
        mask = (1 << w)-1
        def hx(v):
            return format(v & mask, f"0{(w+3)//4}x")
        if n is None:
            return ["poison", hx(0), hx(0)]
        return [hx(n), hx(~n), hx(n)]

    for n in (0, 1, -1, 17, None):
        yield [binding(w, n) for w in widths]
    for i,w in enumerate(widths):
        for n in (1, -1, 1 << (w-1), None):
            yield [binding(v, n if j == i else 0) for j,v in enumerate(widths)]


def search(names, dag):
    registry = call("capabilities", [])["checked"]
    if dag in registry:
        return dict(registry=registry.index(dag))
    steps = [local_step(dag["nodes"], s, t) for s,t in dag["outputs"]]
    if all(steps):
        return dict(steps=steps)
    rows = list(trials(dag["inputs"]))
    for row, result in zip(rows, evaluate(dag, rows), strict=True):
        if result["guard"] and not result["refines"]:
            i = next(i for i,(s,t) in enumerate(result["outputs"]) if s != "poison" and s != t)
            return dict(witness=dict(zip(names,row,strict=True)), observed=result, output=i)
    return None


def statement(dag):
    return f'''import GMIR
open GMIR

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def rewrite : Rule := gmir% r#"
{json.dumps(dag, indent=2)}
"#

def proposition : Prop := rewrite.Valid
'''


class Rejected(Exception):
    pass


def demand(ok):
    if not ok:
        raise Rejected("inconsistent or stale evidence")


def proof_source(names, dag, proof):
    # No Lean snippets from the input or certificate are ever executed.
    demand(type(proof) is dict)
    source = statement(dag)
    if proof.keys() == {"registry"}:
        index = proof["registry"]
        demand(type(index) is int and 0 <= index < 100000)
        source += f"""
theorem verified : rewrite.Valid :=
  (checkedRules[{index}]'(by decide)).proof
"""
    elif proof.keys() == {"steps"}:
        steps = proof["steps"]
        demand(type(steps) is list and len(steps) == len(dag["outputs"]))
        source += """
theorem verified : rewrite.Valid := by
  intro e _ _ o h
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with """ + " | ".join(["rfl"] * len(steps)) + "\n"
        for step in steps:
            demand(step in ("sameValue","neutralLeft","neutralRight"))
            if step == "sameValue":
                source += "  · exact sameValue _\n"
            else:
                source += f"  · simp only [Expr.eval]\n    exact {step} _ _ _ (by decide)\n"
    else:
        demand(proof.keys() == {"witness", "observed", "output"})
        row = sample(names, dag, proof["witness"])
        observed, = evaluate(dag, [row])
        i = proof["output"]
        demand(type(i) is int and 0 <= i < len(dag["outputs"]))
        demand(canonical(proof["observed"]) == canonical(observed) and observed["guard"])
        s,t = observed["outputs"][i]
        demand(s != "poison" and s != t)
        source += "\ndef witness : Assignment := Id.run do\n  let a := Assignment.empty\n"
        for j,(w,(v,z,o)) in enumerate(zip(dag["inputs"], row, strict=True)):
            val = ".poison" if v == "poison" else f".val 0x{v}"
            source += f"""  let a := Assignment.bind a {w} {j}
    ⟨{val}, ⟨0x{z}, 0x{o}⟩, by unfold Facts.Contains; decide⟩
"""
        source += f"""  return a

theorem verified : ¬rewrite.Valid :=
  witness.refute rewrite {i} (by decide) (by decide) (by decide)
"""
    return source + '''
open Lean
run_cmd do
  let axs ← collectAxioms ``verified
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (Json.mkObj [("checked", toJson (axs.map Name.toString))]).compress
'''


def kernel(source, *, replaying=False):
    subprocess.run(["lake","env","leanchecker","GMIR"], cwd=ROOT, check=True,
                   stdout=subprocess.DEVNULL, timeout=180)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"Replay.lean"
        path.write_text(source)
        run = subprocess.run(["lake","env","lean",str(path)], cwd=ROOT, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
        if replaying and run.returncode == 1 and "error:" in run.stdout:
            raise Rejected("Lean rejected proof: " + run.stdout[:1200])
        if run.returncode:
            raise RuntimeError(f"Lean returned {run.returncode}: {run.stdout[:1200]}")
        report = json.loads(run.stdout)
        if type(report) is not dict or report.keys() != {"checked"} or type(report["checked"]) is not list:
            raise RuntimeError("missing kernel report")
        return sorted(report["checked"])


def certify(text, names, dag, proof):
    source = proof_source(names, dag, proof)
    body = dict(format=1, dependencies=dependencies(), rewrite=text, inputs=names, dag=dag,
                status="REFUTED" if "witness" in proof else "PROVED", proof=proof,
                lean=digest(source))
    return source, body


def replay(data):
    try:
        package = parse(data.decode())
        demand(canonical(package) + b"\n" == data)
        demand(type(package) is dict and package.keys() == {"body","sha256"})
        body = package["body"]
        demand(type(body) is dict and digest(body) == package["sha256"])
        text = body["rewrite"]
        demand(type(text) is str)
        names, dag = lower(text)
        source, expected = certify(text, names, dag, body["proof"])
        expected["axioms"] = body["axioms"]
        demand(canonical(expected) == canonical(body))
    except (KeyError, Invalid, Unsupported, UnicodeError, RecursionError) as e:
        raise Rejected("invalid evidence") from e
    demand(kernel(source, replaying=True) == expected["axioms"])
    return dict(status=body["status"], replay="ACCEPTED", proof=body["proof"])
