"""Reconstruct the first 29 concrete obligations independently of the consumer."""
import argparse
import json
import subprocess

from catalog import PIN, obligations
from worker import LIBRARIES, LIBRARY_LIMIT, ROOT, call, canonical, digest, load, require, toolchain


def cohort():
    registry = call("capabilities", [])["checked"]
    rows = [dict(id=name, widths=widths, dag=dag, index=registry.index(dag))
            for name, widths, role, dag in obligations()
            if role == "dnf" and all(op in ("G_AND", "G_OR", "G_XOR")
                                     for op, _, _ in dag["nodes"])]
    require(len(rows) == len({r["index"] for r in rows}) == 29 and
            len({r["id"] for r in rows}) == 7, "logic cohort changed")
    return rows


def audit(rows):
    # Only the catalog prefix is needed. A compiled index is a suggestion.
    # Lean checks definitional equality with the separately decoded statement.
    source = """import GMIR.Catalog
import GMIR.Quote
open GMIR Lean
"""
    for i, row in enumerate(rows):
        source += f'''
def rule{i} : Rule := gmir% r#"{canonical(row["dag"]).decode()}"#
theorem verified{i} : rule{i}.Valid := (catalog[{row["index"]}]'(by decide)).proof
run_cmd do
  let axs ← collectAxioms ``verified{i}
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
  IO.println (toJson ({i}, axs.map Name.toString)).compress
'''
    output = subprocess.check_output(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                                     input=source, text=True, timeout=90)
    allowed = set(load(ROOT/"integration/policy.json")["allowedAxioms"])
    proofs = []
    for i, (row, line) in enumerate(zip(rows, output.splitlines(), strict=True)):
        index, axioms = json.loads(line)
        require(index == i and set(axioms) <= allowed, "wrong logic proof")
        proofs.append(dict(**row, theorem=f"verified{i}", axioms=sorted(axioms)))
    return source, proofs


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    lean = toolchain()
    subprocess.run(["lake", "env", "leanchecker", *LIBRARIES], cwd=ROOT, check=True, timeout=LIBRARY_LIMIT)
    source, proofs = audit(cohort())
    report = dict(consumer=PIN, lean=lean, source=digest(source), proofs=proofs)
    out = ROOT/".build"
    out.mkdir(exist_ok=True)
    for filename, content in [("Logic.lean",source.encode()), ("logic.json",canonical(report))]:
        path = out/filename
        if args.check:
            require(path.read_bytes() == content, "changed " + filename)
        else:
            path.write_bytes(content)
    print(len(proofs), "concrete logic theorems checked")
