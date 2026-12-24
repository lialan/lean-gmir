"""Check the subtraction theorem and its addition mutant on extracted sibling roots."""
import argparse
import json
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path

from applications import BASELINE, CASES, OUT, digest
from candidates import proof_identity, prove
from replay import binding
from symbolic_bits import Circuit, value
from vectors import lower_pairs, ops
from siblings import schedules, sibling, verify
from worker import canonical, issue, load, replay, require, unique


def capture(source):
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"roots.jsonl"
        subprocess.run([BASELINE, "-verify-machineinstrs", "-mtriple=amdgcn-amd-amdhsa",
                        "-mcpu=gfx1100", "-run-pass=gisel-synth-corpus", source,
                        "-gisel-synth-corpus-max-depth=1", "-gisel-synth-corpus-out="+str(path),
                        "-o", "/dev/null"], check=True, timeout=30)
        rows = [json.loads(line, object_pairs_hook=unique) for line in path.read_bytes().splitlines()]
        pairs = sibling.load_pairs([str(path)], max_siblings=1)
    return rows, pairs


def extract(source):
    rows, pairs = capture(source)
    pair, = [p for p in pairs if p.inst.expr[0] == "G_SUB" and p.sib[0] == "G_ICMP:ult"]
    return rows, pair


def bind(rows, pair):
    # load_pairs can merge occurrences and does not keep the second root's flags.
    (_, fn, primary, other), = pair.prov
    regs = list(pair.inst.regs)
    require(fn == "borrow" and regs == ["%2","%3"] and [primary,*other] == ["%4","%5"],
            "unexpected register binding")
    roots = [r for r in rows if r["root"] in (primary,*other)]
    sub, flag = roots
    require(sub["inputs"] == flag["inputs"] and [x["reg"] for x in sub["inputs"]] == regs and
            all(x["noundef"] is True and x["def"] == "G_FREEZE" and x["type"] == "i32"
                and x["w"] == 32 for x in sub["inputs"]), "unstable sibling inputs")
    for r, op, w, reg in zip(roots, ("G_SUB","G_ICMP"), (32,1), (primary,*other), strict=True):
        e = r["expr"]
        require(r["fn"] == fn and r["bb"] == e["bb"] == 0 and e["op"] == op and
                r["root"] == e["reg"] == reg and e["type"] == f"i{w}" and e["w"] == w and
                e["flags"] == [] and e["uses"] == 1 and e["args"] == [{"in":0},{"in":1}],
                "changed sibling observation")
    x, y = ("var",0), ("var",1)
    require(flag["expr"]["pred"] == "ult" and pair.inst.expr == ("G_SUB",32,x,y) and
            pair.sibs == (("G_ICMP:ult",1,x,y),) and pair.inst.vw == (32,32), "changed pair")
    return x,y


def borrow_witness(dag, saved):
    """Isolate a flag error in the last lane, preserving all wrapped results."""
    if saved is not None:
        cert, = saved["body"]["certificates"]
        return cert["witness"]
    widths = dag["inputs"]
    c = Circuit()
    words = [c.word(w) for w in widths]
    lanes = len(words) // 2
    goals = []
    for i, (x, y) in enumerate(zip(words[:lanes], words[lanes:], strict=True)):
        diff, borrow = c.add(x, y, sub=True)
        total, carry = c.add(x, y)
        goals.extend((c.equal(diff, total), borrow if i == lanes - 1 else -borrow, -carry))
    model = c.solve(c.all(goals), 50000)
    require(model is not None, "no borrow model")
    return [binding(len(word), value(model, word)) for word in words]


def check_borrow(source, saved=None):
    rows, pair = extract(source)
    x,y = bind(rows,pair)
    results = {}
    for op in ("G_UADDO","G_USUBO"):
        args = (pair.inst.vw,pair.inst.expr,pair.sibs,(op,32,x,y),((op+"#1",1,x,y),),
                [[[1,1],[32,32]]])
        prior = saved["results"][op] if saved is not None else None
        if op == "G_USUBO":
            results[op] = verify(*args,saved=prior)
        else:
            _, (dag,) = schedules(*args)
            witness = borrow_witness(dag, prior)
            jobs = [dict(dag=dag, witness=witness)]
            evidence = issue(jobs) if prior is None else prior
            cert, = replay(jobs,evidence)
            require(cert["status"] == "refuted" and cert["witness"] == witness, "unverified rejection")
            results[op] = evidence
    require("proofs" in results["G_USUBO"] and "body" in results["G_UADDO"], "borrow regression")
    result = dict(source=digest(source), compiler=digest(BASELINE), rows=rows, results=results)
    if saved is not None:
        require(canonical(result) == canonical(saved), "changed sibling evidence")
    return result


def vector_capture(source, op):
    require(op in ("G_USUBO","G_UADDO"), "unexpected borrow candidate")
    before, pair = extract(source)
    pattern = ("    %4:_(<2 x i16>) = G_SUB %2, %3\n"
               "    %5:_(<2 x i1>) = G_ICMP intpred(ult), %2(<2 x i16>), %3")
    text = source.read_text()
    require(text.count(pattern) == 1, "missing vector roots")
    with TemporaryDirectory() as tmp:
        target = Path(tmp)/"candidate.mir"
        replacement = f"    %4:_(<2 x i16>), %5:_(<2 x i1>) = {op} %2, %3"
        target.write_text(text.replace(pattern,replacement))
        after, _ = capture(target)
    return before, pair, after


def vector_dag(before, pair, after, op):
    # The consumer lifts both roots to scalar patterns. Recover their lane
    # counts from the original records and check the candidate independently.
    x, y = ("var",0), ("var",1)
    (_, fn, primary, others), = pair.prov
    require((fn,primary,others) == ("vector_borrow","%4",["%5"]) and
            pair.inst.lifted and not pair.inst.lift_scalars and pair.inst.vw == (16,16)
            and pair.inst.regs == ("%2","%3") and pair.inst.expr == ("G_SUB",16,x,y)
            and pair.sibs == (("G_ICMP:ult",1,x,y),), "wrong lifted sibling pair")
    inputs = before[2]["inputs"]
    require([i["reg"] for i in inputs] == ["%2","%3"] and
            all(i["def"] == "G_FREEZE" and i["noundef"] is True and i["lanes"] == 2 and
                i["w"] == 16 and i["type"] == "<2 x i16>" for i in inputs), "vector inputs")
    for rows, target in [(before,False),(after,True)]:
        names = ["G_FREEZE","G_FREEZE",op if target else "G_SUB",
                 op if target else "G_ICMP","G_ZEXT"]
        for i,(r,name) in enumerate(zip(rows,names,strict=True)):
            e = r["expr"]
            width = 1 if i == 3 else 16
            uses = 2 if i < 2 and not target else 1
            root = i in (2,3)
            require(r["fn"] == fn and r["bb"] == e["bb"] == 0 and
                    r["root"] == e["reg"] == f"%{i+2}" and e["op"] == name and
                    e["type"] == f"<2 x i{width}>" and e.get("lanes") == 2 and
                    e["w"] == width and e["flags"] == [] and e["uses"] == uses and
                    e["args"] == ([{"in":0},{"in":1}] if root else [{"in":0}]),
                    "changed vector observation")
            if root:
                require(r["inputs"] == inputs, "different vector operands")
                if target:
                    require(e.get("mi") == "%4" and e.get("res") == i-2, "wrong result slot")
                elif i == 3:
                    require(e["pred"] == "ult", "wrong vector predicate")
            else:
                src, = r["inputs"]
                w = 1 if i == 4 else 16
                require(src["reg"] == ("%5" if i == 4 else f"%{i}") and
                        src["def"] == (names[3] if i == 4 else "COPY") and
                        src["lanes"] == 2 and src["type"] == f"<2 x i{w}>" and
                        src["w"] == w, "wrong vector use")
    v, mask = ops.vec(2,16), ops.vec(2,1)
    flag, result = ("G_ICMP:ult",mask,x,y), (op+"#1",mask,x,y)
    pairs = [(("G_SUB",v,x,y),(op,v,x,y)), (flag,result),
             (("G_ZEXT",v,flag),("G_ZEXT",v,result))]
    return lower_pairs([v,v],pairs)[0]


def check_vector_borrow(source, saved=None):
    before, pair, good = vector_capture(source,"G_USUBO")
    other, _, bad = vector_capture(source,"G_UADDO")
    require(before == other, "different vector source")
    correct = vector_dag(before,pair,good,"G_USUBO")
    wrong = vector_dag(before,pair,bad,"G_UADDO")
    witness = borrow_witness(wrong, None if saved is None else saved["refutation"])
    jobs = [dict(dag=wrong,witness=witness)]
    refutation = issue(jobs) if saved is None else saved["refutation"]
    cert, = replay(jobs,refutation)
    require(cert["status"] == "refuted", "missing vector borrow refutation")
    initial = proof_identity()
    result = dict(**initial, source=digest(source), compiler=digest(BASELINE), before=before,
                  after=dict(G_USUBO=good,G_UADDO=bad), proofs=prove([correct]),
                  refutation=refutation)
    if saved is None:
        saved = dict(result,proofs=prove([correct]))
    require(canonical(saved) == canonical(result), "changed vector borrow")
    require(initial == proof_identity(), "checker changed during vector borrow replay")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check
    for name, run in [("borrow",check_borrow),("vector-borrow",check_vector_borrow)]:
        path = OUT / (name+".json")
        source = CASES / (name+".mir")
        if check:
            run(source,load(path))
        else:
            path.unlink(missing_ok=True)
            path.write_bytes(canonical(run(source)))
        print(name, "proved G_USUBO and refuted G_UADDO")
