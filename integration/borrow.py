"""Search the two unsigned overflow instructions for an extracted pair of roots."""
import argparse
import json
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path

from applications import BASELINE, CASES, OUT, digest
from replay import sample
from siblings import schedules, sibling, verify
from worker import call, canonical, issue, load, replay, require, unique


def extract(source):
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"roots.jsonl"
        subprocess.run([BASELINE, "-verify-machineinstrs", "-mtriple=amdgcn-amd-amdhsa",
                        "-mcpu=gfx1100", "-run-pass=gisel-synth-corpus", source,
                        "-gisel-synth-corpus-max-depth=1", "-gisel-synth-corpus-out="+str(path),
                        "-o", "/dev/null"], check=True, timeout=30)
        rows = [json.loads(line, object_pairs_hook=unique) for line in path.read_bytes().splitlines()]
        pairs = sibling.load_pairs([str(path)], max_siblings=1)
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


def search(source, saved=None):
    rows, pair = extract(source)
    x,y = bind(rows,pair)
    # The wrapped result agrees for both candidates. Only the flag distinguishes them.
    witness = [sample(32,0),sample(32,1 << 31)]
    results = {}
    for op in ("G_UADDO","G_USUBO"):
        args = (pair.inst.vw,pair.inst.expr,pair.sibs,(op,32,x,y),((op+"#1",1,x,y),),
                [[[1,1],[32,32]]])
        _, (dag,) = schedules(*args)
        jobs = [dict(dag=dag, samples=[witness])]
        obs, = call("evalBatch",jobs)
        row, = obs["rows"]
        prior = saved["results"][op] if saved is not None else None
        if row["refines"]:
            results[op] = verify(*args,saved=prior)
        else:
            evidence = issue(jobs) if prior is None else prior
            cert, = replay(jobs,evidence)
            require(cert["status"] == "refuted" and cert["observed"] == row, "unverified rejection")
            results[op] = evidence
    require("proofs" in results["G_USUBO"] and "body" in results["G_UADDO"], "borrow search")
    result = dict(source=digest(source), compiler=digest(BASELINE), rows=rows, results=results)
    if saved is not None:
        require(canonical(result) == canonical(saved), "changed sibling search")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    path = OUT/"borrow.json"
    if parser.parse_args().check:
        search(CASES/"borrow.mir",load(path))
    else:
        path.unlink(missing_ok=True)
        path.write_bytes(canonical(search(CASES/"borrow.mir")))
    print("Extracted subtraction and borrow, proved G_USUBO and refuted G_UADDO")
