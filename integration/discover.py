"""Recover the pilot rewrites from extracted XOR and AND/SUB windows."""
import argparse
from collections import Counter
from tempfile import NamedTemporaryFile
from pathlib import Path

from applications import BASELINE, JOINT as REGION, XOR as FIXTURE, digest as file_digest
from catalog import Graph, JOINT, XOR, bits, literal, obligations
from instances import check_joint, facts
from replay import sample
from worker import ROOT, call, canonical, checked_registry, digest, issue, load, replay, require

PATH = ROOT / ".build/discovery.json"


def propose(row):
    expr = row["expr"]
    w = expr["w"]
    require(expr["op"] == "G_XOR" and not expr["flags"] and expr["args"] == [{"in":0},{"in":1}]
            and len(row["inputs"]) == 2 and all(v["w"] == w and v["type"] == f"s{w}"
            for v in [expr, *row["inputs"]]), "unsupported XOR window")
    for dropped, operand in enumerate(row["inputs"]):
        z = int(operand["zero"], 16)
        if not z:
            continue
        require(z < 1 << w and not z & int(operand["one"], 16), "invalid mask")
        # Canonical binder 0 is always the retained operand.
        x, y = ["in",0,w], ["in",1,w]
        args = [y,x] if dropped == 0 else [x,y]
        dag = dict(inputs=[w,w], nodes=[["G_XOR",[w],args]], outputs=[[["n",0,0],x]])
        yield dropped, dag, z


def guard(w, mask):
    if mask == (1 << w) - 1:
        return ["zero",w,1]
    return ["required",w,1,bits(w,mask)]


def search(dag, z, registry, resume=None):
    w = dag["inputs"][0]
    masks = [z] + [z ^ (1 << i) for i in range(w) if z >> i & 1]
    # Seek countermodels to the implication from each weaker mask to zero.
    queries = [dict(width=w, lhs=[bits(w,m),bits(w,0)], rhs=[bits(w,-1),bits(w,0)])
               for m in masks]
    jobs = []
    for q, model, m in zip(queries, call("implies",queries), masks, strict=True):
        samples = []
        if model.get("status") == "refuted":
            samples = [[sample(w,0), [model["value"], *q["lhs"]]]]
        else:
            require(model == {"status":"proved"}, "inconclusive implication")
        jobs.append(dict(dag=dict(dag,guard=guard(w,m)), samples=samples))

    # The alternate replacement needs its own checked counterexample.
    other = dict(jobs[0]["dag"], outputs=[[["n",0,0],["in",1,w]]])
    jobs.append(dict(dag=other, samples=[[sample(w,1),sample(w,0,z)]]))
    manifest = issue(jobs) if resume is None else resume
    certs = replay(jobs, manifest)
    bank = []
    for job, c in zip(jobs, certs, strict=True):
        if c["status"] == "proved":
            require(registry[canonical(job["dag"])] == c["lemma"], "unregistered rewrite")
        else:
            require(c["status"] == "refuted" and job["samples"] == [c["witness"]]
                    and c["observed"]["guard"] and not c["observed"]["refines"], "bad feedback")
            bank.append(c["witness"])

    # Reuse all checked witnesses in a second enumeration. Try both operands.
    candidates = [jobs[0]["dag"], other]
    evals = call("evalBatch",[dict(dag=d,samples=bank) for d in candidates])
    keep = [d for d,result in zip(candidates,evals,strict=True)
            if not any(r["guard"] and not r["refines"] for r in result["rows"])]
    proved = [c["dag"] for c in certs if c["status"] == "proved"]
    require(keep == proved and len(keep) <= 1, "feedback or minimization mismatch")
    return dict(evidence=manifest, retained=keep, counterexamples=len(bank))


def joint_search(row, registry, resume=None):
    check_joint(row, "and_sub")
    x, c = row["inputs"]
    w = x["w"]
    mask, subtract = row["instrs"]
    inp = ["in",0,w]
    retained = mask["op"], w, [literal(w,int(c["const"],16)),inp]
    old = subtract["op"], w, [inp,retained]
    # Try the bitwise replacements and both assignments to the live users.
    jobs = []
    for op in ("G_AND","G_OR","G_XOR"):
        new = op, w, [inp,retained]
        for left, right in [(retained,new),(new,retained)]:
            dag = Graph().dag([w], ["defined",w,0], [(retained,left),(old,right)])
            jobs.append(dict(dag=dag, samples=[[sample(w,17)]]))
    evidence = issue(jobs) if resume is None else resume
    certs = replay(jobs,evidence)
    bank = [c["witness"] for c in certs if c["status"] == "refuted"]
    results = call("evalBatch",[dict(j,samples=bank) for j in jobs])
    keep = []
    for c, result in zip(certs,results,strict=True):
        require(len(result["rows"]) == len(bank), "missing feedback")
        rejected = any(r["guard"] and not r["refines"] for r in result["rows"])
        require(rejected == (c["status"] == "refuted"), "joint feedback mismatch")
        if not rejected:
            require(registry[canonical(c["dag"])] == c["lemma"], "unregistered joint rewrite")
            keep.append(c["dag"])
    require(len(keep) == 1 and len(bank) == 5, "joint coverage")
    return dict(evidence=evidence, retained=keep, counterexamples=len(bank))


def run(resume=False):
    registry = checked_registry()
    expected = Counter(canonical(d) for name,_,_,d in obligations() if name in (XOR,JOINT))
    path = PATH
    old = load(path) if resume else {}
    records = {}
    for row in facts(FIXTURE, False, BASELINE):
        if row["expr"]["w"] not in (8,16,32,64):
            continue
        for dropped, dag, z in propose(row):
            key = digest([row,dropped])
            require(key not in records, "duplicate window")
            result = search(dag, z, registry, old[key]["evidence"] if resume else None)
            records[key] = dict(result, window=row, dropped=dropped)
    regions = facts(REGION, True, BASELINE)
    stable, = [r for r in regions if r["fn"] == "and_sub"]
    unstable, = [r for r in regions if r["fn"] == "and_sub_not_noundef"]
    require(unstable["inputs"][0]["defined"] is False, "unstable negative control")
    key = digest(stable)
    result = joint_search(stable, registry, old[key]["evidence"] if resume else None)
    records[key] = dict(result,window=stable)
    compiler = file_digest(BASELINE)
    for record in records.values():
        record["compiler"] = compiler
    selected = Counter(canonical(d) for r in records.values() for d in r["retained"])
    require(len(records) == 13 and selected == expected, "unexpected discovery coverage")
    if resume:
        require(canonical(records) == canonical(old), "stale discovery results")
    else:
        with NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
            tmp.write(canonical(records))
        Path(tmp.name).replace(path)
    print(len(records), "windows,", selected.total(), "recovered,",
          sum(r["counterexamples"] for r in records.values()), "replayed counterexamples")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--resume", action="store_true")
    run(parser.parse_args().resume)
