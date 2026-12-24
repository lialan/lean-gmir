"""Recover the pilot rewrites from extracted XOR and AND/SUB windows."""
import argparse
from collections import Counter
from tempfile import NamedTemporaryFile
from pathlib import Path

from applications import BASELINE, JOINT as REGION, XOR as FIXTURE, digest as file_digest
from catalog import Graph, JOINT, XOR, bits, literal, obligations
from instances import check_joint, facts
from replay import binding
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
        job = dict(dag=dict(dag, guard=guard(w,m)))
        if model.get("status") == "refuted":
            job["witness"] = [binding(w,0), [model["value"], *q["lhs"]]]
        else:
            require(model == {"status":"proved"}, "inconclusive implication")
        jobs.append(job)

    # x XOR y differs from y iff x is nonzero. y = 0 satisfies every zero mask.
    other = dict(jobs[0]["dag"], outputs=[[["n",0,0],["in",1,w]]])
    jobs.append(dict(dag=other, witness=[binding(w,1),binding(w,0,z)]))
    manifest = issue(jobs) if resume is None else resume
    certs = replay(jobs, manifest)
    keep = []
    for job, c in zip(jobs, certs, strict=True):
        if c["status"] == "proved":
            require(registry[canonical(job["dag"])] == c["lemma"], "unregistered rewrite")
            keep.append(c["dag"])
        else:
            require(c["status"] == "refuted" and job.get("witness") == c["witness"]
                    and c["observed"]["guard"] and not c["observed"]["refines"], "bad refutation")
    require(len(keep) <= 1, "duplicate rewrite")
    return dict(evidence=manifest, retained=keep, counterexamples=len(certs)-len(keep))


def check_joint_variants(row, registry, resume=None):
    check_joint(row, "and_sub")
    x, c = row["inputs"]
    w = x["w"]
    mask, subtract = row["instrs"]
    inp = ["in",0,w]
    retained = mask["op"], w, [literal(w,int(c["const"],16)),inp]
    old = subtract["op"], w, [inp,retained]
    # Let a = x & c and b = x & ~c. Then x - a = b = x XOR a.
    # The two other operations give a and x. Choosing a and b nonempty
    # separates all three expressions and both output orders at once.
    inside = int(c["const"],16)
    outside = ((1 << w) - 1) ^ inside
    require(0 < inside < (1 << w) - 1, "expected a partial mask")
    model = (inside & -inside) | (outside & -outside)
    jobs = []
    for op in ("G_AND","G_OR","G_XOR"):
        new = op, w, [inp,retained]
        for left, right in [(retained,new),(new,retained)]:
            dag = Graph().dag([w], ["defined",w,0], [(retained,left),(old,right)])
            job = dict(dag=dag)
            if canonical(dag) not in registry:
                job["witness"] = [binding(w,model)]
            jobs.append(job)
    evidence = issue(jobs) if resume is None else resume
    certs = replay(jobs,evidence)
    keep = []
    for job, c in zip(jobs, certs, strict=True):
        if "witness" in job:
            require(c["status"] == "refuted" and c["witness"] == job["witness"], "wrong joint witness")
        else:
            require(c["status"] == "proved" and registry[canonical(c["dag"])] == c["lemma"],
                    "unregistered joint rewrite")
            keep.append(c["dag"])
    require(len(keep) == 1 and len(certs) == 6, "joint coverage")
    return dict(evidence=evidence, retained=keep, counterexamples=len(certs)-len(keep))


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
    result = check_joint_variants(stable, registry, old[key]["evidence"] if resume else None)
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
