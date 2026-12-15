"""Optional matched-work comparison. One fresh process per catalog and arm."""
from collections import Counter
import json
from math import ceil
import os
import random
import resource
import statistics
import subprocess
import sys
import time

from candidates import proof_identity, prove
from catalog import TOOL, pinned
from coverage_report import OUT, inventory
from paired import interval, lean
from worker import ROOT, canonical, checked_registry, digest, load, require

COUNTS = {"ordinary":1150, "joint":42, "candidate":318}


def workload(name):
    rows = [(r,ds) for r,ds in inventory()
            if (r["role"] if r["role"] in ("joint","candidate") else "ordinary") == name]
    require(len(rows) == COUNTS[name] and all(ds and all(ds) for _,ds in rows), "catalog domain")
    return rows


def oracle(name, rows):
    require(os.environ.get("GIRS_DIFFERENTIAL") == "1", "legacy solver disabled outside differential tests")
    sys.path.insert(0, str(TOOL))
    from girs import admission, joint, known, smt
    backend = smt.Z3Backend(timeout_ms=60000)
    start = time.perf_counter()
    if name == "ordinary":
        audit = []
        known.refresh(pinned(TOOL/"rules.json"), backend, None, audit)
        expected = [[r["id"],r["role"],None if r["role"] == "dnf" else r["clauses"][0],
                     r["widths"],"valid"] for r,_ in rows]
        require(canonical(audit) == canonical(expected), "different ordinary obligations")
    else:
        path = "rules" if name == "joint" else "candidates"
        records = pinned(TOOL/f"joint/{path}.json")["rules"]
        candidates = {digest(r):admission.decode(r) for r in records}
        for row,_ in rows:
            cand = candidates[row["record"]]
            widths = row["widths"]
            status, proofs, _ = joint.prove(cand, joint.Limits(), backend, [dict(widths)])
            require(status == "valid" and len(proofs) == 1 and proofs[0]["result"] == "unsat"
                    and canonical(proofs[0]["width_map"]) == canonical(widths), "joint disagreement")
    require(backend.calls == len(rows), "solver call count")
    return dict(seconds=time.perf_counter()-start, calls=backend.calls, version=backend.version)


def kernel(rows):
    start = time.perf_counter()
    registry = checked_registry()
    init = time.perf_counter() - start
    registered, pending = [], []
    for row, clauses in rows:
        for d in clauses:
            if canonical(d) in registry:
                registered.append((row["id"], row["widths"], row["role"], d))
            else:
                pending.append(d)
    result = lean(registered, 64, registry)
    start = time.perf_counter()
    proofs = prove(pending) if pending else []
    return dict(result, initSeconds=init, kernelSeconds=time.perf_counter()-start,
                kernelProofs=len(proofs), proofDigest=digest(proofs), registryQueries=len(registered))


def measure(arm, name):
    rows = workload(name)
    result = oracle(name, rows) if arm == "oracle" else kernel(rows)
    rss = max(resource.getrusage(who).ru_maxrss for who in
              (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
    print(json.dumps(dict(result, maxProcessRSSKiB=rss, workload=digest(rows))))


def compare(pairs, policy):
    times = {}
    summary = {}
    for arm in ("oracle","lean"):
        times[arm] = [p[arm]["wallSeconds"] for p in pairs]
        summary[arm] = dict(mean=statistics.mean(times[arm]),
                            p95=sorted(times[arm])[ceil(.95*len(pairs))-1])
    deltas = [a-b for a,b in zip(times["lean"], times["oracle"], strict=True)]
    summary["pairedWallDeltaCI"] = interval(deltas, policy["confidence"], policy["seeds"][0])
    return summary


def run():
    initial = proof_identity()
    threads = os.environ.setdefault("LEAN_NUM_THREADS", "2")
    path = OUT/"catalog-timing.json"
    path.unlink(missing_ok=True)
    policy = load(ROOT/"integration/policy.json")["comparison"]
    rng = random.Random(policy["seeds"][0])
    results = {}
    for name, count in COUNTS.items():
        rows = workload(name)
        expected = digest(rows)
        pairs = []
        for i in range(policy["minimumPairs"]):
            pair = dict(order=rng.sample(["oracle","lean"],2))
            for arm in pair["order"]:
                cmd = [sys.executable] + (["-S"] if arm == "lean" else []) + [__file__,arm,name]
                env = dict(os.environ, GIRS_DIFFERENTIAL="1" if arm == "oracle" else "0")
                start = time.perf_counter()
                result = json.loads(subprocess.check_output(cmd, cwd=ROOT, env=env))
                result["wallSeconds"] = time.perf_counter()-start
                require(result["workload"] == expected, "changed workload")
                pair[arm] = result
            pairs.append(pair)
            print(name,i,pair["oracle"]["wallSeconds"],pair["lean"]["wallSeconds"],flush=True)
        require(len({p["lean"]["proofDigest"] for p in pairs}) == 1, "proof mismatch")
        results[name] = dict(count=count,roles=Counter(r["role"] for r,_ in rows),
                             branches=sum(len(ds) for _,ds in rows), pairs=pairs,
                             summary=compare(pairs,policy))
    require(initial == proof_identity(), "checker changed during timing")
    path.write_bytes(canonical(dict(scope="cold processes, pinned scalar catalog only",
                                     **initial,leanThreads=int(threads),policy=policy,results=results)))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        run()
    else:
        measure(*sys.argv[1:])
