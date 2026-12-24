"""Assess cold catalog measurements against the frozen provisional margins."""
from collections import Counter
from math import ceil, isfinite
import os
import statistics

from candidates import proof_identity
from catalog_timing import COUNTS, compare, kernel, workload
from coverage_report import OUT
from worker import ROOT, canonical, digest, load, require


def losses(pairs):
    def arm(name):
        times = sorted(p[name]["wallSeconds"] for p in pairs)
        memory = max(p[name]["maxProcessRSSKiB"] for p in pairs)
        return statistics.mean(times), times[ceil(.95 * len(times))-1], memory

    a, b, c = arm("oracle")
    x, y, z = arm("lean")
    return 1 - a/x, y/b - 1, z/c - 1


def assess(pairs, policy):
    require(len(pairs) >= policy["minimumPairs"], "missing pairs")
    for pair in pairs:
        require(pair["order"] == ["oracle","lean"], "incomplete pair")
        for arm in pair["order"]:
            for key in ("wallSeconds","maxProcessRSSKiB"):
                v = pair[arm][key]
                require(type(v) in (float,int) and isfinite(v) and v > 0, "invalid measurement")

    individual = [losses([pair]) for pair in pairs]
    keys = ["maxThroughputLoss", "maxP95Increase", "maxPeakRSSIncrease"]
    results = {}
    for key, point, values in zip(keys, losses(pairs), zip(*individual), strict=True):
        lo, hi = min(point, *values), max(point, *values)
        limit = policy[key]
        verdict = "outside" if lo > limit else "within" if hi <= limit else "inconclusive"
        results[key] = dict(estimate=point, observedRange=[lo,hi], limit=limit, verdict=verdict)
    return results


def check_group(name, group, rows, policy, replay):
    expected = digest(rows)
    branches = sum(len(ds) for _,ds in rows)
    roles = Counter(r["role"] for r,_ in rows)
    require(len(rows) == COUNTS[name] and
            canonical([group["count"],group["branches"],group["roles"]]) ==
            canonical([len(rows),branches,roles]), "catalog domain")
    pairs = group["pairs"]
    require(len(pairs) == policy["minimumPairs"], "wrong number of pairs")
    requirements = (ROOT/"integration/requirements.txt").read_text().splitlines()
    pending = 269 if name == "candidate" else 0
    require(replay["kernelProofs"] == pending and replay["registryQueries"] == branches - pending,
            "unexpected proof coverage")
    for p in pairs:
        require(p["order"] == ["oracle","lean"], "changed pair order")
        oracle, lean = p["oracle"], p["lean"]
        for arm, fields in [(oracle, ["seconds"]),
                            (lean, ["seconds","initSeconds","replaySeconds","kernelSeconds"])]:
            phases = [arm.get(k) for k in fields]
            require(all(type(t) in (int,float) and isfinite(t) and t > 0 for t in phases)
                    and sum(phases) <= arm["wallSeconds"], "invalid phase time")
        require("z3-solver==" + oracle["version"] in requirements, "oracle version")
        require(oracle["workload"] == lean["workload"] == expected and
                type(oracle["calls"]) is int and oracle["calls"] == len(rows), "work mismatch")
        for key in ("kernelProofs", "registryQueries", "proofDigest", "certificateBytes"):
            require(canonical(lean[key]) == canonical(replay[key]), "changed " + key)
    require(canonical(group["summary"]) == canonical(compare(pairs, policy)), "changed timing summary")


def run():
    report = load(OUT/"catalog-timing.json")
    policy = load(ROOT/"integration/policy.json")["comparison"]
    initial = proof_identity()
    threads = int(os.environ.setdefault("LEAN_NUM_THREADS", "2"))
    expected = dict(scope="cold processes, pinned scalar catalog only", **initial,
                    leanThreads=threads, policy=policy, results=report["results"])
    require(threads > 0 and canonical(report) == canonical(expected), "stale timing")
    require(report["results"].keys() == COUNTS.keys(), "missing catalog")
    output = {}
    for name in COUNTS:
        group = report["results"][name]
        rows = workload(name)
        # Agreement across repetitions would also accept the same forged digest in every pair.
        check_group(name, group, rows, policy, kernel(rows))
        output[name] = assess(group["pairs"],policy)
        for arm in ("oracle","lean"):
            mean = group["summary"][arm]["mean"]
            output[name][arm] = dict(**group["summary"][arm], obligationsPerSecond=len(rows)/mean)
    require(initial == proof_identity(), "checker changed during timing replay")
    print(canonical(dict(scope="diagnostic cold processes only", results=output)).decode())


if __name__ == "__main__":
    run()
