"""Assess cold catalog measurements against the frozen provisional margins."""
from math import ceil, isfinite
import random
import statistics

from candidates import proof_identity
from catalog_timing import COUNTS, workload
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
        require(sorted(pair["order"]) == ["lean","oracle"], "incomplete pair")
        for arm in pair["order"]:
            for key in ("wallSeconds","maxProcessRSSKiB"):
                v = pair[arm][key]
                require(type(v) in (float,int) and isfinite(v) and v > 0, "invalid measurement")

    rng = random.Random(policy["seeds"][0])
    samples = [losses(rng.choices(pairs, k=len(pairs))) for _ in range(5000)]
    tail = round((1-policy["confidence"]) * len(samples) / 2)
    keys = ["maxThroughputLoss", "maxP95Increase", "maxPeakRSSIncrease"]
    results = {}
    for key, point, draws in zip(keys, losses(pairs), zip(*samples), strict=True):
        ordered = sorted(draws)
        lo, hi = ordered[tail], ordered[-tail-1]
        limit = policy[key]
        verdict = "outside" if lo > limit else "within" if hi <= limit else "inconclusive"
        results[key] = dict(estimate=point, interval=[lo,hi], limit=limit, verdict=verdict)
    return results


def run():
    report = load(OUT/"catalog-timing.json")
    policy = load(ROOT/"integration/policy.json")["comparison"]
    require(all(report[k] == v for k,v in proof_identity().items()) and
            report["policy"] == policy, "stale timing")
    require(report["results"].keys() == COUNTS.keys(), "missing catalog")
    output = {}
    for name, group in report["results"].items():
        expected = digest(workload(name))
        for p in group["pairs"]:
            require(p["oracle"]["workload"] == p["lean"]["workload"] == expected and
                    p["oracle"]["calls"] == group["count"] == COUNTS[name] and
                    p["lean"]["kernelProofs"] + p["lean"]["registryQueries"] == group["branches"],
                    "work mismatch")
        output[name] = assess(group["pairs"],policy)
    print(canonical(dict(scope="diagnostic cold processes only", results=output)).decode())


if __name__ == "__main__":
    run()
