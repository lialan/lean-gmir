"""Assess cold catalog measurements against the frozen provisional margins."""
from collections import Counter
from math import ceil, isfinite
import random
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


def check_group(name, group, rows, policy, rng, replay):
    expected = digest(rows)
    branches = sum(len(ds) for _,ds in rows)
    roles = Counter(r["role"] for r,_ in rows)
    require(group["count"] == len(rows) == COUNTS[name] and
            group["branches"] == branches and group["roles"] == roles, "catalog domain")
    pairs = group["pairs"]
    require(len(pairs) == policy["minimumPairs"], "wrong number of pairs")
    requirements = (ROOT/"integration/requirements.txt").read_text().splitlines()
    pending = 269 if name == "candidate" else 0
    require(replay["kernelProofs"] == pending and replay["registryQueries"] == branches - pending,
            "unexpected proof coverage")
    for p in pairs:
        require(p["order"] == rng.sample(["oracle","lean"],2), "changed pair order")
        oracle, lean = p["oracle"], p["lean"]
        require("z3-solver==" + oracle["version"] in requirements, "oracle version")
        require(oracle["workload"] == lean["workload"] == expected and
                oracle["calls"] == len(rows), "work mismatch")
        for key in ("kernelProofs", "registryQueries", "proofDigest", "certificateBytes"):
            require(canonical(lean[key]) == canonical(replay[key]), "changed " + key)
    require(canonical(group["summary"]) == canonical(compare(pairs, policy)), "changed timing summary")


def run():
    report = load(OUT/"catalog-timing.json")
    policy = load(ROOT/"integration/policy.json")["comparison"]
    initial = proof_identity()
    require(all(report[k] == v for k,v in initial.items()) and
            report["policy"] == policy, "stale timing")
    require(report["results"].keys() == COUNTS.keys(), "missing catalog")
    output = {}
    rng = random.Random(policy["seeds"][0])
    # The timing runner shares one RNG across catalogs. JSON sorts the keys.
    for name in COUNTS:
        group = report["results"][name]
        rows = workload(name)
        # Agreement across repetitions would also accept the same forged digest in every pair.
        check_group(name, group, rows, policy, rng, kernel(rows))
        output[name] = assess(group["pairs"],policy)
    require(initial == proof_identity(), "checker changed during timing replay")
    print(canonical(dict(scope="diagnostic cold processes only", results=output)).decode())


if __name__ == "__main__":
    run()
