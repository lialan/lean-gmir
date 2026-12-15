"""Compare empty and replayed SQL caches after the registry has been checked."""
import argparse
from math import isfinite
from pathlib import Path
import random
import statistics
from tempfile import TemporaryDirectory
from time import perf_counter

from history import OUT, run, workload
from paired import interval
from worker import ROOT, canonical, checked_registry, digest, identity, load, require


def measure(directory, jobs, registry, policy):
    rng = random.Random(policy["seeds"][0])
    reference = None
    samples = []
    for i in range(policy["minimumPairs"]):
        for workers in rng.sample([1, policy["workers"]], 2):
            db = directory / f"{i}-{workers}.db"
            # Populate a separate database before randomizing the two timed arms.
            warm, _ = run(db, jobs, registry, workers)
            require([r["status"] for r in warm] == ["proved"]*(len(jobs)-3)+["refuted"]*3,
                    "unexpected verdicts")
            if reference is None:
                reference = warm
            require(warm == reference, "changed warmup")
            order = rng.sample(["empty", "verified"], 2)
            pair = dict(pair=i, workers=workers, order=order)
            for arm in order:
                path = db if arm == "verified" else db.with_suffix(".empty")
                start = perf_counter()
                results, counts = run(path, jobs, registry, workers)
                elapsed = perf_counter() - start
                require(results == reference, "changed replay")
                hits = counts["hits"] if arm == "verified" else counts["verified"]
                require(counts["logical"] == len(jobs) and
                        hits == counts["replayed"] == len(set(map(digest, jobs))) and
                        counts["hits"] + counts["verified"] == hits, "incorrect cache state")
                pair[arm] = dict(seconds=elapsed, **counts)
            samples.append(pair)
    return dict(certificates=digest(reference), certificateBytes=len(canonical(reference)), samples=samples)


def duration(seconds):
    require(type(seconds) is float and isfinite(seconds) and seconds > 0, "invalid timing")
    return seconds


def validate(result, reference, counts, policy):
    rng = random.Random(policy["seeds"][0])
    schedule = [(i, workers, rng.sample(["empty", "verified"], 2))
                for i in range(policy["minimumPairs"])
                for workers in rng.sample([1, policy["workers"]], 2)]
    samples = []
    require(len(result["samples"]) == len(schedule), "incomplete timing")
    for sample, (i, workers, order) in zip(result["samples"], schedule, strict=True):
        row = dict(pair=i, workers=workers, order=order)
        for arm in order:
            # Timeouts are recorded but disqualify a clean timing comparison.
            require(counts[arm]["timeouts"] == 0, "timeout on replay")
            row[arm] = dict(counts[arm], seconds=duration(sample[arm]["seconds"]))
        samples.append(row)
    expected = dict(certificates=digest(reference), certificateBytes=len(canonical(reference)),
                    samples=samples)
    require(canonical(result) == canonical(expected), "changed evidence, cache state or schedule")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check
    OUT.mkdir(exist_ok=True)
    path = OUT/"history-timing.json"
    if not check:
        path.unlink(missing_ok=True)
    policy = load(ROOT/"integration/policy.json")["comparison"]
    checker = identity()
    jobs = workload()
    start = perf_counter()
    registry = checked_registry()
    init = perf_counter() - start
    with TemporaryDirectory(dir=OUT) as tmp:
        directory = Path(tmp)
        if check:
            saved = load(path)
            result = {k:saved[k] for k in ("certificates","certificateBytes","samples")}
            init = duration(saved["registrySeconds"])
        else:
            result = measure(directory, jobs, registry, policy)
        db = directory / "reference.db"
        reference, empty = run(db, jobs, registry, 1)
        resumed, verified = run(db, jobs, registry, 1)
        require(reference == resumed and [r["status"] for r in reference] ==
                ["proved"]*(len(jobs)-3)+["refuted"]*3, "changed reference verdicts")
        validate(result, reference, dict(empty=empty, verified=verified), policy)
    require(identity() == checker, "checker changed")
    summary = {}
    for workers in [1, policy["workers"]]:
        pairs = [p for p in result["samples"] if p["workers"] == workers]
        deltas = [p["verified"]["seconds"] - p["empty"]["seconds"] for p in pairs]
        means = {arm:statistics.mean(p[arm]["seconds"] for p in pairs) for arm in ("empty","verified")}
        summary[str(workers)] = dict(meanSeconds=means, verifiedMinusEmptyCI=interval(
            deltas, policy["confidence"], policy["seeds"][0]))
    report = canonical(dict(result, checker=checker, policy=policy, workload=digest(jobs),
                            registrySeconds=init, summary=summary,
                            scope="warm registry, fresh worker processes, no candidate snapshot"))
    if check:
        require(path.read_bytes() == report, "stale timing or changed summary")
    else:
        path.write_bytes(report)
    for workers, stats in summary.items():
        print(workers, "workers", stats)


if __name__ == "__main__":
    main()
