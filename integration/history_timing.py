"""Compare empty and replayed SQL caches after the registry has been checked."""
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


def main():
    OUT.mkdir(exist_ok=True)
    path = OUT/"history-timing.json"
    path.unlink(missing_ok=True)
    policy = load(ROOT/"integration/policy.json")["comparison"]
    checker = identity()
    jobs = workload()
    start = perf_counter()
    registry = checked_registry()
    init = perf_counter() - start
    with TemporaryDirectory(dir=OUT) as tmp:
        result = measure(Path(tmp), jobs, registry, policy)
    require(identity() == checker, "checker changed")
    summary = {}
    for workers in [1, policy["workers"]]:
        pairs = [p for p in result["samples"] if p["workers"] == workers]
        deltas = [p["verified"]["seconds"] - p["empty"]["seconds"] for p in pairs]
        means = {arm:statistics.mean(p[arm]["seconds"] for p in pairs) for arm in ("empty","verified")}
        summary[str(workers)] = dict(meanSeconds=means, verifiedMinusEmptyCI=interval(
            deltas, policy["confidence"], policy["seeds"][0]))
        print(workers, "workers", summary[str(workers)])
    path.write_bytes(canonical(dict(result, checker=checker, policy=policy, workload=digest(jobs),
                                    registrySeconds=init, summary=summary,
                                    scope="warm registry, fresh worker processes, no candidate snapshot")))


if __name__ == "__main__":
    main()
