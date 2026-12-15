"""Repeat the frozen pilot search with fresh Lean requests in each arm."""
from concurrent.futures import ThreadPoolExecutor
import random
from time import perf_counter

from discover import PATH, joint_search, propose, run, search
from emit import joint, ordinary
from pilot import MANIFEST, OUT
from worker import ROOT, canonical, checked_registry, digest, identity, load, require


def recover(record, registry):
    row = record["window"]
    if "dropped" in record:
        (_, dag, mask), = [p for p in propose(row) if p[0] == record["dropped"]]
        result = search(dag, mask, registry)
    else:
        result = joint_search(row, registry)
    for key in ("retained", "counterexamples", "evidence"):
        require(canonical(result[key]) == canonical(record[key]), "changed search " + key)
    return result["evidence"]["body"]["certificates"]


def render(groups, selection):
    proved = [c for group in groups for c in group if c["status"] == "proved"]
    by_dag = {canonical(c["dag"]): c for c in proved}
    require(len(proved) == len(by_dag) == len(selection) == 9, "pilot search coverage")
    rows = []
    for name, widths, role, expected in selection:
        cert = by_dag.pop(canonical(expected["dag"]))
        require(canonical(cert) == canonical(expected), "pilot proof changed")
        rows.append([name, widths, role, cert])
    return [*ordinary(rows[:-1]), *joint(rows[-1])]


def schedule(records, policy):
    # Hold the window order fixed within a pair and vary it between pairs.
    keys = sorted(records)
    for seed in policy["seeds"]:
        rng = random.Random(seed)
        for pair in range(policy["minimumPairs"]):
            windows = rng.sample(keys, len(keys))
            for workers in rng.sample([1, policy["workers"]], 2):
                yield dict(seed=seed, pair=pair, workers=workers, windows=windows)


def main():
    path = OUT / "parallel.json"
    path.unlink(missing_ok=True)
    # Re-extract the pinned windows and replay both positive and negative results.
    run(resume=True)
    records = load(PATH)
    pilot = load(MANIFEST)
    require(digest(records) == pilot["discovery"], "stale pilot corpus")
    selection = pilot["selected"]["records"]
    reference = render([[row[-1] for row in selection]], selection)
    checker = identity()
    registry = checked_registry()
    policy = load(ROOT / "integration/policy.json")["comparison"]
    samples = []
    for trial in schedule(records, policy):
        batch = [records[key] for key in trial["windows"]]
        start = perf_counter()
        with ThreadPoolExecutor(max_workers=trial["workers"]) as pool:
            groups = list(pool.map(lambda r: recover(r, registry), batch))
        generated = render(groups, selection)
        elapsed = perf_counter() - start
        require(generated == reference, "changed matcher bytes")
        samples.append(dict(**trial, seconds=elapsed,
                            proofs=digest(groups), generated=digest(generated)))
    require(checker == identity() and records == load(PATH) and pilot == load(MANIFEST),
            "pilot changed during search")
    path.write_bytes(canonical(dict(scope="frozen XOR and joint windows only", samples=samples,
                                    checker=checker, corpus=digest(records), pilot=digest(pilot))))
    print(len(samples), "serial and parallel runs agreed on proofs, refutations and matcher bytes")


if __name__ == "__main__":
    main()
