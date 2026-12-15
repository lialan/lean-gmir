"""Paired AArch64 regression measurements on the historical corpus."""
import argparse
from collections import Counter
from math import isfinite
from pathlib import Path
import random
import time

from applications import BASELINE, digest
from catalog import PIN, TOOL, pinned
from coverage_report import OUT
from ordinary_check import check
from worker import ROOT, canonical, load, require
from girs import measure, targets


def inputs(root, manifest):
    files = manifest["files"]
    require(len(files) == len(set(files.values())) == 33, "missing or duplicated input")
    families = {}
    for name, fingerprint in files.items():
        role, project, unit = Path(name).parts
        require(role in ("discovery", "validation", "heldout") and
                families.setdefault(project, role) == role, "split leakage")
        require(digest(root/name) == fingerprint, "changed input " + name)
    require(Counter(families.values()) == dict(discovery=3, validation=3, heldout=3),
            "missing family")
    return files


def compare(pair, allowed):
    off, on = pair["off"], pair["historical"]
    for result in (off, on):
        require(result["rc"] == 0 and type(result["seconds"]) in (int,float) and
                isfinite(result["seconds"]) and result["seconds"] > 0 and
                result["insns"] >= 0 and result["code_bytes"] >= 0, "incomplete compilation")
    require(off["fallback"] == on["fallback"], "changed fallback")
    require(not off.get("passed") and set(on.get("passed", {})) <= allowed, "unexpected rule")
    require(all(0 < n <= on.get("matched", {}).get(k, 0)
                for k,n in on.get("passed", {}).items()), "invalid firing count")
    return {k:on[k] - off[k] for k in ("insns", "code_bytes")}


def summarize(samples, files, repetitions, allowed):
    expected = {(i, name) for i in range(repetitions) for name in files}
    deltas, observations, firings = {}, {}, Counter()
    for sample in samples:
        name = sample["file"]
        key = sample["pair"], name
        require(key in expected, "unexpected or duplicate sample")
        expected.remove(key)
        pair = sample["runs"]
        deltas[name] = compare(pair, allowed)
        state = [{k:r.get(k) for k in ("insns","code_bytes","fallback","matched","passed")}
                 for r in (pair["off"], pair["historical"])]
        require(observations.setdefault(name, state) == state, "unstable output " + name)
        if sample["pair"] == 0:
            firings.update(pair["historical"].get("passed", {}))
    require(not expected and firings, "missing run or inactive combiner")
    return deltas, firings


def run(root):
    path = OUT/"mibench-results.json"
    path.unlink(missing_ok=True)
    manifest = load(ROOT/"integration/mibench.json")
    files = inputs(root, manifest)
    policy = load(ROOT/"integration/policy.json")["comparison"]
    check()
    profile = pinned(TOOL/"targets/AArch64.json")
    allowed = set(profile["baseline"]["order"])
    compiler = digest(BASELINE)
    target = targets.get("AArch64")
    target.measure_code_bytes = True
    seed = policy["seeds"][0]
    rng = random.Random(seed)
    samples = []
    for i in range(policy["minimumPairs"]):
        for name in rng.sample(sorted(files), len(files)):
            order = rng.sample(["off","historical"], 2)
            pair = {}
            for arm in order:
                start = time.monotonic()
                result = measure.compile_ll(str(BASELINE), target, str(root/name),
                                            synth=arm == "historical")
                pair[arm] = dict(result, seconds=time.monotonic()-start)
            samples.append(dict(file=name, pair=i, order=order, runs=pair))
    deltas, firings = summarize(samples, files, policy["minimumPairs"], allowed)
    require(compiler == digest(BASELINE) and files == inputs(root, manifest), "changed workload")
    report = dict(scope="historical AArch64 replay only", seed=seed, pin=PIN, binary=compiler,
                  inventory=digest(OUT/"inventory.json"), manifest=manifest,
                  flags=target.ll_flags + ["-verify-machineinstrs"],
                  enabled=measure.synth_flags(target), selection=profile["baseline"],
                  samples=samples, deltas=deltas, firings=dict(firings))
    path.write_bytes(canonical(report))
    print(len(samples), "pairs,", sum(firings.values()), "guard passes per repetition")
    for role in ("discovery","validation","heldout"):
        rows = [v for k,v in deltas.items() if k.startswith(role+"/")]
        print(role, len(rows), "files,", sum(r["insns"] for r in rows), "instructions,",
              sum(r["code_bytes"] for r in rows), "bytes delta")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    run(parser.parse_args().root.resolve())
