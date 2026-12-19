"""Measure the incremental function check (row S02) through `gmir diff`.

Usage, from the repository root:
  python3 -S region-core/scripts/bench_chunks.py [--n 50000] [--warm 5] [--modes chunks,single] [--output FILE]
      [--work DIR] [--stages K]

Input: the long chain of tests/gmir/gen_chain.py N (N = 50000 gives 100,009 instructions)
through `llc` with the flags of identity.json, as test_region_alignment.py::test_long_inputs.
The edit sets the mask of the region in the middle from 15 to 7, as transport_probe.py does.

Four cases for each mode. Mode `chunks` sets GMIR_CHUNK_CACHE. Mode `single` is the default.
  first   the first proof. chunks: an empty cache.
  repeat  the same input again. chunks: the cache that `first` filled.
  edit    the edited input. chunks: a copy of the cache that `first` filled.
  replay  `gmir replay --evidence <output of first> --strict`. It reads no cache.
Trial 0 is the cold run. Then `--warm` more trials. Each trial starts each case from the same state.
All runs share GMIR_CACHE (the region proof cache), as bench_phase1.py does.

`--stages K` measures only the warm repeat of the chunk mode: one `first` run fills both caches, then K
`repeat` runs. For each stage of timing.jsonl the output gives the median over the K runs, and the
remainder: the wall time of the command minus the sum of the stages.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import time

from bench_phase1 import FIXTURES, GMIR, ROOT, measure

sys.path.insert(0, str(ROOT / "integration"))
from regions import STAGES  # noqa: E402

WORK = Path.home() / "gmir/p2-work/chunks"


def inputs(folder, n):
    identity = json.loads((FIXTURES / "identity.json").read_text())
    text = subprocess.check_output([sys.executable, "-S", ROOT / "tests/gmir/gen_chain.py", str(n)], text=True)
    if text.count("G_CONSTANT i32 15") != 1:
        raise RuntimeError("the chain has no single mask 15")
    pairs = {}
    for name, body in (("base", text), ("edit", text.replace("G_CONSTANT i32 15", "G_CONSTANT i32 7"))):
        directory = folder / name
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "input.mir").write_text(body)
        for out, passes in (("before.mir", "none"), ("after.mir", "amdgpu-postlegalizer-combiner")):
            subprocess.run(["llc", *identity["flags"], "-run-pass=" + passes, "input.mir", "-o", out],
                           cwd=directory, check=True)
        pairs[name] = directory / "before.mir", directory / "after.mir"
    pairs["n"] = n
    return pairs


def diff(pair, out, env):
    shutil.rmtree(out, ignore_errors=True)
    row = measure([GMIR, "diff", *pair, "--forward", "--output", out], env=env)
    report = json.loads((out / "report.json").read_text())
    function = report["functions"]["long_chain"]
    timing = json.loads((out / "timing.jsonl").read_text().splitlines()[-1])
    return dict(row, status=function["status"], reason=function.get("reason"),
                instructions=function["beforeInstructions"], leanMs=(function["function"] or {}).get("leanMs"),
                axioms=(function["function"] or {}).get("axioms"),
                transport=(function["function"] or {}).get("transport"), composeMs=timing["compose_ms"],
                timing=timing)


def stages(folder, pairs, base, count, output):
    """The warm repeat of the chunk mode, K times. Medians of the stages and of the remainder."""
    cache = folder / "stages-cache"
    shutil.rmtree(cache, ignore_errors=True)
    env = dict(base, GMIR_CHUNK_CACHE=str(cache))
    first = diff(pairs["base"], folder / "stages-first", env)
    runs = []
    for trial in range(count):
        row = diff(pairs["base"], folder / "stages-repeat", env)
        if row["status"] != "PROVED" or row["transport"]["built"] != 1:
            raise RuntimeError("the warm repeat is not PROVED with only FnTop built")
        row.update(trial=trial, load=os.getloadavg())
        runs.append(row)
        print(json.dumps(row), flush=True)
    names = [k for k in STAGES if any(r["timing"].get(k) is not None for r in runs)]
    for r in runs:
        r["stageSumMs"] = sum(r["timing"][k] or 0 for k in names)
        r["remainderMs"] = round(1000 * r["wallSeconds"]) - r["stageSumMs"]
        r["outsideVerifyMs"] = round(1000 * r["wallSeconds"]) - r["timing"]["verify_wall_ms"]
    median = {k: statistics.median(r["timing"][k] or 0 for r in runs) for k in names}
    for k in ("leanMs", "stageSumMs", "remainderMs", "outsideVerifyMs"):
        median[k] = statistics.median(r[k] for r in runs)
    median["wallMs"] = statistics.median(round(1000 * r["wallSeconds"]) for r in runs)
    median["verify_wall_ms"] = statistics.median(r["timing"]["verify_wall_ms"] for r in runs)
    result = dict(n=pairs["n"], count=count, first=first, runs=runs, median=median, stages=names)
    output.write_text(json.dumps(result, indent=1, default=str))
    print(json.dumps(median), flush=True)


def replay(out, env):
    row = measure([GMIR, "replay", "--evidence", out, "--strict"], env=env)
    return dict(row, status="ACCEPTED")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--n", type=int, default=50000)
    parser.add_argument("--warm", type=int, default=5)
    parser.add_argument("--modes", default="chunks,single")
    parser.add_argument("--output", type=Path, default=WORK / "s02.json")
    parser.add_argument("--stages", type=int, default=0, metavar="K")
    parser.add_argument("--work", type=Path, default=WORK)
    args = parser.parse_args()
    folder = args.work / f"bench-n{args.n}"
    folder.mkdir(parents=True, exist_ok=True)
    pairs = inputs(folder, args.n)
    base = {k: v for k, v in os.environ.items() if k != "GMIR_CHUNK_CACHE"}
    base["GMIR_CACHE"] = str(folder / "proofs")
    if args.stages:
        return stages(folder, pairs, base, args.stages, args.output)
    results = dict(n=args.n, warm=args.warm, start=time.strftime("%Y-%m-%dT%H:%M:%S"), runs=[],
                   leanThreads=os.environ.get("LEAN_NUM_THREADS", "4"), cpus=os.cpu_count())
    for mode in args.modes.split(","):
        warm, trial = args.warm, 0
        while trial <= warm:
            cache, copy = folder / f"{mode}-cache", folder / f"{mode}-cache-edit"
            shutil.rmtree(cache, ignore_errors=True)
            env = dict(base, GMIR_CHUNK_CACHE=str(cache)) if mode == "chunks" else base
            rows = dict(first=diff(pairs["base"], folder / f"{mode}-first", env))
            rows["repeat"] = diff(pairs["base"], folder / f"{mode}-repeat", env)
            if mode == "chunks":
                shutil.rmtree(copy, ignore_errors=True)
                shutil.copytree(cache, copy)
                env = dict(base, GMIR_CHUNK_CACHE=str(copy))
            rows["edit"] = diff(pairs["edit"], folder / f"{mode}-edit", env)
            rows["replay"] = replay(folder / f"{mode}-first", base)
            for case, row in rows.items():
                row.update(mode=mode, case=case, trial=trial, cold=trial == 0, load=os.getloadavg())
                results["runs"].append(row)
                print(json.dumps(row), flush=True)
            if trial == 0 and max(r["wallSeconds"] for r in rows.values()) > 300:
                warm = min(warm, 2)
            results[f"{mode}Warm"] = warm
            args.output.write_text(json.dumps(results, indent=1, default=str))
            trial += 1
    results["end"] = time.strftime("%Y-%m-%dT%H:%M:%S")
    args.output.write_text(json.dumps(results, indent=1, default=str))
    print("results:", args.output)


if __name__ == "__main__":
    main()
