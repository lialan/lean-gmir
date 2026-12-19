"""Measure how the region path scales with the number of changed regions.

Run from the repository root. Each row is one fresh process and one JSON line.
Compare the growth between rows. Absolute times depend on the host.

    python3 -B -S tests/bench_regions.py
    python3 -B -S tests/bench_regions.py --shapes repeated --lean 32 256

`repeated` shares one statement and makes each region use the one before it.
`distinct` uses another constant in each region. `independent` shares one
statement between regions that do not use each other. `--lean` also runs the
command line tool with proof search and strict replay.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile
import time

import region_fixtures as fx

SHAPES = ("repeated", "distinct", "independent")
SIZES = (32, 64, 128, 256, 512, 1024)


def pair(shape, count):
    if shape != "independent":
        from test_regions import chain
        return chain(count, (lambda k: 15) if shape == "repeated" else (lambda k: 256 + k))
    old, new = [], []
    for k in range(count):
        last = f"%s{k - 1}" if k else "%x"
        # Different unchanged inputs keep the regions apart.
        for side in (old, new):
            side.append(f"%u{k} = G_ADD %y, #{256 + k}")
        old += [f"%a{k} = G_AND %u{k}, #255", f"%b{k} = G_AND %a{k}, #15", f"%c{k} = G_ADD %b{k}, #0"]
        new += [f"%c{k} = G_AND %u{k}, #15"]
        for side in (old, new):
            side.append(f"%s{k} = G_XOR {last}, %c{k}")
    return tuple(fx.block("\n".join(s), last) for s, last in ((old, f"%s{count - 1}"), (new, f"%s{count - 1}")))


def one(shape, count):
    """Every stage but Lean, in this process."""
    import region_capture as cap
    import region_replay
    from region_core import proofplan
    from test_region_repairs import case_of
    texts = [fx.module(dict(f=b)) for b in pair(shape, count)]
    start = time.perf_counter()
    case = case_of(texts)
    goals = {text for _, text in case.goals()}
    frontend = time.perf_counter() - start
    row = {k: round(v, 3) for k, v in case.clock.stages.items() if v is not None}
    # A tiny limit skips the solver and keeps the rest of the evidence.
    case = case_of(texts, bytes=1)
    case.settle({})
    times = {}

    def clocked(name, f):
        def run(*a, **kw):
            begin = time.perf_counter()
            try:
                return f(*a, **kw)
            finally:
                times[name] = times.get(name, 0) + 1000 * (time.perf_counter() - begin)
        return run
    proofplan.build = clocked("dag_build_ms", proofplan.build)
    proofplan.validate = clocked("dag_check_ms", proofplan.validate)
    core = region_replay.core
    core.check_function = clocked("binding_function_ms", core.check_function)
    core.check_binding = clocked("binding_instances_ms", core.check_binding)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for t in texts:
            cap.store(root, t.encode())
        clocked("evidence_ms", case.write)(root / "result", root)
        clocked("strict_replay_ms", core.prepare)(root / "result", region_replay.Adapter())
    import resource
    from regions import rss_bytes
    return dict(shape=shape, regions=len(case.regions), goals=len(goals), frontend_ms=round(1000 * frontend, 3), **row,
                **{k: round(v, 3) for k, v in times.items()}, peak_rss_bytes=rss_bytes(resource.getrusage(resource.RUSAGE_SELF)))


def lean(shape, count):
    with tempfile.TemporaryDirectory() as tmp:
        root, env = Path(tmp), dict(os.environ, GMIR_CACHE=str(Path(tmp) / "cache"))
        for name, body in zip(("a.mir", "b.mir"), pair(shape, count)):
            (root / name).write_text(fx.module(dict(f=body)))
        tool = fx.ROOT / ".lake/build/bin/gmir"
        times = []
        for args in (["diff", root / "a.mir", root / "b.mir", "--forward", "--output", root / "out"],
                     ["replay", "--evidence", root / "out", "--strict"]):
            begin = time.perf_counter()
            subprocess.run([tool, *args], check=True, env=env, capture_output=True)
            times.append(round(time.perf_counter() - begin, 3))
        stages = json.loads((root / "out/timing.jsonl").read_text().splitlines()[-1])
        local = json.loads((root / "out/report.json").read_text())["rewrites"]["local"]
    return dict(diff_s=times[0], strict_replay_s=times[1], prove_ms=stages["prove_ms"], lean_elab_ms=stages["lean_elab_ms"],
                requests=local["requests"], submitted=local["submitted"])


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("sizes", type=int, nargs="*", default=SIZES)
    parser.add_argument("--shapes", nargs="+", choices=SHAPES, default=SHAPES)
    parser.add_argument("--warm", type=int, default=5)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--one", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.one:
        print(json.dumps(one(args.shapes[0], args.sizes[0])))
        return
    print(json.dumps(dict(platform=platform.platform(), python=platform.python_version(), cpus=os.cpu_count(),
                          lean_threads=os.environ.get("LEAN_NUM_THREADS"), load=os.getloadavg())), flush=True)
    for shape in args.shapes:
        for size in args.sizes:
            runs = [json.loads(subprocess.run([sys.executable, "-B", "-S", __file__, str(size), "--one", "--shapes", shape],
                                              check=True, capture_output=True, text=True).stdout)
                    for _ in range(args.warm + 1)]
            warm = runs[1:] or runs
            row = {k: round(statistics.median(r[k] for r in warm), 1) if type(v) in (int, float) else v
                   for k, v in warm[0].items()}
            row.update(cold_frontend_ms=round(runs[0]["frontend_ms"], 1), warm_runs=len(runs) - 1)
            if args.lean:
                row["lean"] = lean(shape, size)
            print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()
