#!/usr/bin/env python3
"""Measure the Lean check of the function theorem for functions with N diamonds in a row.

    diamonds.py CHECKOUT [--once] N..

CHECKOUT is a built tree, so the same script measures the baseline and the current tree. The program prints one JSON
line for each N, with the wall time and the CPU time of two Lean runs. Compare the CPU time: the wall time also depends
on the other jobs of the host. With --once record one kernel check per size.
"""
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time

if len(sys.argv) < 3:
    sys.exit(__doc__)
ROOT = Path(sys.argv[1]).resolve()
counts = sys.argv[2:]
once = counts[0] == "--once"
if once:
    counts = counts[1:]
if not counts:
    sys.exit(__doc__)
sys.path[:0] = [str(ROOT / "tests"), str(ROOT / "region-core/tests")]
import region_fixtures as fx  # noqa: E402
import region_program  # noqa: E402
from region_core.canon import loads  # noqa: E402
from test_region_compose import diamonds  # noqa: E402


def child_cpu():
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    return used.ru_utime + used.ru_stime


def measure(n, tmp):
    for side, new in (("before", False), ("after", True)):
        (tmp / f"{side}.mir").write_text(fx.module(dict(diamonds=diamonds(n, new))))
    out = tmp / f"diamonds{n}"
    run = subprocess.run([ROOT / ".lake/build/bin/gmir", "diff", tmp / "before.mir", tmp / "after.mir", "--forward",
                          "--output", out], cwd=ROOT, capture_output=True, text=True)
    if run.returncode:
        sys.exit(f"gmir diff failed for {n} diamonds:\n{run.stdout}{run.stderr}")
    result = json.loads((out / "report.json").read_text())["functions"]["diamonds"]
    if (result["status"], result["scope"], result["function"]["status"]) != ("PROVED", "Function", "PROVED"):
        sys.exit(f"no function proof for {n} diamonds")
    path, = out.glob("evidence/*")
    graphs = {s: loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
    records = loads((path / "instances.json").read_bytes())["instances"]
    jobs = {x["certificate"]: ((path / x["certificate"]).read_bytes(), (path / x["rewrite"]).read_bytes())
            for x in records}
    row = dict(diamonds=n, status=result["status"], load=round(os.getloadavg()[0], 1), wall=[], cpu=[])
    for _ in range(1 if once else 2):
        start, cpu = time.monotonic(), child_cpu()
        region_program.check(loads((path / "composition.json").read_bytes()), graphs, jobs,
                             contract=loads((path / "contract.json").read_bytes()))
        row["wall"].append(round(time.monotonic() - start, 1))
        row["cpu"].append(round(child_cpu() - cpu, 1))
    print(json.dumps(row), flush=True)


with tempfile.TemporaryDirectory() as folder:
    for count in counts:
        measure(int(count), Path(folder))
