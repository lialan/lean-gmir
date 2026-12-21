"""Compare one group of tests in the three modes of the library cache of the tests.

    python3 -B -S tests/bench_library_cache.py [module.Class.test ...]

The modes are: no cache (`off`), the first variable (`cache`) and both variables (`replay`). They run at the
same time, so they have the same machine load. In each mode every test has its own process, as in a stage
gate. The cache is empty at the start. The output has one JSON line for each mode: the wall time, the CPU
time of all processes and the number of `leanchecker` runs.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
VARIABLE, REPLAY = "GMIR_TEST_LIBRARY_CACHE", "GMIR_TEST_LIBRARY_CACHE_REPLAY"
# One function pair run and two proof searches. None of them has a time limit for a complete command.
GROUP = ("test_regions.Batch.test_counts", "test_cli_automatic.Automatic.test_search_failures",
         "test_cli_automatic.Automatic.test_noisy_attempt_does_not_truncate_batch")


def one(mode, names):
    with tempfile.TemporaryDirectory() as tmp:
        # This `lake` records each library check and runs the real command.
        tools, calls = Path(tmp) / "tools", Path(tmp) / "calls"
        tools.mkdir()
        calls.touch()
        fake = tools / "lake"
        fake.write_text(f'#!/bin/sh\nfor x in "$@"; do\n  if [ "$x" = leanchecker ]; then echo "$@" >> "{calls}"; fi\n'
                        f'done\nexec "{shutil.which("lake")}" "$@"\n')
        fake.chmod(0o755)
        env = {k: v for k, v in os.environ.items() if k not in (VARIABLE, REPLAY, "GMIR_CACHE")}
        env.update(PATH=f"{tools}:{os.environ['PATH']}", PYTHONPATH=str(ROOT / "tests"))
        if mode != "off":
            env[VARIABLE] = str(Path(tmp) / "cache")
        if mode == "replay":
            env[REPLAY] = "1"

        def run(name):
            start = time.monotonic()
            done = subprocess.run([sys.executable, "-B", "-S", "-m", "unittest", name], cwd=ROOT, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if done.returncode or "Ran 1 test" not in done.stdout:
                raise SystemExit(f"{mode}: {name} failed\n{done.stdout[-3000:]}")
            return round(time.monotonic() - start, 1)
        start = time.monotonic()
        with ThreadPoolExecutor(len(names)) as pool:
            seconds = dict(zip(names, pool.map(run, names), strict=True))
        used = resource.getrusage(resource.RUSAGE_CHILDREN)
        print(json.dumps(dict(mode=mode, wall_s=round(time.monotonic() - start, 1),
                              cpu_s=round(used.ru_utime + used.ru_stime, 1),
                              library_checks=len(calls.read_text().splitlines()), tests=seconds,
                              load=os.getloadavg()[0])))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--mode"]:
        one(sys.argv[2], sys.argv[3:])
    else:
        names = sys.argv[1:] or GROUP
        runs = [subprocess.Popen([sys.executable, "-B", "-S", __file__, "--mode", mode, *names])
                for mode in ("off", "cache", "replay")]
        sys.exit(max([run.wait() for run in runs], key=abs))
