"""The kernel recheck of the compiled library that every proof and every replay uses, with its counters and limits.

proof.py calls it. It is one module, because the cache, the time limits and the process control change it often.
"""
import os
import subprocess
import time

import library_cache
from worker import LIBRARIES, LIBRARY_LIMIT, ROOT, run_tree


class Rejected(Exception):
    pass


# `library_reuse_*` counts the stored successes that replaced a library check. They are not checks.
# `library_replay_reuse_count` is the part of them in the replay of new certificates.
STATS = dict(lean_processes=0, library_check_count=0, library_check_ms=0, lean_elab_ms=0,
             library_reuse_count=0, library_reuse_ms=0, library_replay_reuse_count=0)


def count(field, start):
    STATS["lean_processes"] += 1
    STATS[field] += round(1000 * (time.monotonic() - start))


def check_library(source, *, replaying=False, reuse=False):
    """Recheck the compiled library in the kernel. Nothing that uses a library that fails is accepted.

    `leanchecker` rechecks only the declarations under the module prefixes that it gets. GMIR imports
    the behavior semantics and the divergence theorems from the separate library RegionCore, so both
    go to the same run. Tests can reuse a stored success (library_cache.py). Replay runs the
    check, unless `checked_results` asks for a reuse and both variables of the cache allow it.
    """
    modules = [*LIBRARIES, "AMDGCN"] if "import AMDGCN" in source else list(LIBRARIES)
    command, env = ["lake","env","leanchecker",*modules], {"LEAN_NUM_THREADS": "4", **os.environ}

    def recheck():
        start = time.monotonic()
        run = run_tree(command, cwd=ROOT, text=True, timeout=LIBRARY_LIMIT,
                       stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, env=env)
        if run.returncode:
            detail = " ".join(run.stderr.split())[-600:]
            raise (Rejected if replaying else RuntimeError)(
                f"library: the kernel recheck returned {run.returncode}: {detail}")
        STATS["library_check_count"] += 1
        count("library_check_ms", start)

    cached = (reuse and library_cache.replays()) if replaying else library_cache.directory() is not None
    if not cached:
        recheck()
        return
    start = time.monotonic()
    if library_cache.reuse(command, env, recheck):
        STATS["library_reuse_count"] += 1
        STATS["library_replay_reuse_count"] += replaying
        STATS["library_reuse_ms"] += round(1000 * (time.monotonic() - start))


def replay_limit(count):
    """Seconds for one replay process: the library check, then 90 s per proof at worst."""
    return LIBRARY_LIMIT + 120 + 90 * count
