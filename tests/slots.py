"""One limit for the parallel jobs of all test processes on this machine.

A job holds a slot, which is a lock on one of `GMIR_TEST_JOBS` files (default 16) in a directory that all
processes of the user share. So two groups that run at the same time do not add their jobs. A slot ends with
its process.

`each`, tests/run_groups.py with `--slots`, and docs/phase26/measure.py take the slots. A test that starts several
commands at the same time uses `each` and no pool of its own.

`python3 tests/slots.py COMMAND..` runs a command in a slot. The command is one job: `each` then runs its
parts one after the other, and `slot` takes no second slot. So no job waits while it holds a slot.
"""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import fcntl
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time

HELD = "GMIR_TEST_SLOT"
HERE = threading.local()     # The slot of this thread.


def limit():
    count = int(os.environ.get("GMIR_TEST_JOBS", 16))
    if count < 1:
        raise ValueError("GMIR_TEST_JOBS")
    return count


def held():
    """The slot that this command or this thread already has, or None."""
    return int(os.environ[HELD]) if HELD in os.environ else getattr(HERE, "slot", None)


def try_lock(file):
    try:
        fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return True
    except BlockingIOError:
        return False


@contextmanager
def slot(directory=None, stopped=None):
    """Hold one slot. In a command or in a thread that has a slot, use that one. `stopped` ends the wait: no slot, None."""
    if held() is not None:
        yield held()
        return
    directory = Path(directory or Path(tempfile.gettempdir()) / f"gmir-test-slots-{os.getuid()}")
    directory.mkdir(mode=0o700, exist_ok=True)
    # Only one waiter scans the slots. A worker finishing a job cannot
    # immediately take the next free slot ahead of that waiter.
    with (directory / "admission").open("a") as gate:
        if stopped is None:
            fcntl.flock(gate, fcntl.LOCK_EX)
        else:
            while not try_lock(gate):
                if stopped():
                    yield None
                    return
                time.sleep(0.05)
        delay = 0.001
        while stopped is None or not stopped():
            for k in range(limit()):
                with (directory / str(k)).open("a") as file:
                    if not try_lock(file):
                        continue
                    gate.close()
                    HERE.slot = k
                    try:
                        yield k
                    finally:
                        HERE.slot = None
                    return
            time.sleep(delay)
            delay = min(0.05, delay * 1.3)
    yield None


def each(function, items):
    """Return the result for each item. The calls run at the same time, each one in a slot."""
    items = list(items)
    if not items or held() is not None:
        return [function(x) for x in items]

    def job(x):
        with slot():
            return function(x)
    # Extra threads would just poll the same lock files.
    with ThreadPoolExecutor(min(limit(), len(items))) as pool:
        return list(pool.map(job, items))


if __name__ == "__main__":
    with slot() as number:
        sys.exit(subprocess.run(sys.argv[1:], env={**os.environ, HELD: str(number)}).returncode)
