"""One limit for the parallel jobs of all test processes on this machine.

A job holds a slot, which is a lock on one of `GMIR_TEST_JOBS` files (default 16) in a directory that all
processes of the user share. So two groups that run at the same time do not add their jobs. A slot ends with
its process.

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
import time

HELD = "GMIR_TEST_SLOT"


def limit():
    count = int(os.environ.get("GMIR_TEST_JOBS", 16))
    if count < 1:
        raise ValueError("GMIR_TEST_JOBS")
    return count


@contextmanager
def slot(directory=None):
    """Hold one slot. In a command that has a slot, use that one."""
    if HELD in os.environ:
        yield int(os.environ[HELD])
        return
    directory = Path(directory or Path(tempfile.gettempdir()) / f"gmir-test-slots-{os.getuid()}")
    directory.mkdir(mode=0o700, exist_ok=True)
    while True:
        for k in range(limit()):
            with (directory / str(k)).open("w") as file:
                try:
                    fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    continue
                yield k
                return
        time.sleep(0.1)


def each(function, items):
    """Return the result for each item. The calls run at the same time, each one in a slot."""
    items = list(items)
    if HELD in os.environ:
        return [function(x) for x in items]

    def job(x):
        with slot():
            return function(x)
    with ThreadPoolExecutor(max(1, len(items))) as pool:
        return list(pool.map(job, items))


if __name__ == "__main__":
    with slot() as number:
        sys.exit(subprocess.run(sys.argv[1:], env={**os.environ, HELD: str(number)}).returncode)
