"""The on-disk proof cache. Every certificate from it is replayed again."""
import fcntl
import os
from pathlib import Path
import tempfile
import time

from ..canon import canonical, loads, require

class ProofCache:
    """Certificates by checker sources and statement. A hit compares the DAG.

    A lock file marks a proof in progress, so a second process waits for it.
    """

    def __init__(self, root, checker_deps):
        self.root = None if root is None else Path(root) / "v2" / checker_deps
        self.hits = self.misses = self.waits = 0
        self.held = []
        self.memory = {}

    def path(self, key):
        return self.root / (key + ".cert")

    def get(self, key, dag, *, premises=None, timeout=600):
        """Return the stored record. On a miss the caller owns the lock."""
        if self.root is None:
            self.misses += 1
            return None
        self.root.mkdir(parents=True, exist_ok=True)
        end, waited = time.monotonic() + timeout, False
        while True:
            if self.path(key).is_file():
                record = loads(self.path(key).read_bytes())
                if (record.get("key") != key or canonical(record.get("dag")) != canonical(dag)
                        or canonical(record.get("premises")) != canonical(premises)):
                    # Even a key collision must preserve the statement and its premises.
                    self.misses += 1
                    return None
                self.hits += 1
                return record
            try:
                handle = os.open(self.root / (key + ".lock"), os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
            except FileExistsError:
                if self.stale(key):
                    continue
                if not waited:
                    self.waits += 1
                    waited = True
                require(time.monotonic() < end, "proof cache lock timeout")
                time.sleep(0.05)
                continue
            fcntl.flock(handle, fcntl.LOCK_EX)
            self.held.append((key, handle))
            self.misses += 1
            return None

    def stale(self, key):
        """Remove a lock whose owner exited. The owner holds a kernel lock."""
        lock = self.root / (key + ".lock")
        try:
            handle = os.open(lock, os.O_WRONLY)
        except FileNotFoundError:
            return True
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            return False
        else:
            if time.time() - os.fstat(handle).st_mtime < 1:
                # The owner may sit between creating and locking the file.
                return False
            lock.unlink(missing_ok=True)
            return True
        finally:
            os.close(handle)

    def put(self, key, dag, status, certificate, *, premises=None):
        """Store a decisive result. An open result depends on the budget."""
        if self.root is None or status not in ("PROVED", "REFUTED"):
            return
        data = canonical(dict(key=key, dag=dag, premises=premises, status=status, certificate=certificate))
        handle, name = tempfile.mkstemp(dir=self.root)
        with os.fdopen(handle, "wb") as out:
            out.write(data)
        os.replace(name, self.path(key))

    def release(self):
        for key, handle in self.held:
            (self.root / (key + ".lock")).unlink(missing_ok=True)
            os.close(handle)
        self.held = []
