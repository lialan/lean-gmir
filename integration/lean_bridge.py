"""Process transport only. The native driver supplies a fresh generated task on stdin."""
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run():
    with tempfile.TemporaryDirectory(prefix="lean-gmir-") as directory:
        if sys.argv[1:2] == ["kernel"] and len(sys.argv) in (2, 3):
            path = Path(directory) / "Claim.lean"
            source = sys.stdin.buffer.read(262145)
            if not 0 < len(source) <= 262144:
                return 2
            path.write_bytes(source)
            cmd = ["lake", "env", "lean", str(path)]
            limit = int(sys.argv[2]) if len(sys.argv) == 3 else 90
            if not 1 <= limit <= 90:
                return 2
        elif sys.argv[1:] == ["trust"]:
            cmd = ["lake", "env", "lean", "tests/Trust.lean"]
            limit = 120
        elif sys.argv[1:] == ["library"]:
            cmd = ["lake", "env", "leanchecker", "GMIR", "RegionCore", "AMDGCN"]
            limit = 1800
        else:
            return 2
        child = subprocess.Popen(cmd, cwd=ROOT, stdin=subprocess.DEVNULL, start_new_session=True)
        try:
            return child.wait(timeout=limit)
        except subprocess.TimeoutExpired:
            return 124
        finally:
            if child.poll() is None:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()


if __name__ == "__main__":
    sys.exit(run())
