"""Process transport only. The native driver supplies a fresh generated task on stdin."""
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def not_started(program, cause):
    # The driver reads this line and this status.
    print(f"lean-gmir: cannot start {program}: {cause}", flush=True)
    return 125


def solver():
    """Start the solver of the toolchain one time. Lean starts the same file, next to its own program."""
    try:
        lean = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=ROOT, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, text=True, timeout=120)
    except (OSError, subprocess.TimeoutExpired):
        return 1
    if lean.returncode:
        return 1
    path = Path(lean.stdout.strip()) / "bin/cadical"
    try:
        status = subprocess.run([path, "--version"], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, timeout=20).returncode
    except OSError as error:
        return not_started(path, error.strerror)
    except subprocess.TimeoutExpired:
        return 1
    return not_started(path, f"exit status {status}") if status in (126, 127) else 0


def run():
    if sys.argv[1:] == ["solver"]:
        return solver()
    with tempfile.TemporaryDirectory(prefix="lean-gmir-") as directory:
        if sys.argv[1:2] == ["kernel"] and len(sys.argv) in (2, 3):
            path = Path(directory) / "Claim.lean"
            source = sys.stdin.buffer.read(262145)
            if not 0 < len(source) <= 262144:
                return 2
            path.write_bytes(source)
            cmd = ["lake", "env", "lean", str(path)]
            limit = int(sys.argv[2]) if len(sys.argv) == 3 else 90
            if limit < 1:
                return 2
        elif sys.argv[1:] == ["trust"]:
            cmd = ["lake", "env", "lean", "tests/Trust.lean"]
            limit = 120
        elif sys.argv[1:] == ["version"]:
            cmd = ["lake", "env", "lean", "--version"]
            limit = 120
        elif sys.argv[1:] == ["library"]:
            cmd = ["lake", "env", "leanchecker", "GMIR", "RegionCore", "AMDGCN"]
            limit = 1800
        else:
            return 2
        try:
            child = subprocess.Popen(cmd, cwd=ROOT, stdin=subprocess.DEVNULL, start_new_session=True)
        except OSError as error:
            return not_started(cmd[0], error.strerror)
        try:
            status = child.wait(timeout=limit)
            # A shell gives these two if it cannot start a program. LLVM would report them for Python.
            return not_started(cmd[0], f"exit status {status}") if status in (126, 127) else status
        except subprocess.TimeoutExpired:
            return 124
        finally:
            if child.poll() is None:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()


if __name__ == "__main__":
    sys.exit(run())
