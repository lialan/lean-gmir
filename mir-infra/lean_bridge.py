"""Process transport only. The native driver supplies a fresh generated task on stdin."""
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = b"import GMIR\nimport GMIR.Simulation\n"
# The driver inserts the witness mode after the imports and before open GMIR.
CLAIM_PREFIXES = (IMPORTS + b"open GMIR", IMPORTS + b"run_cmd GMIR.Separate.propose ",
                  IMPORTS + b"run_cmd GMIR.Separate.record ")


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


def wait_for_exit(child, limit):
    # With no pipes, Python 3.13 sleeps up to 50 ms between checks for exit.
    # A Linux pidfd wakes immediately. Keep the same deadline if unavailable.
    deadline = time.monotonic() + limit
    if hasattr(os, "pidfd_open"):
        try:
            fd = os.pidfd_open(child.pid)
            try:
                poll = select.poll()
                poll.register(fd, select.POLLIN)
                poll.poll(max(0, deadline - time.monotonic()) * 1000)
            finally:
                os.close(fd)
        except OSError:
            pass
    return child.wait(timeout=max(0, deadline - time.monotonic()))


def invoke(cmd, limit, data=None):
    # Keep a snapshot attempt private until its dependencies have been checked.
    capture = subprocess.PIPE if data is not None else None
    child = subprocess.Popen(cmd, cwd=ROOT, stdin=capture or subprocess.DEVNULL, stdout=capture,
                             stderr=capture, start_new_session=True)
    try:
        if data is None:
            return wait_for_exit(child, limit), None, None
        out, err = child.communicate(data, timeout=limit)
        return child.returncode, out, err
    except subprocess.TimeoutExpired:
        os.killpg(child.pid, signal.SIGKILL)
        out, err = child.communicate()
        return 124, out, err
    finally:
        if child.poll() is None:
            os.killpg(child.pid, signal.SIGKILL)
            child.wait()


def snapshot_key(snapshot, prefix, started=None):
    """Lean maps the exact regions in .deps, even if a module has since been rebuilt."""
    import hashlib
    import json
    import shutil

    deps = snapshot.with_suffix(".deps")
    modules = json.loads(deps.read_bytes())
    paths = [path for module in modules for path in module.values()]
    if not paths:
        raise ValueError("missing dependencies")
    paths.extend([ROOT / "lean-toolchain", ROOT / "lakefile.toml", ROOT / "lake-manifest.json",
                  ROOT / ".lake/build/lib/lean", shutil.which("lake"), prefix / "bin/lean", prefix / "bin/lake"])
    key = hashlib.sha256(IMPORTS)
    for path in [snapshot, deps, *paths]:
        info = os.stat(path)
        if started and path != snapshot and path != deps and info.st_ctime_ns >= started:
            raise ValueError("module changed during import")
        key.update(str((path, info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)).encode())
    return key.hexdigest()


def with_imports(cmd, limit, directory):
    """One writer per command. Other workers run normally until the snapshot is ready."""
    snapshot = directory / "header"
    ready = directory / "ready"
    status = None
    try:
        if not directory.exists():
            directory.mkdir(mode=0o700)
            started = time.time_ns()
            prefix = Path(subprocess.check_output([*cmd[:-1], "--print-prefix"], cwd=ROOT,
                                                  stdin=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                                  timeout=3, text=True).strip())
            # Pin the toolchain used to save and load this command's header.
            lean = [*cmd[:2], prefix / "bin/lean"]
            saved, _, _ = invoke([*lean, f"--incr-header-save={snapshot}", "--stdin"], 5, IMPORTS)
            if saved:
                return None
            key = snapshot_key(snapshot, prefix, started)
            ready.write_text(f"{key}\n{prefix}")
        else:
            key, path = ready.read_text().split("\n", 1)
            prefix = Path(path)
            if key != snapshot_key(snapshot, prefix):
                return None
            lean = [*cmd[:2], prefix / "bin/lean"]
        status, out, err = invoke([*lean, f"--incr-load={snapshot}", cmd[-1]], limit, b"")
        # A rejected claim names its source. A broken snapshot can also exit 1.
        # Keep partial model output on timeout only if the imports are unchanged.
        rejected = status == 1 and any(b"Claim.lean:" in line and b": error:" in line for line in out.splitlines())
        if key != snapshot_key(snapshot, prefix) or (status not in (0, 124) and not rejected):
            ready.unlink()
            return 124 if status == 124 else None
    except (OSError, ValueError, TypeError, AttributeError, subprocess.SubprocessError):
        return 124 if status == 124 else None
    sys.stdout.buffer.write(out)
    sys.stderr.buffer.write(err)
    return status


def run():
    if sys.argv[1:] == ["solver"]:
        return solver()
    with tempfile.TemporaryDirectory(prefix="lean-gmir-") as directory:
        if sys.argv[1:2] == ["kernel"]:
            if len(sys.argv) not in (2, 3) and not (len(sys.argv) == 5 and sys.argv[3] == "--header"):
                return 2
            path = Path(directory) / "Claim.lean"
            source = sys.stdin.buffer.read(262145)
            if not 0 < len(source) <= 262144:
                return 2
            path.write_bytes(source)
            cmd = ["lake", "env", "lean", str(path)]
            limit = int(sys.argv[2]) if len(sys.argv) >= 3 else 90
            if limit < 1:
                return 2
            if len(sys.argv) == 5 and source.startswith(CLAIM_PREFIXES):
                started = time.monotonic()
                status = with_imports(cmd, limit, Path(sys.argv[4]))
                if status is not None:
                    return status
                # The outer driver gives the bridge 30 seconds of transport overhead.
                limit = min(limit, limit + 20 - (time.monotonic() - started))
                if limit <= 0:
                    return 124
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
            status, _, _ = invoke(cmd, limit)
        except OSError as error:
            return not_started(cmd[0], error.strerror)
        # A shell gives these two if it cannot start a program. LLVM would report them for Python.
        return not_started(cmd[0], f"exit status {status}") if status in (126, 127) else status


if __name__ == "__main__":
    sys.exit(run())
