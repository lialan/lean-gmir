"""Process transport only. The native driver supplies a fresh generated task on stdin."""
import os
from pathlib import Path
import select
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


def watch(cmd, directory, alive, answer):
    """Start Lean in the process group of this process. Write its status, or stop the group if the bridge ends first."""
    try:
        os.setsid()
        # Lean writes the input of the solver to TMPDIR. At the limit it cannot remove the file, so the directory is private.
        child = subprocess.Popen(cmd, cwd=ROOT, stdin=subprocess.DEVNULL, env=dict(os.environ, TMPDIR=directory))
    except OSError as error:
        os.write(answer, f"!{error.strerror}".encode())
        return
    poll = select.poll()
    poll.register(alive, select.POLLIN)
    wait = None
    try:
        poll.register(os.pidfd_open(child.pid), select.POLLIN)
    except (AttributeError, OSError):
        # Without a pidfd, look at the process each 50 ms.
        wait = 50
    while child.poll() is None:
        if any(fd == alive for fd, _ in poll.poll(wait)):
            os.killpg(0, signal.SIGKILL)
    os.write(answer, str(child.returncode).encode())


def invoke(cmd, limit, directory):
    """Return the status of the command, or 124 at the limit. No process of the command stays, also if a signal ends the bridge.

    lake starts lean, and lean starts the solver. They are in a session of their own, with a process that watches them. Only the bridge
    holds the end `bridge` of a pipe, so the other end reports that the bridge ended, for each cause."""
    alive, bridge = os.pipe()
    answer, result = os.pipe()
    watcher = os.fork()
    if not watcher:
        try:
            os.close(bridge)
            watch(cmd, directory, alive, result)
        finally:
            os._exit(0)
    os.close(alive)
    os.close(result)
    try:
        if not select.select([answer], [], [], limit)[0]:
            return 124
        status = os.read(answer, 4096).decode()
    finally:
        # Also after an answer, a process that Lean started can still run. So stop the group each time, and reap the watcher last: until
        # then the system keeps its number, and no other process or group can have it. At an early interrupt the group does not exist.
        # macOS gives EPERM, and not ESRCH, for a group in which each process ended.
        for stop in (os.kill, os.killpg):
            try:
                stop(watcher, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
        os.waitpid(watcher, 0)
    if status.startswith("!"):
        return not_started(cmd[0], status[1:])
    # Without a status, something stopped the process that watches. A signal N gives 128 + N, as in a shell.
    code = int(status) if status else -signal.SIGKILL
    return code if code >= 0 else 128 - code


def run():
    # A process can inherit that SIGCHLD is ignored. Then the system reaps each child itself, and its status and its number are lost.
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    if sys.argv[1:] == ["solver"]:
        return solver()
    # A file that stays must not change the status of the run.
    with tempfile.TemporaryDirectory(prefix="lean-gmir-", ignore_cleanup_errors=True) as directory:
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
        status = invoke(cmd, limit, directory)
        # A shell gives these two if it cannot start a program. LLVM would report them for Python.
        return not_started(cmd[0], f"exit status {status}") if status in (126, 127) else status


if __name__ == "__main__":
    sys.exit(run())
