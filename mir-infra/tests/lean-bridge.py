"""The bridge starts one Lean process for each claim. It gives the output and the status of Lean, also on rejection and at the limit.
It removes the temporary files of Lean."""
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

claim = b"import GMIR\nimport GMIR.Simulation\nopen GMIR\nexample : True := trivial\n"


# macOS gives this error for a process group in which each process ended, and Linux gives none. Only the call for a group changes.
MACOS = """
import os, runpy, sys, time
send = os.killpg
def runs(group):
    for entry in os.scandir("/proc"):
        try:
            state, _, leader = open(f"/proc/{int(entry.name)}/stat").read().rsplit(")", 1)[1].split()[:3]
        except (ValueError, OSError):
            continue
        if int(leader) == group and state not in "ZX":
            return True
def killpg(group, number):
    # After its answer, the process that watches ends soon.
    end = time.monotonic() + 2
    while runs(group):
        if time.monotonic() > end:
            return send(group, number)
        time.sleep(0.01)
    open(os.environ["ROOT"] + "/refused", "w").close()
    raise PermissionError(1, "Operation not permitted")
os.killpg = killpg
sys.argv = sys.argv[1:]
runpy.run_path(sys.argv[0], run_name="__main__")
"""


def check(expected, mode="", code=0, extra=(), start=(), ignore=False):
    calls = root / "calls"
    calls.unlink(missing_ok=True)
    result = subprocess.run([sys.executable, "-I", "-S", *start, "mir-infra/lean_bridge.py", "kernel", "1", *extra], input=claim,
                            capture_output=True, preexec_fn=(lambda: signal.signal(signal.SIGCHLD, signal.SIG_IGN)) if ignore else None,
                            env=dict(os.environ, PATH=f"{root}:{os.environ['PATH']}", ROOT=str(root), MODE=mode, TMPDIR=str(files)))
    assert (result.returncode, result.stdout, result.stderr) == (code, expected, b""), result
    # Lean wrote one file, and nothing stays.
    assert (root / "file").exists() != bool(extra) and not list(files.iterdir()), list(files.iterdir())
    (root / "file").unlink(missing_ok=True)
    # The arguments are the path of the claim only, so Lean loads the imports of each claim.
    lines = calls.read_text().splitlines() if calls.exists() else []
    assert [line.split("/")[0] + "/" + line.rsplit("/", 1)[1] for line in lines] == ([] if extra else ["3 env lean /Claim.lean"]), lines


if sys.argv[1:] != ["replay"]:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        files = root / "files"
        files.mkdir()
        lake = root / "lake"
        lake.write_text(r'''#!/bin/sh
echo "$# $*" >>"$ROOT/calls"
cat "$3"
# Lean makes the input of the solver in this directory.
mktemp >"$ROOT/file"
case "$MODE" in
  timeout) sleep 5 ;;
  reject) exit 1 ;;
  killed) kill -9 $$ ;;
esac
''')
        lake.chmod(0o700)
        check(claim)
        # Lean inherits the output streams, so its output stays on rejection and at the limit.
        check(claim, "reject", 1)
        check(claim, "timeout", 124)
        # A signal N gives the status 128 + N.
        check(claim, "killed", 137)
        # A bridge that inherits an ignored SIGCHLD gives the same status.
        check(claim, ignore=True)
        check(claim, "reject", 1, ignore=True)
        check(claim, "killed", 137, ignore=True)
        # An error of the last signal to the group does not change the status.
        if sys.platform == "linux":
            for mode, code in (("", 0), ("reject", 1), ("killed", 137), ("timeout", 124)):
                check(claim, mode, code, start=("-c", MACOS))
                refused = (root / "refused").exists()
                assert refused == (mode != "timeout"), (mode, refused)
                (root / "refused").unlink(missing_ok=True)
        # The bridge has no option for saved imports.
        check(b"", code=2, extra=("--header", root / "imports"))
