"""The bridge starts one Lean process for each claim. It gives the output and the status of Lean, also on rejection and at the limit.
It removes the temporary files of Lean."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

claim = b"import GMIR\nimport GMIR.Simulation\nopen GMIR\nexample : True := trivial\n"


def check(expected, mode="", code=0, extra=()):
    calls = root / "calls"
    calls.unlink(missing_ok=True)
    result = subprocess.run([sys.executable, "-I", "-S", "mir-infra/lean_bridge.py", "kernel", "1", *extra], input=claim, capture_output=True,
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
        check(claim, "killed", 247)
        # The bridge has no option for saved imports.
        check(b"", code=2, extra=("--header", root / "imports"))
