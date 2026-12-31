"""Strict replay must not search when a function or region has no claim."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

fixture = Path(__file__).resolve().parents[2] / "tests/gmir/fixtures/24.0.0git/chain-n100"
gmir = Path(".lake/build/bin/gmir")


def replay(path, error=None):
    result = subprocess.run([gmir, "replay", "--strict", "--evidence", path],
                            env=env, capture_output=True)
    assert not calls.exists(), calls.read_text()
    if error:
        assert result.returncode == 2 and error in result.stderr, result.stderr
    else:
        assert result.returncode == 0, result.stderr
        report = json.loads(result.stdout)
        assert report["status"] == "ACCEPTED" and report["libraryChecks"] == 0
        assert report["summary"]["verdict"] == "TIMEOUT"


with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    calls = root / "calls"
    probe = root / "python3"
    # Simulate a timeout for the one-second function budget and a claim that
    # Lean refuses for the independent local budget. Lean names the file of
    # the claim. An exit status without this text is a program that did not start.
    probe.write_text('#!/bin/sh\necho "$@" >> "$CALLS"\n[ "$5" = 1 ] && exit 124\n'
                     'echo "Claim.lean:9:0: error: unsolved goals"\nexit 1\n')
    probe.chmod(0o700)
    env = dict(os.environ, PATH=f"{root}:{os.environ['PATH']}", CALLS=str(calls),
               GMIR_LEAN_SECONDS="1")

    output = root / "unknown"
    result = subprocess.run([gmir, "diff", fixture / "before.mir", fixture / "after.mir",
                             "--output", output], env=env, capture_output=True, check=True)
    row = json.loads(result.stdout)["runs"][0]["functions"]["long_chain"]
    for part in (row, row["reverse"]):
        assert part["status"] == "TIMEOUT" and part["reason"] == "time limit of a Lean process: increase it with --lean-seconds"
    local = row["regions"][0]
    assert local["status"] == "UNKNOWN"
    assert local["reason"] == "kernel did not discharge the complete claim"
    assert "kernel" in calls.read_text() and not list(output.glob("*.lean"))
    calls.unlink()
    replay(output)

    report = output / "report.json"
    report.write_text(report.read_text().replace(local["reason"], "invalid reason"))
    replay(output, b"invalid unresolved proof diagnostic")

    # A report claiming a proof must still be rejected if its claims disappear.
    missing = shutil.copytree(sys.argv[1], root / "missing")
    assert (missing / "claim-0.lean").is_file()
    for claim in missing.glob("*.lean"):
        claim.unlink()
    replay(missing, b"missing recorded claim")
