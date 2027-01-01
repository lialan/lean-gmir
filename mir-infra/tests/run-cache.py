"""Reuse checked function proofs across RUN lines, including a worker's proof."""
import json
import os
from pathlib import Path
import subprocess
import sys

bridge = Path("run-cache-bridge").resolve()
log = bridge / "calls"
output = Path("run-cache")


def run(*args, code=0):
    log.write_text("")
    env = dict(os.environ, PATH=f"{bridge}:{os.environ['PATH']}", GMIR_JOBS="2")
    result = subprocess.run([".lake/build/bin/gmir", *args], env=env, capture_output=True)
    assert result.returncode == code, (args, result.stdout, result.stderr)
    return result


if sys.argv[1] == "prove":
    # Record the process that requested each check, leaving its input untouched.
    bridge.mkdir()
    program = bridge / "python3"
    program.write_text(f"""#!/bin/sh
case "$*" in *" kernel "*) echo "$PPID" >>"{log}" ;; esac
exec "{sys.executable}" "$@"
""")
    program.chmod(0o700)
    source = Path("run-cache.mir")
    source.write_text("""# RUN: llc -mtriple=amdgpu6.00 -run-pass=amdgpu-prelegalizer-combiner %s -o - | FileCheck %s
# RUN: llc -mtriple=amdgpu6.00 -passes=amdgpu-prelegalizer-combiner %s -o - | FileCheck %s
""" + "".join(f"""---
name: {op.lower()}
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $vgpr0
    %a:_(s32) = COPY $vgpr0
    %k:_(s32) = G_CONSTANT i32 {value}
    %r:_(s32) = G_{op} %a, %k
    $vgpr1 = COPY %r
...
""" for op, value in (("ADD", 0), ("MUL", 1))))

    # Keep the name and position but change the computation in the last RUN.
    changed = Path("run-changed.mir")
    changed.write_text(source.read_text().split("\n", 1)[1].replace("G_ADD", "G_XOR"))
    for directory, options, checks in ((output, [], 3), ("run-uncached", ["--no-cache"], 6)):
        result = run("pass", source, changed, "--forward", "--strict-ci", "--output", directory, *options)
        report = json.loads(result.stdout)
        assert report["counts"] == {"PROVED": 6} and len(report["runs"]) == 3, report
        bindings = [entry["functions"]["add"]["binding"] for entry in report["runs"]]
        assert bindings[0] == bindings[1] != bindings[2], bindings
        calls = log.read_text().splitlines()
        assert len(calls) == checks and len(set(calls)) >= 2, calls
else:
    replay = ["replay", "--strict", "--evidence", output]
    assert json.loads(run(*replay).stdout)["status"] == "ACCEPTED"
    assert len(log.read_text().splitlines()) == 6, log.read_text()
    claim = output / "run-1/claim-1.lean"
    original = claim.read_bytes()
    try:
        claim.write_bytes(original + b"\n#check missingTheorem\n")
        assert b"claim rejected" in run(*replay, code=2).stderr
    finally:
        claim.write_bytes(original)
