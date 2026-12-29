"""Reconstruct all four blocks of a branch and PHI from contiguous checks."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
output = "checked-blocks"
if sys.argv[1] == "prove":
    fixture = Path(__file__).resolve().parents[2] / "tests/gmir/fixtures/24.0.0git/diamond"
    before = (fixture / "before.mir").read_text()
    after = (fixture / "after.mir").read_text()
    body = after[after.index("  bb.0:"):after.rindex("...")].splitlines()
    checks = ["  ; CHECK-LABEL: name: diamond", "  ; CHECK: bb.0:"]
    checks.extend("  ; CHECK-NEXT: " + (line.strip() or "{{  $}}") for line in body[1:])
    run = "# RUN: llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -run-pass=amdgpu-postlegalizer-combiner %s -o - | FileCheck %s\n"
    text = run + before.replace("  bb.0:", "\n".join(checks) + "\n  bb.0:")
    test = Path("blocks.mir")
    test.write_text(text)
    report = json.loads(subprocess.check_output(
        [gm, "verify", "--mir-checks", test, "--strict-ci", "--output", output]))
    assert report["counts"] == {"PROVED": 1}
    row = report["runs"][0]["functions"]["diamond"]
    assert row["scope"] == "Function" and row["direction"] == "new_refines_old"
    for missing in ("G_BR %bb.1", "G_BRCOND %5(i1), %bb.2", "S_ENDPGM 0, implicit $sgpr0",
                    "$sgpr0 = COPY %11(i32)"):
        directive = "  ; CHECK-NEXT: " + missing + "\n"
        assert text.count(directive) == 1
        test.write_text(text.replace(directive, ""))
        result = subprocess.run([gm, "verify", "--mir-checks", test, "--diff-only"],
                                capture_output=True)
        assert result.returncode == 2, (missing, result)
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", output]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
