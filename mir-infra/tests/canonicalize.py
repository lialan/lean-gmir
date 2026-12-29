"""Observe each canonicalization choice and check both physical outputs."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
root = Path(__file__).resolve().parents[2]
source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/combine-fcanonicalize.mir"


def run(*args, code=0):
    p = subprocess.run([gm, *args], capture_output=True, text=True)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    return json.loads(p.stdout)


def check(row, status):
    assert row["status"] == status and row["scope"] == "Function", row
    assert row["profile"] == "amdgpu-canonicalize/v1"
    assert row["theorem"] == "programVerified" and row["direction"] == "new_refines_old"


def fixture(after):
    names = ["shared", "raw", "flush", "strict"]
    text = '--- |\n  target triple = "amdgpu7.00-amd-amdhsa"\n'
    for name in names:
        attr = " strictfp" if name == "strict" else ""
        text += f"  define void @{name}(){attr} {{ ret void }}\n"
    for name in names:
        text += f"""...
---
name: {name}
machineFunctionInfo:
  mode:
    ieee: true
    fp32-input-denormals: {"false" if name == "flush" else "true"}
body: |
  bb.0:
    liveins: $vgpr0
    %0:_(f32) = COPY $vgpr0
"""
        if not after or name != "raw":
            text += "    %1:_(f32) = G_FCANONICALIZE %0\n"
        if not after:
            text += "    %2:_(f32) = G_FCANONICALIZE %1\n"
        first = 0 if after and name == "raw" else 1
        second = first if after else 2
        text += f"    $vgpr0 = COPY %{first}\n    $vgpr1 = COPY %{second}\n"
    path = Path("canonical-after.mir" if after else "canonical-before.mir")
    path.write_text(text + "...\n")
    return path


if sys.argv[1] == "prove":
    report = run("diff", fixture(False), fixture(True), "--forward", "--strict-ci",
                 "--output", "canonical-diff", code=4)
    rows = report["runs"][0]["functions"]
    check(rows["shared"], "PROVED")
    raw = rows["raw"]
    check(raw, "REFUTED")
    assert raw["exit"] == "VGPR0,VGPR1"
    assert raw["witness"] == [[[32, [1048576, 0x7f800001]]],
                              [["returns", "fallthrough", [0x7fc00001] * 2],
                               ["returns", "fallthrough", [0x7f800001] * 2]]]
    # The flush bit disagrees with the IR attribute. Strict FP is also out of scope.
    for name in ("flush", "strict"):
        assert rows[name]["status"] == "UNSUPPORTED" and "floating-point environment" in rows[name]["reason"], rows[name]
    report = run("pass", source, "--forward", "--output", "canonical-pass")
    assert len(report["runs"]) == 2
    for result in report["runs"]:
        rows = result["functions"]
        assert len(rows) == 12
        for name in ("test_fcanonicalize", "test_fconstant"):
            check(rows[name], "PROVED")
            assert rows[name]["pairCheck"] == "pass"
        assert rows["test_denormal_fconstant"]["status"] == "UNSUPPORTED"
else:
    for path in ("canonical-diff", "canonical-pass"):
        replay = run("replay", "--strict", "--evidence", path)
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
