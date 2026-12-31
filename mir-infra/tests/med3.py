"""Check ordered AMDGPU floating bounds, NaN choices and mode guards."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
root = Path(__file__).resolve().parents[2]
source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/regbankcombiner-fmed3-minmax-const.mir"
evidence = Path("med3-pass")


def run(*args, code=0):
    p = subprocess.run([gm, *args], capture_output=True, text=True)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    return json.loads(p.stdout)


def check_pass():
    report = run("pass", source, "--strict-ci", "--no-cache", "--output", evidence, code=4)
    assert report["counts"] == {"PROVED": 9, "REFUTED": 2}
    result, = report["runs"]
    assert len(result["functions"]) == 11
    for name, row in result["functions"].items():
        assert row["direction"] == "new_refines_old" and row["scope"] == "Function"
        assert row["pairCheck"] == "pass"
        claim = (evidence / row["claim"]).read_text()
        assert "theorem programVerified" in claim
        if name.endswith("maybe_NaN_input_ieee_false"):
            assert "theorem numberChoice0" in claim and "``numberChoice0" in claim
        if name.startswith("test_max_min_maybe_NaN_input"):
            assert row["status"] == "REFUTED"
            # Each witness that Lean accepts is correct. Strict replay checks it again.
            (old, new), = row["witness"][1]
            assert old != new and row["witnessSearch"]
            if name.endswith("false"):
                assert "(n : Nat)" in claim and "extremeRun_one" in claim
        else:
            assert row["status"] == "PROVED"


def check_diff():
    before, after = Path("bounds.mir"), Path("median.mir")
    header = """--- |
  target triple = "amdgpu10.10-amd-mesa3d"
  define void @bound() { ret void }
...
---
name: bound
machineFunctionInfo:
  mode:
    ieee: false
body: |
  bb.0:
    liveins: $vgpr0
    %0:_(f32) = COPY $vgpr0
    %1:_(f32) = G_FCONSTANT float 2.000000e+00
    %2:_(f32) = G_FCONSTANT float 4.000000e+00
"""
    tail = "    $vgpr0 = COPY %4\n...\n"
    before.write_text(header + """    %3:_(f32) = G_FMAXNUM %1, %0
    %4:_(f32) = G_FMINNUM %3, %2
""" + tail)
    median = header + "    %4:_(f32) = G_AMDGPU_FMED3 %0, %1, %2\n" + tail
    after.write_text(median)
    both = run("diff", before, after, "--strict-ci", "--output", "med-both", code=5)
    row = both["runs"][0]["functions"]["bound"]
    assert row["forwardStatus"] == "PROVED" and row["status"] == "UNKNOWN"
    assert row["reverse"]["reason"] == "unconstrained target minnum results"
    for label, src, dst, reason in (
        ("target", after, before, "unresolved signaling NaN input"),
        ("ieee: true", before, after, "unresolved signaling NaN input"),
        ("fp32-input-denormals: false", before, after, "requires scalar FP bounds with preserved denormals"),
        ("fp32-output-denormals: false", before, after, "requires scalar FP bounds with preserved denormals"),
        ("payload", before, after, "observable canonical NaN payload"),
    ):
        if label == "payload":
            after.write_text(header + "    %4:_(f32) = G_FCANONICALIZE %0\n" + tail)
        elif label != "target":
            after.write_text(median.replace("ieee: false", label))
        report = run("diff", src, dst, "--forward", "--strict-ci",
                     "--output", "med-" + label.split(":")[0], code=3)
        row = report["runs"][0]["functions"]["bound"]
        assert row["status"] == "UNSUPPORTED" and row["reason"] == reason, row


if sys.argv[1] == "prove":
    check_pass()
    check_diff()
else:
    for path in (evidence, "med-both"):
        result = run("replay", "--strict", "--evidence", path)
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    binding = Path("med-both/binding-0.json")
    original = binding.read_bytes()
    changed = json.loads(original)
    del changed["sourceNumberChoices"]
    try:
        binding.write_text(json.dumps(changed))
        p = subprocess.run([gm, "replay", "--strict", "--evidence", "med-both"],
                           capture_output=True)
        assert p.returncode == 2 and b"mismatched binding-0.json" in p.stderr, p
    finally:
        binding.write_bytes(original)
