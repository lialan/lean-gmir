"""Check fixed-vector indices and every terminal AArch64 register write."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"
passes = {
    "prelegalizer-combiner-addo-zero": 4,
    "prelegalizer-combiner-mulo-zero": 4,
    "postlegalizer-lowering-shuf-to-ins": 18,
}
negative = "aarch64-output-errors"

if sys.argv[1] == "prove":
    for name, count in passes.items():
        report = json.loads(subprocess.check_output(
            [gm, "pass", source / (name + ".mir"), "--strict-ci", "--output", name]))
        assert report["counts"] == {"PROVED": count}
        for run in report["runs"]:
            for row in run["functions"].values():
                assert row["scope"] == "Function" and row["direction"] == "new_refines_old"
                assert row["theorem"] == "programVerified" and row["pairCheck"] == "pass"

    # The return lists only W0. The second COPY must still be observable.
    before, after = Path("writes-before.mir"), Path("writes-after.mir")
    text = """--- |
  target triple = "aarch64"
  define void @second() { ret void }
  define void @high_bits() { ret void }
  define void @signed_overflow() { ret void }
...
---
name: second
body: |
  bb.0:
    liveins: $w0
    %0:_(i32) = COPY $w0
    %1:_(i32) = G_CONSTANT i32 0
    $w0 = COPY %0
    $w1 = COPY %1
    RET_ReallyLR implicit $w0
...
---
name: high_bits
body: |
  bb.0:
    liveins: $d0
    %0:_(<2 x i32>) = COPY $d0
    %1:_(i64) = G_CONSTANT i64 0
    %2:_(i32) = G_EXTRACT_VECTOR_ELT %0, %1
    $w0 = COPY %2
    RET_ReallyLR implicit $w0
...
---
name: signed_overflow
body: |
  bb.0:
    %0:_(i32) = G_CONSTANT i32 -2147483648
    %1:_(i32) = G_CONSTANT i32 -1
    %2:_(i32), %3:_(i1) = G_SMULO %0, %1
    %4:_(i32) = G_ZEXT %3
    $w0 = COPY %2
    $w1 = COPY %4
    RET_ReallyLR implicit $w0
...
"""
    before.write_text(text)
    changed = text.replace("i32 0", "i32 1").replace("i64 0", "i64 4294967296")
    after.write_text(changed.replace("G_ZEXT %3", "G_CONSTANT i32 0"))
    check = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci",
                            "--output", negative], stdout=subprocess.PIPE)
    assert check.returncode == 4, check.stdout
    rows = json.loads(check.stdout)["runs"][0]["functions"]
    for row in rows.values():
        assert row["status"] == "REFUTED" and row["scope"] == "Function"
        assert row["direction"] == "new_refines_old"
    (value,), outputs = rows["second"]["witness"]
    assert outputs == [[value, value], [0, 1]]
    inputs, outputs = rows["high_bits"]["witness"]
    assert inputs[0] is not None and outputs == [[inputs[0], None]]
    inputs, outputs = rows["signed_overflow"]["witness"]
    assert inputs == [] and outputs == [[2**31, 2**31], [1, 0]]
else:
    for path in [*passes, negative]:
        replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", path]))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
        summary = replay["summary"]
        if path == negative:
            assert summary["refuted"] == 3
        else:
            assert summary["proven"] == passes[path]
