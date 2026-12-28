"""Check fixed-vector indices and every terminal AArch64 register write."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"
passes = {
    "combine-adde-to-addo": 5,
    "combine-mulo-with-2": 5,
    "combine-overflow": 7,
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
  define void @narrow_double() { ret void }
  define void @carry_in() { ret void }
  define void @borrow_in() { ret void }
  define void @signed_min() { ret void }
  define void @scalar_borrow() { ret void }
  define void @vector_borrow() { ret void }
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
---
name: narrow_double
body: |
  bb.0:
    %0:_(i2) = G_CONSTANT i2 1
    %1:_(i2) = G_CONSTANT i2 -2
    %2:_(i2), %3:_(i1) = G_SMULO %0, %1
    %4:_(i32) = G_ZEXT %2
    %5:_(i32) = G_ZEXT %3
    $w0 = COPY %4
    $w1 = COPY %5
    RET_ReallyLR implicit $w0
...
"""
    for name, op, value in [("carry_in", "G_UADDE", -1), ("borrow_in", "G_USUBE", 0)]:
        text += f"""---
name: {name}
body: |
  bb.0:
    %0:_(i32) = G_CONSTANT i32 {value}
    %1:_(i32) = G_CONSTANT i32 0
    %2:_(i1) = G_CONSTANT i1 1
    %3:_(i32), %4:_(i1) = {op} %0, %1, %2
    %5:_(i32) = G_ZEXT %4
    $w0 = COPY %3
    $w1 = COPY %5
    RET_ReallyLR implicit $w0
...
"""
    text += """---
name: signed_min
body: |
  bb.0:
    %0:_(i32) = G_CONSTANT i32 0
    %1:_(i32) = G_CONSTANT i32 -2147483648
    %2:_(i32) = nsw G_ADD %0, %1
    %3:_(i32), %4:_(i1) = G_SADDO %2, %1
    %5:_(i32) = G_ZEXT %4
    $w0 = COPY %3
    $w1 = COPY %5
    RET_ReallyLR implicit $w0
...
---
name: scalar_borrow
body: |
  bb.0:
    %0:_(i32) = G_CONSTANT i32 0
    %1:_(i32) = G_CONSTANT i32 1
    %2:_(i32), %3:_(i11) = G_USUBO %0, %1
    %4:_(i32) = G_ZEXT %3
    $w0 = COPY %2
    $w1 = COPY %4
    RET_ReallyLR implicit $w0
...
---
name: vector_borrow
body: |
  bb.0:
    liveins: $w0
    %0:_(i32) = G_CONSTANT i32 0
    %1:_(i32) = G_CONSTANT i32 1
    %2:_(<2 x i32>) = G_BUILD_VECTOR %0, %1
    %3:_(<2 x i32>) = G_BUILD_VECTOR %1, %0
    %4:_(<2 x i32>), %5:_(<2 x i11>) = G_USUBO %2, %3
    %6:_(<2 x i32>) = G_ZEXT %5
    $d0 = COPY %4
    $d1 = COPY %6
    RET_ReallyLR implicit $w0
...
"""
    before.write_text(text)
    changed = text.replace("i32 0", "i32 1", 1).replace("i64 0", "i64 4294967296")
    changed = changed.replace("G_ZEXT %3", "G_CONSTANT i32 0", 1)
    # In i2, doubling one and multiplying by -2 differ only in the signed flag.
    changed = changed.replace("i2), %3:_(i1) = G_SMULO %0, %1", "i2), %3:_(i1) = G_SADDO %0, %0")
    for op in ("G_UADD", "G_USUB"):
        changed = changed.replace(op + "E %0, %1, %2", op + "O %0, %1")
    # INT_MIN is its own modular inverse, but the second signed add overflows.
    changed = changed.replace("G_SADDO %2, %1", "G_SADDO %0, %0")
    # Narrowing the flag before extension loses the vector true mask.
    changed = changed.replace("i11>) = G_USUBO", "i1>) = G_USUBO")
    changed = changed.replace("i11) = G_USUBO", "i1) = G_USUBO")
    changed = changed.replace("G_ZEXT %3\n    $w0 = COPY %2", "G_SEXT %3\n    $w0 = COPY %2")
    after.write_text(changed)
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
    assert rows["narrow_double"]["witness"] == [[], [[2, 2], [0, 1]]]
    assert rows["carry_in"]["witness"] == [[], [[0, 2**32 - 1], [1, 0]]]
    assert rows["borrow_in"]["witness"] == [[], [[2**32 - 1, 0], [1, 0]]]
    assert rows["signed_min"]["witness"] == [[], [[0, 0], [1, 0]]]
    assert rows["scalar_borrow"]["witness"] == [[], [[2**32 - 1, 2**32 - 1], [1, 2**32 - 1]]]
    (value,), outputs = rows["vector_borrow"]["witness"]
    assert outputs == [[2**32 - 1, 2**32 - 1], [1, 1], [2047, 1], [0, 0], [value, value]]
else:
    for path in [*passes, negative]:
        replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", path]))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
        summary = replay["summary"]
        if path == negative:
            assert summary["refuted"] == 9
        else:
            assert summary["proven"] == passes[path]
