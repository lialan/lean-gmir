"""Exercise bit counts, poison and permutations through the public verifier."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"


def check_proofs():
    files = ["combine-ctlz-cttz-zero-poison", "legalize-bitreverse", "legalize-bswap",
             "legalize-ctpop", "legalize-cttz", "legalize-cttz-zero-poison"]
    result = subprocess.run([gm, "pass", *(source / (name + ".mir") for name in files),
                             "--strict-ci", "--output", "bit-ops"], stdout=subprocess.PIPE)
    assert result.returncode == 6, result.stdout
    report = json.loads(result.stdout)
    assert set(report["counts"]) == {"PROVED", "UNSUPPORTED"}
    paired = "custom_2x32 custom_2x64 custom_4x16 custom_4x32 custom_8x16"
    expected = [
        "ctlz_constant_zero_no_combine ctlz_or_with_one cttz_select_both_nonzero cttz_shl_one_nuw",
        "s128_narrow s3_widen s8_widen v2s32 v2s64 v4s32 v8s16",
        "bswap_s16",
        paired, paired + " s128_lower different_sizes widen_s3 widen_s8 widen_s16",
        "s8 s16 s32 s35 s64 v4s32", "s8 s16 s35 v4s32",
        "s8 s16 s32 s64", "s8 s16 s32 s64",
    ]
    for run, names in zip(report["runs"], expected, strict=True):
        for name in names.split():
            row = run["functions"][name]
            assert row["status"] == "PROVED" and row["basis"] == "function-theorem", row
            assert row["direction"] == "new_refines_old" and row["scope"] == "Function"
            assert row["pairCheck"] == "pass"
    for index in range(5, 9):
        evidence = Path("bit-ops") / f"run-{index}"
        for width in (8, 16):
            row = report["runs"][index]["functions"][f"s{width}"]
            binding = json.loads((evidence / f"binding-{row['index']}.json").read_bytes())
            assert binding["fixChoices"] == "paired"
            assert binding["dag"]["inputs"] == [32, 32]
            assert binding["effects"][0]["width"] == binding["effects"][1]["width"] == 32
            claim = (evidence / row["claim"]).read_text()
            assert "theorem link : planRule" in claim and "ChoicesSim.planned" in claim
            assert f".pick {width} " in claim and ".resize false (.input (n:=32)" in claim
    # The source writes D0 but returns Q0. Do not discard the upper half.
    assert report["runs"][1]["functions"]["v4s16"]["reason"] == "exit observation"


def check_rotates(report):
    assert report["counts"] == {"PROVED": 8, "UNKNOWN": 1}
    run, = report["runs"]
    rows = run["functions"]
    assert set(rows) == {"rotl_s32", "rotl_s64", "rotr_s32", "rotr_s64",
                         "test_rotl_v4s32", "test_rotr_v4s32", "test_rotl_v4s32_const",
                         "test_rotl_v4s32_const_zero_mod_bw", "test_rotl_v4s32_const_undef"}
    # The new code reads the undefined amount in a subtraction and in a mask. Each use can read another value, so the two
    # shifts can have amounts that do not belong together.
    row = rows.pop("test_rotl_v4s32_const_undef")
    assert row["status"] == "UNKNOWN" and "in each LLVM reading of an undefined value: new G_BUILD_VECTOR" in row["reason"], row
    for name, row in rows.items():
        assert row["status"] == "PROVED" and row["basis"] == "function-theorem"
        assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
        assert row["scope"] == "Function" and row["theorem"] == "programVerified"
        if "v4s32" in name:
            binding = json.loads(Path(f"rotate/binding-{row['index']}.json").read_bytes())
            assert len(binding["dag"]["outputs"]) == 4


def check_counterexamples():
    cases = {
        "zero": ("G_CTLZ", "G_CTLZ_ZERO_POISON", 32),
        "wide": ("G_CTTZ_ZERO_POISON", "G_CTLZ_ZERO_POISON", 5),
        "signs": ("G_CTLS", "G_CTTZ_ZERO_POISON", 5),
        "permute": ("G_BSWAP", "G_BITREVERSE", 32),
        "narrow": ("G_CTPOP", "G_CTLZ", 5),
    }
    pairs = {"signed_pair": ("G_SEXT", "G_SADDLP"), "wrong_pair": ("G_SEXT", "G_UADDLP")}
    paths = [Path("bit-old.mir"), Path("bit-new.mir")]
    for side, path in enumerate(paths):
        text = '--- |\n  target triple = "aarch64"\n'
        for name in cases:
            text += f"  define i32 @{name}(i32 %x) {{ ret i32 %x }}\n"
        text += "  define i128 @bad_high(i128 %x) { ret i128 %x }\n"
        for name in pairs:
            text += f"  define i64 @{name}(<2 x i32> %x) {{ ret i64 0 }}\n"
        text += "...\n"
        for name, case in cases.items():
            extend = "COPY" if case[2] == 32 else "G_ZEXT"
            text += f"""---
name: {name}
body: |
  bb.0:
    liveins: $w0
    %x:_(i32) = COPY $w0
    %r:_(i{case[2]}) = {case[side]} %x(i32)
    %out:_(i32) = {extend} %r
    $w0 = COPY %out
    RET_ReallyLR implicit $w0
...
"""
        for name, (extend, pair) in pairs.items():
            body = f"%r:_(i64) = {pair} %x" if side else f"""%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %x
    %lo:_(i64) = {extend} %a
    %hi:_(i64) = {extend} %b
    %r:_(i64) = G_ADD %lo, %hi"""
            text += f"""---
name: {name}
body: |
  bb.0:
    liveins: $d0
    %x:_(<2 x i32>) = COPY $d0
    {body}
    $x0 = COPY %r
    RET_ReallyLR implicit $x0
...
"""
        body = """%left:_(i64) = G_CTPOP %x
    %right:_(i64) = G_CTPOP %y
    %lo:_(i64) = G_ADD %left, %right
    %hi:_(i64) = G_CONSTANT i64 1""" if side else """%wide:_(i128) = G_MERGE_VALUES %x, %y
    %count:_(i128) = G_CTPOP %wide
    %lo:_(i64), %hi:_(i64) = G_UNMERGE_VALUES %count"""
        text += f"""---
name: bad_high
body: |
  bb.0:
    liveins: $x0, $x1
    %x:_(i64) = COPY $x0
    %y:_(i64) = COPY $x1
    {body}
    $x0 = COPY %lo
    $x1 = COPY %hi
    RET_ReallyLR implicit $x0, implicit $x1
...
"""
        path.write_text(text)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci",
                             "--output", "bit-negative"], stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows["signed_pair"]["status"] == "PROVED"
    assert rows["signed_pair"]["basis"] == "function-theorem"
    high = rows["bad_high"]
    assert high["status"] == "REFUTED" and high["scope"] == "Function", high
    (old, new), changed = counterexample(high, [64] * 2, 2)
    assert old == new and changed == (0, 1), high
    wrong = rows["wrong_pair"]
    assert wrong["status"] == "REFUTED" and wrong["basis"] == "function-refutation"
    assert wrong["scope"] == "Function"
    counterexample(wrong, [32] * 2, 1)
    # Only the input zero gives poison on the new side.
    assert rows["zero"]["witness"] == [[0], [[32, None]]], rows["zero"]
    for name in cases:
        row = rows[name]
        if name == "narrow":
            assert row["status"] == "UNSUPPORTED" and row["reason"] == "count result too narrow"
        else:
            assert row["status"] == "REFUTED" and row["basis"] == "function-refutation"
            assert row["scope"] == "Function"
            counterexample(row, [32], 1)


if sys.argv[1] == "prove":
    check_counterexamples()
    check_proofs()
    result = subprocess.run([gm, "pass", source / "legalize-rotr-rotl.mir", "--strict-ci", "--no-cache",
                             "--output", "rotate"], stdout=subprocess.PIPE)
    assert result.returncode == 6, result.stdout
    check_rotates(json.loads(result.stdout))
else:
    for path in ("bit-negative", "bit-ops", "rotate"):
        result = json.loads(subprocess.check_output(
            [gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
