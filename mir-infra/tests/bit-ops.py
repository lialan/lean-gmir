"""Exercise bit counts, poison and permutations through the public verifier."""
import json
from pathlib import Path
import subprocess
import sys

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
    expected = [
        "ctlz_constant_zero_no_combine ctlz_or_with_one cttz_select_both_nonzero cttz_shl_one_nuw",
        "s128_narrow s3_widen s8_widen v2s32 v2s64 v4s32 v8s16",
        "bswap_s16",
        "", "different_sizes widen_s3 widen_s8 widen_s16",
        "s8 s16 s32 s35 s64", "s8 s16 s35",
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


def check_counterexamples():
    cases = {
        "zero": ("G_CTLZ", "G_CTLZ_ZERO_POISON", 32, [[0], [[32, None]]]),
        "wide": ("G_CTTZ_ZERO_POISON", "G_CTLZ_ZERO_POISON", 5, [[1], [[0, 31]]]),
        "signs": ("G_CTLS", "G_CTTZ_ZERO_POISON", 5, [[1], [[30, 0]]]),
        "permute": ("G_BSWAP", "G_BITREVERSE", 32, [[1], [[1 << 24, 1 << 31]]]),
        "narrow": ("G_CTPOP", "G_CTLZ", 5, None),
    }
    paths = [Path("bit-old.mir"), Path("bit-new.mir")]
    for side, path in enumerate(paths):
        text = '--- |\n  target triple = "aarch64"\n'
        for name in cases:
            text += f"  define i32 @{name}(i32 %x) {{ ret i32 %x }}\n"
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
        path.write_text(text)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci",
                             "--output", "bit-negative"], stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    for name, (_, _, _, witness) in cases.items():
        row = rows[name]
        if witness is None:
            assert row["status"] == "UNSUPPORTED" and row["reason"] == "count result too narrow"
        else:
            assert row["status"] == "REFUTED" and row["basis"] == "function-refutation"
            assert row["scope"] == "Function" and row["witness"] == witness


if sys.argv[1] == "prove":
    check_counterexamples()
    check_proofs()
else:
    for path in ("bit-negative", "bit-ops"):
        result = json.loads(subprocess.check_output(
            [gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
