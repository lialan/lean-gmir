"""Exercise the public file-diff proof path in the bridge-only runtime."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
GMIR = Path(".lake/build/bin/gmir")
BIN = Path(".build/mir")


def check(*args, code=0):
    result = subprocess.run(args, capture_output=True, timeout=2400)
    if result.returncode != code:
        raise AssertionError((args, result.returncode, result.stderr[-2000:]))
    return json.loads(result.stdout)


def replay(path, verdict):
    report = check(GMIR, "replay", "--strict", "--evidence", path)
    assert report["status"] == "ACCEPTED" and report["libraryChecks"] == 1
    assert report["summary"]["verdict"] == verdict


def prove():
    source = ROOT / "mir-infra/tests/file-diff.ll"
    codegen = ROOT / ".build/llvm/src/llvm/test/CodeGen"
    real = codegen / "Generic/BasicInstrs.ll"
    shifts = codegen / "AArch64/shift-logic.ll"
    # The two sites now share a mask constant and a single local theorem.
    repeat = Path("repeat.ll")
    repeat.write_text(source.read_text().replace("@chain", "@repeat_mask").replace("i16", "i8"))
    report = check(GMIR, "pass", source, real, shifts, repeat, "--pass", "legalizer", "--file-diff",
                   "--run", "llc -mtriple=aarch64-linux-gnu -global-isel -global-isel-abort=1 %s",
                   "--strict-ci", "--output", "batch", code=6)
    assert report["libraryChecks"] == 1 and report["summary"]["verdict"] == "PARTIAL"
    assert report["counts"] == {"PROVED": 8, "UNSUPPORTED": 4}
    example, llvm, shift, shared = report["runs"]
    row = shared["functions"]["repeat_mask"]
    assert row["basis"] == "function-theorem" and row["segments"] == 2 and row["uniqueGoals"] == 1
    first, second = row["regions"]
    assert first["statementKey"] == second["statementKey"] and first["instanceKey"] != second["instanceKey"]
    claim = (Path("batch") / shared["directory"] / row["claim"]).read_text()
    assert claim.count("Q0.verified") == 2 and "Q1.verified" not in claim

    functions = shift["functions"]
    assert {name for name, row in functions.items() if row["status"] == "UNSUPPORTED"} == {
        "apint_type_mismatch", "lshr_or_extra_use", "shl_and", "shl_or"}
    for name in ("shl_xor", "ashr_xor", "shr_mismatch_xor", "ashr_overshift_xor"):
        row = functions[name]
        assert row["status"] == "PROVED" and row["scope"] == "Function"
        assert row["proofPlan"] == "region-sequence" and row["segments"] == 2
        assert [r["status"] for r in row["regions"]] == ["REGION_PROVED", "REGION_PROVED"]
        assert row["theorem"] == "programVerified"
    assert set(llvm["functions"]) == {"srem", "urem"}
    for row in llvm["functions"].values():
        assert row["proofPlan"] == "whole-program" and row["theorem"] == "programVerified"
    row = example["functions"]["chain"]
    assert row["captureSource"] == "llvm-stops" and row["direction"] == "new_refines_old"
    assert row["proofPlan"] == "region-sequence" and row["segments"] == row["uniqueGoals"] == 2
    assert [r["status"] for r in row["regions"]] == ["REGION_PROVED", "REGION_PROVED"]
    assert row["basis"] == "function-theorem" and row["theorem"] == "programVerified"
    out = Path("batch/run-0")
    claim = (out / row["claim"]).read_text()
    assert "Q0.verified" in claim and "Q1.verified" in claim
    assert "theorem programVerified" in claim and "InstsSim.append t0 (InstsSim.append t1" in claim

    before, after = out / "input.mir", out / "right.mir"
    report = check(GMIR, "diff", before, after, "--delta", out / "delta.json",
                   "--strict-ci", "--output", "both")
    row = report["runs"][0]["functions"]["chain"]
    assert row["captureSource"] == "supplied" and row["basis"] == "two-function-theorems"
    assert row["forwardStatus"] == row["reverse"]["status"] == "PROVED"

    # Change only the second region and supply a valid delta for the bad rewrite.
    prefix, op, suffix = after.read_text().rpartition("G_AND")
    assert op and prefix.count(op) == 1
    bad = Path("bad.mir")
    bad.write_text(prefix + "G_OR" + suffix)
    delta = Path("bad.json")
    delta.write_bytes(subprocess.check_output([BIN / "mir", "diff-mir", before, bad]))
    report = check(GMIR, "diff", before, bad, "--delta", delta, "--forward",
                   "--strict-ci", "--output", "negative", code=4)
    row = report["runs"][0]["functions"]["chain"]
    assert [r["status"] for r in row["regions"]] == ["REGION_PROVED", "REGION_REFUTED"]
    assert row["basis"] == "function-refutation" and row["status"] == "REFUTED"
    (x, y), [(old, new)] = row["witness"]
    value = (x & 255) + y
    assert old == ((value & 65535) + y) % 2**32
    assert new == ((value | 65535) + y) % 2**32 and old != new

    check_masked_change(before, after)


def check_masked_change(before, after):
    # The second mask discards bit 16 even after the intervening addition.
    # Refuting the first region alone cannot refute the function.
    masked = Path("masked.mir")
    masked.write_text(after.read_text().replace("G_CONSTANT i32 255", "G_CONSTANT i32 65791"))
    delta = Path("masked.json")
    delta.write_bytes(subprocess.check_output([BIN / "mir", "diff-mir", before, masked]))
    report = check(GMIR, "diff", before, masked, "--delta", delta, "--forward",
                   "--strict-ci", "--output", "masked", code=5)
    row = report["runs"][0]["functions"]["chain"]
    first, second = row["regions"]
    assert first["status"] == "REGION_REFUTED" and first["scope"] == "ValueSlice"
    _, [(old, new)] = first["witness"]
    assert old ^ new == 1 << 16
    assert second["status"] == "REGION_PROVED"
    assert row["status"] == "UNKNOWN" and "witness" not in row and "claim" not in row


if __name__ == "__main__":
    assert sys.argv[1:] in (["prove"], ["replay"])
    if sys.argv[1] == "prove":
        prove()
    else:
        replay("batch", "PARTIAL")
        replay("both", "PROVED")
        replay("negative", "REFUTED")
        replay("masked", "UNKNOWN")
        claim = Path("batch/run-0/claim-0.lean")
        original = claim.read_bytes()
        claim.write_bytes(original.replace(b"InstsSim.append t0", b"InstsSim.append t1"))
        rejected = subprocess.run([GMIR, "replay", "--strict", "--evidence", "batch"],
                                  capture_output=True, timeout=2400)
        assert rejected.returncode and b"claim rejected" in rejected.stderr
        claim.write_bytes(original)
