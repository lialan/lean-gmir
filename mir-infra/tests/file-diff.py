"""Exercise the public file-diff proof path in the bridge-only runtime."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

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
    three = ROOT / "mir-infra/tests/file-diff-three.ll"
    codegen = ROOT / ".build/llvm/src/llvm/test/CodeGen"
    real = codegen / "Generic/BasicInstrs.ll"
    shifts = codegen / "AArch64/shift-logic.ll"
    # The two sites now share a mask constant and a single local theorem.
    repeat = Path("repeat.ll")
    repeat.write_text(source.read_text().replace("@chain", "@repeat_mask").replace("i16", "i8"))
    report = check(GMIR, "pass", source, real, shifts, repeat, three, "--pass", "legalizer", "--file-diff",
                   "--run", "llc -mtriple=aarch64-linux-gnu -global-isel -global-isel-abort=1 %s",
                   "--strict-ci", "--output", "batch")
    assert report["libraryChecks"] == 1 and report["summary"]["verdict"] == "PROVED"
    assert report["counts"] == {"PROVED": 13}
    example, llvm, shift, shared, longer = report["runs"]
    row = longer["functions"]["three"]
    assert row["status"] == "PROVED" and row["basis"] == "function-theorem"
    assert row["proofPlan"] == "region-sequence" and row["segments"] == row["uniqueGoals"] == 3
    assert [r["status"] for r in row["regions"]] == ["REGION_PROVED"] * 3
    claim = (Path("batch") / longer["directory"] / row["claim"]).read_text()
    check_composition(claim)

    row = shared["functions"]["repeat_mask"]
    assert row["basis"] == "function-theorem" and row["segments"] == 2 and row["uniqueGoals"] == 1
    first, second = row["regions"]
    assert first["statementKey"] == second["statementKey"] and first["instanceKey"] != second["instanceKey"]
    claim = (Path("batch") / shared["directory"] / row["claim"]).read_text()
    assert claim.count("Q0.verified") == 2 and "Q1.verified" not in claim

    functions = shift["functions"]
    # These two functions have a store and no result. The theorem includes the memory.
    assert {name for name, row in functions.items() if row.get("composition") == "sequential-memory"} == {
        "apint_type_mismatch", "lshr_or_extra_use"}
    for name in ("apint_type_mismatch", "lshr_or_extra_use"):
        row = functions[name]
        assert row["status"] == "PROVED" and row["scope"] == "Function"
        assert row["theorem"] == "programVerified" and row["basis"] == "function-theorem"
        assert row["memory"] == {"model": "sequential", "scope": "one-execution-context",
                                 "interference": "no-other-agent", "spaces": [0]}
    for name in ("shl_and", "shl_or"):
        row = functions[name]
        assert row["status"] == "PROVED" and row["composition"] == "choice-extension"
        assert row["direction"] == "new_refines_old" and row["scope"] == "Function"
        assert row["theorem"] == "programVerified" and row["basis"] == "function-theorem"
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
    check_return_extension()
    check_signed_extension()
    check_extension_chain()
    check_preserved_return()


def check_preserved_return():
    before, after = Path("high-before.mir"), Path("high-after.mir")
    body = """--- |
  target triple = "aarch64"
  define void @high() { ret void }
...
---
name: high
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $w0, $w1
    %0:_(i64) = COPY $x0
    %1:_(i32) = G_TRUNC %0
    %2:_(i64) = G_ZEXT %1
    $x2 = COPY %2
    RET_ReallyLR implicit $w1
...
"""
    before.write_text(body)
    after.write_text(body[:body.index("    %1:")] + body[body.index("    $x2 ="):].replace("%2", "%0"))
    report = check(GMIR, "diff", before, after, "--forward", "--strict-ci", "--output", "high", code=4)
    row = report["runs"][0]["functions"]["high"]
    assert row["basis"] == "function-refutation" and row["scope"] == "Function"
    (w1, x0), [(old, new), preserved] = row["witness"]
    assert old == x0 & 0xffffffff and new == x0 and old != new
    assert preserved == [w1, w1]


def check_return_extension():
    fixtures = ROOT / "mir-infra/tests"
    report = check(GMIR, "diff", fixtures / "return-anyext.mir", fixtures / "return-wide.mir",
                   "--strict-ci", "--output", "choices", code=4)
    rows = report["runs"][0]["functions"]
    row = rows["copy_chain"]
    assert row["forwardStatus"] == "PROVED" and row["status"] == "UNKNOWN"
    assert "ChoicesSim.planned" in (Path("choices") / row["claim"]).read_text()
    reverse = row["reverse"]
    # The IR result is an i16 without zeroext or signext. The two results differ only in the high bits, which nobody can read.
    assert reverse == {"direction": "old_refines_new", "status": "UNKNOWN", "reason":
                       "the counterexample cannot be shown: the results can be equal in the 16 bits of the IR result type"}
    # Choosing the high bits cannot justify changing the low bit.
    row = rows["changed_low"]
    assert row["forwardStatus"] == row["status"] == "REFUTED" and row["basis"] == "function-refutation"
    # The kernel checks a difference in the 16 bits of the result for each choice of the old side.
    assert "theorem resultDiffers (ns : List Nat) : ChoiceProgram.separateBelow 16 " in (Path("choices") / row["claim"]).read_text()


def check_signed_extension():
    before, after = Path("signed-before.mir"), Path("signed-after.mir")
    source = """--- |
  target triple = "aarch64"
  define i64 @signed(i16 %x) { ret i64 0 }
  define i64 @promise(i16 %x) { ret i64 0 }
  define i64 @unsigned(i16 %x) { ret i64 0 }
...
"""
    for name, op in (("signed", "G_SEXT"), ("promise", "nneg G_ZEXT"), ("unsigned", "G_SEXT")):
        source += f"""---
name: {name}
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $h0
    %0:_(i16) = COPY $h0
    %1:_(i32) = G_ANYEXT %0
    %2:_(i64) = {op} %1
    $x0 = COPY %2
    RET_ReallyLR implicit $x0
...
"""
    before.write_text(source)
    target = source.replace("    %1:_(i32) = G_ANYEXT %0\n", "").replace("EXT %1", "EXT %0")
    prefix, _, suffix = target.rpartition("G_SEXT")
    after.write_text(prefix + "G_ZEXT" + suffix)
    report = check(GMIR, "diff", before, after, "--strict-ci", "--output", "signed", code=4)
    rows = report["runs"][0]["functions"]
    assert set(rows) == {"signed", "promise", "unsigned"}
    for name, row in rows.items():
        assert row["forwardStatus"] == "PROVED" and row["scope"] == "Function"
        fix = "Fix.extend false" if name == "unsigned" else "Fix.extend true"
        assert fix in (Path("signed") / row["claim"]).read_text()
        reverse = row["reverse"]
        counterexample(reverse, [16], 1)


def check_extension_chain():
    before, after = Path("nested-before.mir"), Path("nested-after.mir")
    body = """--- |
  target triple = "aarch64"
  define i64 @nested(i8 %x) { ret i64 0 }
...
---
name: nested
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $b0
    %0:_(i8) = COPY $b0
    %1:_(i16) = G_ANYEXT %0
    %2:_(i32) = G_ANYEXT %1
    %3:_(i64) = G_ANYEXT %2
    $x0 = COPY %3
    RET_ReallyLR implicit $x0
...
"""
    before.write_text(body)
    after.write_text(body[:body.index("    %1:")] +
                     "    %3:_(i64) = G_ANYEXT %0\n" + body[body.index("    $x0 ="):])
    report = check(GMIR, "diff", before, after, "--strict-ci", "--output", "chains")
    row = report["runs"][0]["functions"]["nested"]
    assert row["basis"] == "two-function-theorems"
    assert row["forwardStatus"] == row["reverse"]["status"] == "PROVED"
    claim = (Path("chains") / row["claim"]).read_text()
    assert claim.count("(.resize false (symExec after") == 2
    assert "ChoicesSim.planned" in claim and "theorem programVerified" in claim


def check_chain_tampering():
    claim = Path("chains/claim-0.lean")
    changed = claim.read_bytes().replace(b"(.resize false (symExec after", b"(.resize true (symExec after")
    reject_change("chains", claim, changed, b"claim rejected")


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


def check_composition(claim):
    # Keep the three rewrite proofs intact and swap only their uses.
    ordered = "InstsSim.append (InstsSim.append t0 t1) (InstsSim.append t2 tailOK)"
    swapped = "InstsSim.append (InstsSim.append t0 t2) (InstsSim.append t1 tailOK)"
    assert claim.count(ordered) == 1
    bad = Path("Swapped.lean")
    bad.write_text(claim.replace(ordered, swapped))
    result = subprocess.run(["lake", "env", "lean", bad], capture_output=True, timeout=2400)
    assert result.returncode and b"type mismatch" in result.stdout, result
    assert b"InstsSim.append t0 t2" in result.stdout, result.stdout


def reject_change(evidence, path, changed, reason):
    original = path.read_bytes()
    assert changed != original
    try:
        path.write_bytes(changed)
        rejected = subprocess.run([GMIR, "replay", "--strict", "--evidence", evidence],
                                  capture_output=True, timeout=2400)
        assert rejected.returncode and reason in rejected.stderr, rejected.stderr[-2000:]
    finally:
        path.write_bytes(original)


def check_tampering():
    claim = Path("batch/run-0/claim-0.lean")
    changed = claim.read_bytes().replace(b"InstsSim.append t0", b"InstsSim.append t1")
    reject_change("batch", claim, changed, b"claim rejected")

    # Keep all three valid local rules but change their order in the plan.
    binding = Path("batch/run-4/binding-0.json")
    data = json.loads(binding.read_bytes())
    cuts = data["slice"]["segments"]
    assert [cut["dag"] for cut in cuts] == [region["dag"] for region in data["regions"]]
    cuts[1], cuts[2] = cuts[2], cuts[1]
    changed = json.dumps(data, sort_keys=True, separators=(",", ":")).encode() + b"\n"
    reject_change(binding.parent, binding, changed, b"mismatched binding-0.json")


if __name__ == "__main__":
    assert sys.argv[1:] in (["prove"], ["replay"])
    if sys.argv[1] == "prove":
        prove()
    else:
        replay("batch", "PROVED")
        replay("both", "PROVED")
        replay("negative", "REFUTED")
        replay("masked", "UNKNOWN")
        replay("choices", "REFUTED")
        replay("signed", "REFUTED")
        binding = Path("signed/binding-0.json")
        changed = binding.read_bytes().replace(b'"fixExtensions":"sign"', b'"fixExtensions":"zero"')
        reject_change("signed", binding, changed, b"mismatched binding-0.json")
        replay("high", "REFUTED")
        replay("chains", "PROVED")
        check_chain_tampering()
        check_tampering()
