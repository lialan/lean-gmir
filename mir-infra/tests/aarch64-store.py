"""Keep ordered stores and AArch64 return registers in one theorem."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import changed_bytes, check_inputs

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64"
real = Path("shift-logic")
controls = Path("store-return")


def fixture(target):
    names = ("unchanged", "result", "payload", "reordered", "second_output")
    text = '--- |\n  target triple = "aarch64-linux-gnu"\n'
    for name in names:
        text += f"  define void @{name}() {{ ret void }}\n"
    text += "...\n"
    for name in names:
        text += f"""---
name: {name}
body: |
  bb.0:
    liveins: $x1
    %0:_(p0) = COPY $x1
    %1:_(i32) = G_CONSTANT i32 7
    %2:_(i32) = G_CONSTANT i32 13
"""
        stores = [1]
        if name == "reordered":
            stores = [2, 1] if target else [1, 2]
        if target and name == "payload":
            stores = [2]
        for value in stores:
            text += f"    G_STORE %{value}, %0 :: (store (i32))\n"
        if target and name == "unchanged":
            text += "    %3:_(i32) = COPY %2\n    $w0 = COPY %3\n"
        else:
            text += f"    $w0 = COPY %{1 if target and name == 'result' else 2}\n"
        if name == "second_output":
            text += f"    $w2 = COPY %{2 if target else 1}\n"
        text += "    RET_ReallyLR implicit $w0\n...\n"
    return text


def check_controls():
    for target, path in enumerate(("store-old.mir", "store-new.mir")):
        Path(path).write_text(fixture(target))
    run = subprocess.run([gm, "diff", "store-old.mir", "store-new.mir", "--forward",
                          "--strict-ci", "--no-cache", "--output", controls], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    report = json.loads(run.stdout)
    assert report["counts"] == {"PROVED": 1, "REFUTED": 4}, report
    rows = report["runs"][0]["functions"]
    assert rows["unchanged"]["status"] == "PROVED"
    # The registers and the stored bytes are constants. Only the address can have more than one value.
    for name, change, values in [
        ("result", [], [[13], [7]]),
        ("payload", [(0, 7, 13)], [[13], [13]]),
        ("reordered", [(0, 13, 7)], [[13], [13]]),
        ("second_output", [], [[13, 7], [13, 13]]),
    ]:
        row = rows[name]
        assert row["status"] == "REFUTED" and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old"
        (inputs, probes), registers = row["witness"]
        check_inputs(inputs, [64])
        assert changed_bytes(probes) == change and registers == values, row
        claim = (controls / row["claim"]).read_text()
        assert "theorem returnsNormally" in claim and "not_refinesOn_of_refutes" in claim


def check_pass():
    report = json.loads(subprocess.check_output([
        gm, "pass", source / "shift-logic.ll", "--pass", "legalizer",
        "--run", "llc -mtriple=aarch64-linux-gnu -global-isel -global-isel-abort=1 %s",
        "--forward", "--strict-ci", "--no-cache", "--output", real]))
    assert report["counts"] == {"PROVED": 8}, report
    rows = report["runs"][0]["functions"]
    for name in ("apint_type_mismatch", "lshr_or_extra_use"):
        row = rows[name]
        assert row["scope"] == "Function" and row["direction"] == "new_refines_old"
        assert row["memory"]["spaces"] == [0] and row["pairCheck"] == "pass"
        claim = (real / row["claim"]).read_text()
        if name == "lshr_or_extra_use":
            assert "refines_of_fixedExit" in claim and 'RET_ReallyLR" obs' in claim
        else:
            assert "MemorySim.store" in claim and 'RET_ReallyLR" []' in claim


if sys.argv[1] == "prove":
    check_controls()
    check_pass()
else:
    for folder in (controls, real):
        replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", folder]))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    rows = json.loads((real / "report.json").read_bytes())["runs"][0]["functions"]
    claim = real / rows["lshr_or_extra_use"]["claim"]
    original = claim.read_text()
    try:
        claim.write_text(original.replace('RET_ReallyLR" obs', 'RET_ReallyLR" []'))
        bad = subprocess.run([gm, "replay", "--strict", "--evidence", real], capture_output=True)
        assert bad.returncode != 0 and b"claim rejected" in bad.stderr, bad.stderr
    finally:
        claim.write_text(original)
