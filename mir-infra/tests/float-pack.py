"""Verify packed half results and both complete ANYEXT writebacks."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_cases
import mode_cases

gm = ".lake/build/bin/gmir"


def add(shift):
    lines = ["%0:_(<2 x f16>) = COPY $vgpr0", "%1:_(<2 x f16>) = COPY $vgpr1",
             "%2:_(<2 x f16>) = G_FADD %0, %1"]
    if shift is None:
        return float_cases.live([*lines, "$vgpr0 = COPY %2"])[0]
    return float_cases.live([*lines,
        "%3:_(i32) = G_BITCAST %2(<2 x f16>)",
        "%4:_(f16), %5:_(f16) = G_UNMERGE_VALUES %3(i32)",
        "%6:_(i32) = G_ZEXT %4",
        "%7:_(i32) = G_ZEXT %5",
        f"%8:_(i32) = G_CONSTANT i32 {shift}",
        "%9:_(i32) = G_SHL %7, %8",
        "%10:_(i32) = G_OR %6, %9",
        "%11:_(<2 x f16>) = G_BITCAST %10(i32)",
        "$vgpr0 = COPY %11",
    ])[0]


if sys.argv[1] == "prove":
    for side, name in enumerate(("old.mir", "new.mir")):
        cases = {key: (add(shift if side else None), None)
                 for key, shift in (("packing", 16), ("misplaced", 17))}
        Path(name).write_text(mode_cases.moded(cases))
    result = subprocess.run([gm, "diff", "old.mir", "new.mir", "--forward", "--strict-ci",
                             "--no-cache", "--output", "packed"], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == cases.keys()
    for row in rows.values():
        assert row["direction"] == "new_refines_old" and row["scope"] == "Function"
        assert row["entryPolicy"] == "gmir-entry-v2" and row["widths"] == [16] * 4
    assert rows["packing"]["status"] == "PROVED"
    assert rows["misplaced"]["status"] == "REFUTED"
    inputs, (old, new) = rows["misplaced"]["witness"]
    assert inputs == [[16, [1048576 + i, 0x7c01]] for i in range(4)]
    assert old == ["returns", "fallthrough", [0x7e00, 0x7e00]]
    assert new == ["returns", "fallthrough", [0x7e00, 0xfc00]]

    source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-fptrunc.mir"
    result = subprocess.run([gm, "pass", source, "--forward", "--strict-ci", "--no-cache",
                             "--output", "fptrunc"], capture_output=True)
    assert result.returncode == 6, (result.stdout, result.stderr)
    report = json.loads(result.stdout)
    rows = report["runs"][0]["functions"]
    assert len(rows) == report["summary"]["discovered"] == 8
    for shape in ("s32_to_s16", "s64_to_s32", "v2s32_to_v2s16", "v2s64_to_v2s32"):
        row = rows["test_fptrunc_" + shape]
        assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
        assert row["status"] == "PROVED" and row["scope"] == "Function", row
    packed = rows["test_fptrunc_v2s32_to_v2s16"]
    assert packed["entryPolicy"] == "gmir-entry-v2" and packed["widths"] == [32, 32]
    claim = Path("fptrunc", packed["claim"]).read_text()
    assert claim.count('oneBlock "fallthrough" [(32,1048576),(32,1048577)]') == 2
    assert claim.count("FPConvert.anyext_output") == 2
else:
    for directory in ("packed", "fptrunc"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(directory, "report.json").read_bytes())["summary"]
