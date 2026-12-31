"""Check nnan at the inputs and at the result of a floating operation."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_cases
import mode_cases

gm = ".lake/build/bin/gmir"


def cases(after):
    flag = "nnan " if after else ""
    return {
        "nan_result": ([
            "%0:_(f32) = G_FCONSTANT float f0x7F800000",
            "%1:_(f32) = G_FCONSTANT float 0.0",
            f"%2:_(f32) = {flag}G_FMUL %0, %1",
            "$vgpr0 = COPY %2",
        ], None),
        "nan_operand": (float_cases.live([
            "%0:_(f32) = COPY $vgpr0",
            f"%1:_(f64) = {flag}G_FPEXT %0",
            "$vgpr0_vgpr1 = COPY %1",
        ])[0], None),
    }


if sys.argv[1] == "prove":
    for side, name in enumerate(("old.mir", "new.mir")):
        Path(name).write_text(mode_cases.moded(cases(side)))
    result = subprocess.run([gm, "diff", "old.mir", "new.mir", "--forward", "--strict-ci",
                             "--no-cache", "--output", "nan-flags"], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == cases(False).keys()
    for name, row in rows.items():
        assert row["status"] == "REFUTED" and row["scope"] == "Function", row
        inputs, (old, new) = row["witness"]
        assert new == ["returns", "fallthrough", [None]]
        if name == "nan_operand":
            counterexample(row, [32], 1)
        else:
            # The operands are constants, so there is only one witness.
            assert inputs == [] and old[2] == [0x7fc00000]

    source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-fpext.mir"
    result = subprocess.run([gm, "pass", source, "--forward", "--strict-ci", "--no-cache",
                             "--output", "fpext"], capture_output=True)
    assert result.returncode == 6, (result.stdout, result.stderr)
    report = json.loads(result.stdout)
    rows = report["runs"][0]["functions"]
    assert len(rows) == report["summary"]["discovered"] == 11
    assert report["summary"]["proven"] == 10
    for name, row in rows.items():
        assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
        if name == "test_fpext_f16_to_f64":
            # Different operations may admit different extra NaN payloads.
            assert row["status"] == "UNKNOWN" and "claim" not in row
            continue
        assert row["status"] == "PROVED" and row["scope"] == "Function", row
        assert row["theorem"] == "programVerified"
    wide = rows["test_fpext_v2f16_to_v2f64"]
    assert wide["entryPolicy"] == "gmir-entry-v2" and wide["widths"] == [16, 16]
    claim = Path("fpext", wide["claim"]).read_text()
    assert claim.count(".fpClass 1020") == 8
    undef = rows["test_fpext_v4f16_to_v4f32"]
    before, after = Path("fpext", undef["claim"]).read_text().split("def afterA")
    assert before.count(".pick 16 ") == after.count(".pick 16 ") == 4

    source = source.with_name("legalize-fptrunc.mir")
    result = subprocess.run([gm, "pass", source, "--forward", "--strict-ci", "--no-cache",
                             "--output", "fptrunc"], capture_output=True)
    assert result.returncode == 6, (result.stdout, result.stderr)
    report = json.loads(result.stdout)
    assert report["counts"] == {"PROVED": 4, "UNKNOWN": 3, "UNSUPPORTED": 1}
    for name, row in report["runs"][0]["functions"].items():
        assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
        if name == "test_fptrunc_s64_to_s16_afn":
            # The flag is also on a G_ANYEXT.
            assert row["status"] == "UNSUPPORTED" and "flags" in row["reason"]
        elif name.endswith("_afn"):
            assert row["status"] == "UNKNOWN" and "afn of G_FPTRUNC" in row["reason"] and "claim" not in row
        elif name.endswith(("s64_to_s16", "v2s64_to_v2s16")):
            # Keep the full integer rounding computation in the obligation.
            assert row["status"] == "UNKNOWN" and "claim" not in row
            path = Path("fptrunc", f"binding-{row['index']}.json")
            old, new = json.loads(path.read_bytes())["effects"]
            assert any(mi[3] == "G_FPTRUNC" for mi in old["insts"])
            assert {"G_ADD", "G_SUB", "G_SMIN", "G_SMAX"} <= {mi[3] for mi in new["insts"]}
        else:
            assert row["status"] == "PROVED" and row["scope"] == "Function"
            assert row["theorem"] == "programVerified"
else:
    for directory in ("nan-flags", "fpext", "fptrunc"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(directory, "report.json").read_bytes())["summary"]
