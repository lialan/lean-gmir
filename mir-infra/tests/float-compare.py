"""Check floating predicates, NaN promises and the pinned AMDGPU legalizer."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_cases
import mode_cases

gm = ".lake/build/bin/gmir"
source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-fcmp.mir"


def compare(predicate, flag=""):
    return float_cases.live([
        "%0:_(f32) = COPY $vgpr0",
        "%1:_(f32) = COPY $vgpr1",
        f"%2:_(i1) = {flag}G_FCMP floatpred({predicate}), %0, %1",
        "%3:_(i32) = G_ZEXT %2",
        "$vgpr0 = COPY %3",
        "S_ENDPGM 0, implicit $vgpr0",
    ])[0]


def load(access):
    return [
        "%0:_(p1) = G_IMPLICIT_DEF",
        f"%1:_(f32) = G_LOAD %0(p1) :: ({access})",
        "%2:_(f32) = G_FCONSTANT float 0.0",
        "%3:_(i1) = G_FCMP floatpred(oeq), %1, %2",
        "%4:_(i32) = G_ZEXT %3",
        "$vgpr0 = COPY %4",
        "S_ENDPGM 0, implicit $vgpr0",
    ]


def check_legalizer(report):
    assert report["summary"]["discovered"] == report["summary"]["proven"] == 48
    assert len(report["runs"]) == 6
    for run in report["runs"]:
        rows = run["functions"]
        assert len(rows) == 8
        for row in rows.values():
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            assert row["status"] == "PROVED" and row["scope"] == "Function"
            assert row["theorem"] == "programVerified"
        directory = Path("fcmp", run["directory"])
        packed = rows["test_fcmp_v2f16"]
        assert packed["entryPolicy"] == "gmir-entry-v2"
        assert "EntryContract.Holds inputs" in (directory / packed["claim"]).read_text()
        index = rows["test_fcmp_v3f32"]["index"]
        for program in json.loads((directory / f"binding-{index}.json").read_bytes())["effects"]:
            picks = {mi[2] for mi in program["insts"] if mi[3] == "G_IMPLICIT_DEF"}
            uses = {mi[4][0][2] for mi in program["insts"] if mi[3] == "G_FCMP:1"}
            assert len(picks) == 3 and picks == uses
        read = rows["test_fcmp_v4f32"]
        assert read["memory"]["pointerSpace"] == 1
        assert read["memory"]["transaction"]["addressSpace"] == 0
        assert "beforeRead.Refines afterRead beforeP afterP" in (directory / read["claim"]).read_text()


if sys.argv[1] == "prove":
    for side, path in enumerate(("compare-before.mir", "compare-after.mir")):
        Path(path).write_text(mode_cases.moded({
            "ordered": (compare(("oeq", "ueq")[side]), None),
            "wrong_predicate": (compare(("ogt", "olt")[side]), None),
            "added_nnan": (compare("oeq", "nnan " if side else ""), None),
        }))
    result = subprocess.run([gm, "diff", "compare-before.mir", "compare-after.mir", "--forward",
                             "--strict-ci", "--no-cache", "--output", "compare"], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == {"ordered", "wrong_predicate", "added_nnan"}
    for name, row in rows.items():
        assert row["status"] == "REFUTED" and row["scope"] == "Function", row
        assert row["theorem"] == "programVerified" and row["direction"] == "new_refines_old"
        inputs, (old, new) = row["witness"]
        assert old != new
        assert inputs[0][1][1] == (0x8000 if name == "wrong_predicate" else 0x7f800001), inputs
    changes = {"space": "volatile load (s32), addrspace 1", "alignment": "volatile load (s32), align 1",
               "nonvolatile": "load (s32)"}
    for side, path in enumerate(("load-before.mir", "load-after.mir")):
        Path(path).write_text(mode_cases.moded({
            name: (load(access if side else "volatile load (s32)"), None) for name, access in changes.items()
        }))
    result = subprocess.run([gm, "diff", "load-before.mir", "load-after.mir", "--forward",
                             "--strict-ci", "--no-cache", "--output", "guards"], capture_output=True)
    assert result.returncode == 3, (result.stdout, result.stderr)
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == changes.keys()
    for row in rows.values():
        assert row["status"] == "UNSUPPORTED" and row["reason"] == "mixed effects", row

    check_legalizer(json.loads(subprocess.check_output(
        [gm, "pass", source, "--forward", "--strict-ci", "--no-cache", "--output", "fcmp"])))
else:
    for directory in ("compare", "guards", "fcmp"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
        assert result["status"] == "ACCEPTED"
        assert result["summary"] == json.loads(Path(directory, "report.json").read_bytes())["summary"]
        if directory != "guards":
            assert result["libraryChecks"] == 1
