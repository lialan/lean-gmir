"""Check integral rounding with real AMDGPU combines and legalizations."""
from contextlib import chdir
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
with chdir(root):
    import test_dround as fixtures

gm = ".lake/build/bin/gmir"
llc = root / ".build/llvm/out/bin/llc"
os.environ["GMIR_LLC"] = str(llc)


def compare(directory, texts, code):
    paths = []
    for side, text in enumerate(texts):
        path = Path(f"{directory}-{side}.mir")
        path.write_text(text)
        paths.append(path)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                             "--output", directory], capture_output=True)
    assert result.returncode == code, (result.stdout, result.stderr)
    run, = json.loads(result.stdout)["runs"]
    return run["functions"]


def check(row, want):
    assert row["status"] == want and row["direction"] == "new_refines_old", row
    assert row["scope"] == "Function" and row["theorem"] == "programVerified", row


def check_folds():
    stage = "amdgpu-prelegalizer-combiner"
    texts = [subprocess.check_output([llc, *fixtures.TARGET, "-verify-machineinstrs",
                                      "-run-pass=" + run, root / f"tests/dround/{stage}.mir",
                                      "-o", "-"], text=True) for run in ("none", stage)]
    rows = compare("folds", texts, 0)
    assert rows.keys() == {op.lower() for op in fixtures.TIES}
    for op in fixtures.TIES:
        assert f"= {op} %0" in texts[0] and op not in texts[1]
        check(rows[op.lower()], "PROVED")


def check_controls():
    cases = {name: case for name, case in fixtures.Production.cases.items()
             if name.startswith("g_") or name in (
                 "negative_zero", "positive_zero", "negative_infinity", "positive_infinity",
                 "quiet_payload", "signal_quieted", "negative_tie", "gradual", "flushed", "vector_split")}
    rows = compare("rounding", fixtures.Production.texts(cases), 4)
    assert len(rows) == 24 and rows.keys() == cases.keys()
    for name, row in rows.items():
        if name.endswith("_dynamic"):
            assert row["status"] == "UNSUPPORTED" and "environment" in row["reason"], row
        else:
            check(row, cases[name][-1])
    for op, want in fixtures.TIES.items():
        row = rows[op.lower() + "_wrong_tie"]
        old, new = row["witness"][1]
        assert old[2] == [fixtures.THREE if want == 3 else fixtures.TWO]
        assert new[2] == [fixtures.TWO if want == 3 else fixtures.THREE]
    assert rows["flushed"]["environment"]["fp32Input"] == "preservesign"
    assert len(rows["vector_split"]["entry"]) == 2


def check_legalizer():
    source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-fceil.mir"
    result = subprocess.run([gm, "pass", source, "--forward", "--strict-ci", "--no-cache",
                             "--output", "ceil"], capture_output=True)
    assert result.returncode == 6, (result.stdout, result.stderr)
    report = json.loads(result.stdout)
    assert len(report["runs"]) == 6 and report["summary"]["discovered"] == 36
    for i, run in enumerate(report["runs"]):
        for shape in ("f16", "f32", "f64", "v2f16", "v2f32", "v2f64"):
            row = run["functions"]["test_fceil_" + shape]
            if i == 0 and shape.endswith("f64"):
                assert row["status"] == "UNSUPPORTED" and "intrinsic" in row["reason"]
            elif (i < 2 and shape == "f16") or (i < 3 and shape == "v2f16"):
                assert row["status"] == "UNKNOWN" and row["reason"]
            else:
                assert row["pairCheck"] == "pass"
                check(row, "PROVED")


if sys.argv[1] == "prove":
    check_folds()
    check_controls()
    check_legalizer()
else:
    for directory in ("folds", "rounding", "ceil"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(directory, "report.json").read_bytes())["summary"]
