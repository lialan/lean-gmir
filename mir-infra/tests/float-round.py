"""Check integral rounding and floating-point selection with real AMDGPU combines and legalizations."""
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


def combine(stage):
    return [subprocess.check_output([llc, *fixtures.TARGET, "-verify-machineinstrs",
                                      "-run-pass=" + run, root / f"tests/dround/{stage}.mir",
                                      "-o", "-"], text=True) for run in ("none", stage)]


def check_folds():
    texts = combine("amdgpu-prelegalizer-combiner")
    rows = compare("folds", texts, 0)
    assert rows.keys() == {op.lower() for op in fixtures.TIES}
    for op in fixtures.TIES:
        assert f"= {op} %0" in texts[0] and op not in texts[1]
        check(rows[op.lower()], "PROVED")


def check_controls():
    cases = fixtures.Production.cases
    rows = compare("rounding", fixtures.Production.texts(cases), 4)
    assert len(rows) == 53 and rows.keys() == cases.keys()
    for name, row in rows.items():
        if name.endswith("_dynamic"):
            assert row["status"] == "UNSUPPORTED" and "environment" in row["reason"], row
        elif cases[name][-1].startswith("undefined: "):
            assert row["status"] == "UNSUPPORTED", row
            assert row["reason"] == "IMPLICIT_DEF: %0 depends on a register without a value, and it has more than one use", row
        elif cases[name][-1].startswith("proof: "):
            assert row["status"] == "UNKNOWN" and row["reason"], row
        else:
            check(row, cases[name][-1])
    for op, want in fixtures.TIES.items():
        # The functions of these cases have no input, so each has only one witness.
        row = rows[op.lower() + "_wrong_tie"]
        old, new = row["witness"][1]
        assert old[2] == [fixtures.THREE if want == 3 else fixtures.TWO]
        assert new[2] == [fixtures.TWO if want == 3 else fixtures.THREE]
    assert rows["flushed"]["environment"]["fp32Input"] == "preservesign"
    assert len(rows["vector_split"]["entry"]) == 2

    for name, expected in (
        ("packed_reversed", [[0, 0x3C00], [0x3C00, 0]]),
        ("clamp_order", [[fixtures.ONE], [0]]),
        ("reversed_bounds", [[0], [fixtures.HALF]]),
        ("median_zero", [[0], [0x80000000]]),
        ("median_output_only", [[0], [1]]),
        ("clamp_output_only", [[0], [1]]),
    ):
        assert [end[2] for end in rows[name]["witness"][1]] == expected


def check_selection():
    texts = combine("amdgpu-regbank-combiner")
    rows = compare("selection", texts, 0)
    assert rows.keys() == {"median", "clamped"}
    for name, op in (("median", fixtures.MED), ("clamped", fixtures.CLAMP)):
        assert op not in texts[0] and op in texts[1]
        check(rows[name], "PROVED")
    # gfx1250 ignores the YAML mode bit. Reject a conflicting IR contract.
    disabled = [text.replace('attributes #0 = {', 'attributes #0 = { "amdgpu-dx10-clamp"="false"')
                for text in texts]
    refused = compare("no-clamp", disabled, 3)
    assert refused.keys() == rows.keys()
    for row in refused.values():
        assert row["status"] == "UNSUPPORTED" and "environment" in row["reason"], row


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
    check_selection()
    check_legalizer()
else:
    for directory in ("folds", "rounding", "selection", "no-clamp", "ceil"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == (directory != "no-clamp")
        assert result["summary"] == json.loads(Path(directory, "report.json").read_bytes())["summary"]
