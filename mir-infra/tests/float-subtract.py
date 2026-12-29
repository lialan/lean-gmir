"""Check subtraction as addition of a negated operand under value promises."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
from fastmath_cases import op, run
from float_cases import declared, live
from region_fixtures import module

gm = ".lake/build/bin/gmir"
source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-fsub.mir"


def check_pairs():
    cases = {}
    for ty, flags in (("f16", "nnan "), ("f32", "nnan ninf nsz "), ("f64", "nnan nsz ")):
        sub = run("xy", op("r", "G_FSUB", "x", "y", flags=flags, ty=ty), ty=ty)
        add = run("xy", op("n", "G_FNEG", "y", ty=ty),
                  op("r", "G_FADD", "x", "n", flags=flags, ty=ty), ty=ty)
        cases[ty] = live(sub, add)
        cases[ty + "_reverse"] = live(add, sub)
        if ty == "f32":
            cases["missing_neg"] = live(sub, run("xy", op("r", "G_FADD", "x", "y", flags=flags)))
    paths = [Path("old.mir"), Path("new.mir")]
    for side, path in enumerate(paths):
        path.write_text(declared(module({name: pair[side] for name, pair in cases.items()})))
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                             "--output", "pairs"], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == cases.keys()
    for name, row in rows.items():
        assert row["status"] == ("REFUTED" if name == "missing_neg" else "PROVED"), row
        assert row["scope"] == "Function" and row["direction"] == "new_refines_old"
        assert row["theorem"] == "programVerified"
    inputs, ends = rows["missing_neg"]["witness"]
    assert [r[1][1] for r in inputs] == [0x3f800000, 0x3f800000]
    assert [end[2] for end in ends] == [[0], [0x40000000]]


def check_legalizer():
    result = subprocess.run([gm, "pass", source, "--forward", "--strict-ci", "--no-cache",
                             "--output", "subtract"], capture_output=True)
    assert result.returncode == 6, (result.stdout, result.stderr)
    check_report(json.loads(result.stdout))


def check_report(report):
    assert len(report["runs"]) == 5 and report["summary"]["discovered"] == 55
    for run_result in report["runs"]:
        rows = run_result["functions"]
        assert len(rows) == 11
        # Keep all return lanes from the fifteen Python function proofs.
        for ty, lanes in (("v2f32", 2), ("v2f32_flags", 2), ("v3f32", 3)):
            vector = rows["test_fsub_" + ty]
            assert vector["status"] == "PROVED" and vector["scope"] == "Function", vector
            assert vector["direction"] == "new_refines_old" and vector["theorem"] == "programVerified"
            assert len(vector["entry"]) == 2 * lanes
            assert vector["exit"].split(",") == [name for name, _ in vector["entry"][:lanes]]
        row = rows["test_fsub_f64_fmf"]
        assert row["status"] == "PROVED" and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old" and row["pairCheck"] == "pass"
        assert row["theorem"] == "programVerified"
        claim = Path("subtract", run_result["directory"], row["claim"]).read_text()
        assert ".arith .sub .double" in claim and ".arith .add .double" in claim
        assert claim.count(".mark (.flip .double)") == 4
        # Extra NaN payloads depend on the operation in the unguarded case.
        assert rows["test_fsub_f64"]["status"] == "UNKNOWN"


if sys.argv[1] == "prove":
    check_pairs()
    check_legalizer()
else:
    for directory in ("pairs", "subtract"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(directory, "report.json").read_bytes())["summary"]
