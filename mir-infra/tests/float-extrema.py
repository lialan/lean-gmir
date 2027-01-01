"""Check minimum and maximum choices, shared uses and AMDGPU legalization."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_cases
import float_wide_cases as wide
import region_fixtures

gm = ".lake/build/bin/gmir"
source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel"


def verify(directory, code, *args):
    result = subprocess.run([gm, *args, "--forward", "--strict-ci", "--no-cache",
                             "--output", directory], capture_output=True)
    assert result.returncode == code, (result.stdout, result.stderr)
    return json.loads(result.stdout)["runs"]


def check_pairs():
    cases = {}
    wide.extrema(cases)
    extra = {}
    wide.functions(extra)
    for name, case in extra.items():
        if name.startswith(("fmin", "fmax", "clamp_", "minimum_", "sum_of_minimum")) or name in (
                "flag_fminnum", "flag_fmaximumnum", "untyped_fminnum", "untyped_fmaximumnum"):
            cases[name] = case
    cases = {name: (ids, *float_cases.live(old, new), want)
             for name, (ids, old, new, want) in cases.items()}
    paths = []
    for side in (1, 2):
        path = Path(f"extrema-{side}.mir")
        bodies = {name: pair[side] for name, pair in cases.items()}
        path.write_text(float_cases.declared(region_fixtures.module(bodies)))
        paths.append(path)
    run, = verify("extrema", 4, "diff", *paths)
    rows = run["functions"]
    assert len(rows) == 313 and rows.keys() == cases.keys()
    for name, row in rows.items():
        want = cases[name][3]
        if name.startswith("untyped_"):
            # An operation on s16 has the format IEEE half. The minimum of a value and itself can be this value.
            want = "PROVED"
        if want not in ("PROVED", "REFUTED"):
            assert row["status"] == ("UNKNOWN" if name in wide.OPEN else "UNSUPPORTED"), row
            assert row["reason"]
            continue
        assert row["status"] == want and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
    for name in ("fminnum_split", "fmaximum_split"):
        old, new = rows[name]["witness"][1]
        assert old[2][0] == old[2][1] and new[2][0] != new[2][1]
    for op in ("min", "max"):
        counterexample(rows[f"f{op}num_ieee_self"], [32], 1)
        # The operands are constants, and only one zero is correct.
        old, new = rows[f"f{op}imum_zeros_plus_minus_wrong"]["witness"][1]
        assert [old[2][0], new[2][0]] == ([1 << 31, 0] if op == "min" else [0, 1 << 31])
    counterexample(rows["clamp_exchanged"], [32] * 3, 1)


def check_pass(op):
    runs = verify(op, 6, "pass", source / f"legalize-{op}.mir")
    assert len(runs) == 2
    for i, run in enumerate(runs):
        assert len(run["functions"]) == 7
        for name, row in run["functions"].items():
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            if "_nsz_" in name:
                assert row["status"] == "UNSUPPORTED", row
                assert f"unsupported G_{op.upper()}: instruction flags" in row["reason"], row
                continue
            assert row["status"] == "PROVED" and row["scope"] == "Function", row
            assert row["theorem"] == "programVerified"
            path = Path(op, run["directory"], f"binding-{row['index']}.json")
            old, new = json.loads(path.read_bytes())["effects"]
            assert old["terminal"] == new["terminal"] == "SI_RETURN"
            if i == 0:
                ops = [mi[3] for mi in new["insts"]]
                lanes = 2 if "_v2" in name else 1
                assert ops.count("G_" + op[:4].upper() + "NUM_IEEE") == lanes
                assert ops.count("G_SELECT") == ops.count("G_FCMP:7") == (0 if "_nnan_" in name else lanes)


def check_number(op, runs):
    assert len(runs) == 5
    for i, run in enumerate(runs):
        assert len(run["functions"]) == 18
        for name, row in run["functions"].items():
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            if name.endswith("ieee_mode_off") or "_nnan_" in name:
                assert row["status"] == "UNSUPPORTED" and row["reason"], row
                continue
            packed = "_constant_vector_" in name
            guarded = name.endswith("_nnan")
            if guarded or "_nonNaN_" in name or "_constant_argument_" in name or (packed and i):
                assert row["status"] == "PROVED" and row["scope"] == "Function", row
                assert row["theorem"] == "programVerified"
            else:
                # Unconstrained NaN payloads or promotion through f32 on SI.
                assert row["status"] == "UNKNOWN" and row["reason"], row
            path = Path(op, run["directory"], f"binding-{row['index']}.json")
            old, new = json.loads(path.read_bytes())["effects"]
            ops = [mi[3] for mi in new["insts"]]
            if guarded:
                assert "G_" + op.upper() + "!nnan" in [mi[3] for mi in old["insts"]]
                assert "G_" + op.upper() + "_IEEE!nnan" in ops
            if "_nonNaN_" in name:
                assert ops.count("G_FCANONICALIZE") == 2
                assert sum(inst.endswith("NUM_IEEE") for inst in ops) == 2
            if packed:
                assert ops.count("G_FPEXT") == (0 if i else 4)
                assert ops.count("G_" + op.upper() + "_IEEE") == 2


if sys.argv[1] == "prove":
    check_pairs()
    check_pass("fminimum")
    check_pass("fmaximum")
    for op in ("fminnum", "fmaxnum"):
        check_number(op, verify(op, 6, "pass", source / f"legalize-{op}.mir"))
else:
    for directory in ("extrema", "fminimum", "fmaximum", "fminnum", "fmaxnum"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(directory, "report.json").read_bytes())["summary"]
