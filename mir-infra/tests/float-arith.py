"""Exercise the arithmetic ledger and the pinned AMDGPU square root legalizer."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_arith_cases as arithmetic
import float_cases
import region_fixtures

gm = ".lake/build/bin/gmir"
source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-fsqrt.mir"


def compare(directory, cases, code):
    paths = []
    for side in (1, 2):
        path = Path(f"{directory}-{side}.mir")
        bodies = {name: pair[side] for name, pair in cases.items()}
        path.write_text(float_cases.declared(region_fixtures.module(bodies)))
        paths.append(path)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                             "--output", directory], capture_output=True)
    assert result.returncode == code, (result.stdout, result.stderr)
    return result


def check_arithmetic():
    cases = {}
    arithmetic.arithmetic(cases)
    arithmetic.functions(cases)
    cases = {name: (ids, *float_cases.live(old, new), want)
             for name, (ids, old, new, want) in cases.items()}
    # A generic undef operand fails MachineVerifier before any function can be imported.
    invalid = compare("bad-operand", {"undef_add": cases.pop("undef_add")}, 2)
    assert b"Generic virtual register use cannot be undef" in invalid.stderr and not invalid.stdout
    report = json.loads(compare("arithmetic", cases, 4).stdout)
    rows = report["runs"][0]["functions"]
    assert len(rows) == 119 and rows.keys() == cases.keys()
    for name, row in rows.items():
        want = cases[name][3]
        if name == "untyped_add":
            # An operation on s16 has the format IEEE half, and the new side removes an addition.
            want = "REFUTED"
        if want not in ("PROVED", "REFUTED"):
            assert row["status"] == ("UNKNOWN" if name in arithmetic.OPEN else "UNSUPPORTED"), row
            assert row["reason"]
            continue
        assert row["status"] == want and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
    # The function has no input and no choice, so there is only one witness.
    trap = rows["div_new_trap"]
    assert trap["ends"] == {"old": "returns", "new": "undefined"}
    assert trap["witness"] == [[], [["returns", "fallthrough", [0x7f800000]], ["undefined"]]]
    for name in ("sum_split", "root_split"):
        old, new = rows[name]["witness"][1]
        assert old[2][0] == old[2][1] and new[2][0] != new[2][1]
    counterexample(rows["div_by_reciprocal"], [32], 1)
    # Only the negative zero changes if a positive zero is added.
    assert rows["add_plus_zero_f32"]["witness"][0][0][1][1] == 0x80000000


def check_signed_zero():
    add = ["%0:_(f32) = G_FCONSTANT float f0x80000000", "%1:_(f32) = G_FADD %0, %0"]
    flagged = [add[0], "%1:_(f32) = nsz G_FADD %0, %0"]
    out = ["$vgpr0 = COPY %1(f32)"]
    # The two reads of the operand can have different signs. LLVM can also change the sign of the sum in one use and keep the other use.
    shared = flagged + ["%2:_(f32) = G_FNEG %1", *out, "$vgpr1 = COPY %2(f32)"]
    other = ["%0:_(f32) = G_FCONSTANT float f0x00000000", "%1:_(f32) = G_FCONSTANT float 1.000000e+00", "$vgpr0 = COPY %0(f32)", "$vgpr1 = COPY %1(f32)"]
    same = ["%0:_(f32) = G_FCONSTANT float f0x00000000", "$vgpr0 = COPY %0(f32)", "$vgpr1 = COPY %0(f32)"]
    cases = {"enable_nsz": ((), add + out, flagged + out), "shared_sum": ((), shared, same),
             "shared_value": ((), shared, other)}
    rows = json.loads(compare("signed-zero", cases, 4).stdout)["runs"][0]["functions"]
    assert rows.keys() == cases.keys()
    row = rows.pop("shared_sum")
    assert row["status"] == "UNKNOWN" and row["reason"].endswith("a zero result with nsz: G_FADD") and "claim" not in row, row
    # Each read of an operand has a choice of the sign. In a counterexample, each read of the result of the old side has one too.
    for name, choices in ("enable_nsz", 2), ("shared_value", 4):
        row = rows[name]
        assert row["status"] == "REFUTED" and row["scope"] == "Function", row
        assert row["theorem"] == "programVerified" and row["direction"] == "new_refines_old"
        assert Path("signed-zero", row["claim"]).read_text().count(".mark (.flip .single)") == choices, name
    # The functions have no input. Only one sign is wrong in the first pair, and the second pair has another number.
    assert [end[2] for end in rows["enable_nsz"]["witness"][1]] == [[0x80000000], [0]]
    assert rows["shared_value"]["witness"][1][1][2] == [0, 0x3F800000]


def check_epilog():
    """The main part of a shader returns registers to its epilog. They are observed in the same way as the ones of SI_RETURN."""
    def body(*code):
        return ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", *code, "$vgpr0 = COPY %2(f32)", "SI_RETURN_TO_EPILOG implicit $vgpr0"]
    add = "%2:_(f32) = G_FADD %0, %1"
    cases = {"swapped_sum": ((), body(add), body("%2:_(f32) = G_FADD %1, %0")),
             "wrong_sum": ((), body(add), body("%2:_(f32) = G_FADD %0, %0"))}
    rows = json.loads(compare("epilog", cases, 4).stdout)["runs"][0]["functions"]
    assert {name: row["status"] for name, row in rows.items()} == {"swapped_sum": "PROVED", "wrong_sum": "REFUTED"}, rows
    assert all(row["scope"] == "Function" and row["theorem"] == "programVerified" for row in rows.values()), rows


def check_division():
    """A division and a choice next to a floating-point operation. Each side keeps its traps and its choices."""
    def body(*code, sum="%2, %3"):
        return ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", "%2:_(f32) = COPY $vgpr2", "%3:_(f32) = COPY $vgpr3",
                "%4:_(i16) = G_TRUNC %0", "%5:_(i16) = G_TRUNC %1", *code, f"%9:_(f32) = G_FADD {sum}", "$vgpr0 = COPY %8(i32)", "$vgpr1 = COPY %9(f32)"]
    divide, extend, unused = "%6:_(i16) = G_UDIV %4, %5", "%8:_(i32) = G_ANYEXT %6(i16)", "%8:_(i32) = G_ANYEXT %4(i16)"
    old, known = body(divide, extend), body(divide, "%8:_(i32) = G_ZEXT %6(i16)")
    more = "%10:_(i16) = G_CONSTANT i16 1", "%7:_(i16) = G_ADD %6, %10", "%8:_(i32) = G_ZEXT %7(i16)"
    cases = {
        "removed_trap": (body(divide, unused), body(unused, sum="%3, %2"), "PROVED"),
        "added_trap": (body(unused), body(divide, unused, sum="%3, %2"), "REFUTED"),
        "other_divisor": (old, body("%6:_(i16) = G_UDIV %5, %4", extend), "REFUTED"),
        "other_result": (old, body(divide, *more), "REFUTED"),
        "removed_division": (old, body("%8:_(i32) = G_CONSTANT i32 1"), "REFUTED"),
        "added_choice": (known, old, "REFUTED"),
        # The proof has no step for a trap of the new side.
        "kept_trap": (old, known, "UNKNOWN"),
    }
    rows = json.loads(compare("division", {name: ((), *float_cases.live(a, b)) for name, (a, b, _) in cases.items()}, 4).stdout)
    rows = rows["runs"][0]["functions"]
    assert {name: row["status"] for name, row in rows.items()} == {name: case[2] for name, case in cases.items()}, rows
    assert all(row["scope"] == "Function" and row["theorem"] == "programVerified" for name, row in rows.items() if name != "kept_trap"), rows
    assert rows["added_trap"]["ends"] == {"old": "returns", "new": "undefined"}


def check_legalizer():
    result = subprocess.run([gm, "pass", source, "--forward", "--strict-ci", "--no-cache",
                             "--output", "roots"], capture_output=True)
    assert result.returncode == 6, (result.stdout, result.stderr)
    report = json.loads(result.stdout)
    assert len(report["runs"]) == 6 and report["summary"]["discovered"] == 72
    for i, run in enumerate(report["runs"][1:], 1):
        shapes = ["f16", "v2f16", "v3f16", "v4f16"]
        if i == 5:
            shapes.extend(["bf16", "v2bf16"])
        for shape in shapes:
            row = run["functions"]["test_fsqrt_" + shape]
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            assert row["status"] == "PROVED" and row["scope"] == "Function", row
            assert row["theorem"] == "programVerified"
        row = run["functions"]["test_fsqrt_v3f16"]
        binding = json.loads(Path("roots", run["directory"], f"binding-{row['index']}.json").read_bytes())
        for program in binding["effects"]:
            assert len(program["observations"]) == 3
            picks = {mi[2] for mi in program["insts"] if mi[3] == "G_IMPLICIT_DEF"}
            uses = {mi[4][0][2] for mi in program["insts"] if mi[3] == "G_FSQRT"}
            assert len(picks) == 3 and uses == picks


if sys.argv[1] == "prove":
    check_arithmetic()
    check_signed_zero()
    check_epilog()
    check_division()
    check_legalizer()
else:
    for directory in ("arithmetic", "signed-zero", "epilog", "division", "roots"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(directory, "report.json").read_bytes())["summary"]
