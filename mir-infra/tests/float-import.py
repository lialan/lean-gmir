"""Check floating constants, conversion choices and all physical outputs."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests"))
import convert_cases
import float_cases
# The undef operand is invalid MIR. Exercise all valid pairs here.
base = float_cases.build()
_, folded, kept, _ = base["trip_in_branch"]
cases = {}
cases["branch_write"] = (), folded, kept.replace("i32 7", "i32 9"), "REFUTED"
cases["branch_bfloat"] = (), folded.replace("f16", "bf16"), kept.replace("f16", "bf16"), "PROVED"
cases["branch_untyped"] = (), folded.replace("f16", "s16"), kept.replace("f16", "s16"), "fp-format-unknown"
cases.update((k, v) for k, v in base.items() if k != "undef_operand")
conversions = convert_cases.build()
assert cases.keys().isdisjoint(conversions)
cases.update(conversions)

# Exercise legalization across the physical return register, including the
# unconstrained upper bits of a narrow result and both halves of an i64.
for sign, ext in (("S", "SEXT"), ("U", "ZEXT")):
    op = f"G_FPTO{sign}I"
    widened = ["%1:_(f32) = G_FPEXT %0(f16)", f"%2:_(i32) = {op} %1(f32)"]
    narrow = convert_cases.function("f16", f"%1:_(i15) = {op} %0(f16)",
                                    "%2:_(i32) = G_ANYEXT %1(i15)", result="%2", ty="i32")
    cases[f"widen_{sign}"] = (), *float_cases.live(narrow, convert_cases.function(
        "f16", *widened, result="%2", ty="i32")), "PROVED"
    wide = convert_cases.conversion(op, "f16", "i64")
    cases[f"via_i32_{sign}"] = (), *float_cases.live(wide, convert_cases.function(
        "f16", *widened, f"%3:_(i64) = G_{ext} %2(i32)", result="%3", ty="i64")), "PROVED"
    if sign == "S":
        cases["wrong_high_bits"] = (), *float_cases.live(wide, convert_cases.function(
            "f16", *widened, "%3:_(i64) = G_ZEXT %2(i32)", result="%3", ty="i64")), "REFUTED"


def module(side):
    text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    for name in cases:
        text += f'  define void @{name}() "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" {{ ret void }}\n'
    for name, case in cases.items():
        text += f"...\n---\nname: {name}\nbody: |\n"
        lines = case[side].splitlines() if isinstance(case[side], str) else case[side]
        if not lines[0].startswith("bb."):
            lines = ["bb.0:", *lines]
        text += "".join(("  " if line.startswith("bb.") else "    ") + line + "\n" for line in lines)
    path = Path(f"import-{side}.mir")
    path.write_text(float_cases.declared(text + "...\n"))
    return path


if sys.argv[1] == "prove":
    p = subprocess.run([gm, "diff", module(1), module(2), "--forward", "--strict-ci",
                        "--output", "float-import"], text=True, capture_output=True)
    assert p.returncode == 4, (p.stdout, p.stderr)
    rows = json.loads(p.stdout)["runs"][0]["functions"]
    assert rows.keys() == cases.keys()
    for name, row in rows.items():
        want = cases[name][-1]
        if name == "trip_to_empty_branch":
            # The edge proof also works when no instructions remain in the arm.
            want = "PROVED"
        if name == "neg_s16":
            # Negating the sign bit twice works for either 16-bit format.
            want = "PROVED"
        if want not in ("PROVED", "REFUTED"):
            assert row["status"] == ("UNKNOWN" if want is None else "UNSUPPORTED"), row
            continue
        assert row["scope"] == "Function" and row["status"] == want, row
        assert row["direction"] == "new_refines_old"
        if name.startswith("import_quieted_"):
            ty = name.split("_")[-1]
            bits = float_cases.boundary(ty)
            quiet = 1 << (float_cases.FRACTION[ty] - 1)
            pairs = [[x, x | quiet if i == 14 else x] for i, x in enumerate(bits)]
            assert row["witness"] == [[], pairs], row
    assert rows["wrong_high_bits"]["exit"] == "VGPR4_VGPR5"
    assert rows["wrong_high_bits"]["witness"] == [
        [[32, [1048576, 0xbc00]]],
        [["returns", "fallthrough", [(1 << 64) - 1]], ["returns", "fallthrough", [(1 << 32) - 1]]]]
    # Direct rounding to bfloat differs from rounding through binary32.
    assert rows["twice_bf16"]["witness"] == [
        [[32, [1048576, 0x1010001]]],
        [["returns", "fallthrough", [0x4B81]], ["returns", "fallthrough", [0x4B80]]]]
    assert [end[2] for end in rows["s_from_sat_f32_i8"]["witness"][1]] == [[0], [None]]
    assert [end[2] for end in rows["trip_at_2_24_1"]["witness"][1]] == [[1 << 24], [(1 << 24) + 1]]
    assert rows["site_and_masks"]["exit"] == "VGPR0,VGPR1"
    assert "effects or flags" in rows["ui_flag"]["reason"]
    assert "typed IEEE conversion" in rows["unused_s16"]["reason"]
    for name in ("trip_in_branch", "reverse_in_branch", "branch_bfloat", "branch_write"):
        assert rows[name]["profile"] == "amdgpu-fp-cfg/v1" and rows[name]["blocks"] == 3
        assert rows[name]["exit"] == "VGPR0,VGPR3"
    assert rows["branch_write"]["ends"] == {"old": "returns", "new": "returns"}
    assert rows["trip_to_empty_branch"]["exit"] == "VGPR0"
    assert rows["reverse_in_branch"]["witness"][1] == [
        ["returns", "S_ENDPGM 0", [0x7c01, 7]], ["returns", "S_ENDPGM 0", [0x7e00, 7]]]
    assert [end[2][1] for end in rows["branch_write"]["witness"][1]] == [7, 9]
    assert rows["vector_f16"]["exit"] == "VGPR0[0:2xi16],VGPR0[1:2xi16]"
    assert rows["fused"]["profile"] == "amdgpu-fp-choice/v1"
    before, after = rows["split"]["witness"][1]
    assert before[2][0] == before[2][1] and after[2][0] != after[2][1]
else:
    # Removing a physical write from the observation set must invalidate replay.
    path = Path("float-import/binding-0.json")
    original = path.read_bytes()
    binding = json.loads(original)
    assert binding["observations"].pop() == [32, 1048579]
    try:
        path.write_text(json.dumps(binding, separators=(",", ":"), sort_keys=True) + "\n")
        bad = subprocess.run([gm, "replay", "--strict", "--evidence", "float-import"],
                             text=True, capture_output=True)
        assert bad.returncode and "mismatched binding-0.json" in bad.stderr, bad
    finally:
        path.write_bytes(original)
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "float-import"]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
