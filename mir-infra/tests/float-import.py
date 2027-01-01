"""Check floating constants, conversion choices and all physical outputs."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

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
# The proof of branches with conversions has no opcode of AMDGPU. The answer must name no verdict.
TARGET = {"scan": "%20:_(i32) = G_AMDGPU_FFBH_U32 %5(i32)", "byte": "%20:_(f32) = G_AMDGPU_CVT_F32_UBYTE1 %5",
          "minimum": "%20:_(i32) = G_AMDGPU_SMIN3 %5, %5, %5"}
for name, line in TARGET.items():
    ty = "f32" if name == "byte" else "i32"
    cases[f"branch_{name}"] = (), *(body.replace("$vgpr0 = COPY %5(i32)", f"{line}\n$vgpr0 = COPY %20({ty})")
                                   for body in (folded, kept)), "target-opcode"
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

    bit = convert_cases.conversion(f"G_{sign}ITOFP", "i1", "f32")
    selected = convert_cases.function(
        "i1", convert_cases.constant("f32", 0xbf800000 if sign == "S" else 0x3f800000, "%1"),
        convert_cases.constant("f32", 0, "%2"), "%3:_(f32) = G_SELECT %0(i1), %1, %2",
        result="%3", ty="f32")
    cases[f"select_bit_{sign}"] = (), *float_cases.live(bit, selected), "PROVED"
    if sign == "U":
        cases["wrong_bit_sign"] = (), *float_cases.live(
            convert_cases.conversion("G_SITOFP", "i1", "f32"), selected), "REFUTED"

    # The intermediate conversion is exact. Only the final cast rounds.
    half = convert_cases.conversion(f"G_{sign}ITOFP", "i16", "f16")
    promote = (["%1:_(i32) = G_SEXT_INREG %0, 16"] if sign == "S" else
               ["%4:_(i32) = G_CONSTANT i32 65535", "%1:_(i32) = G_AND %0, %4"])
    single = convert_cases.function(
        "i32", *promote, f"%2:_(f32) = G_{sign}ITOFP %1(i32)", "%3:_(f16) = G_FPTRUNC %2(f32)",
        result="%3", ty="f16")
    cases[f"via_single_{sign}"] = (), *float_cases.live(half, single), "PROVED"
    if sign == "U":
        bad = [line.replace("65535", "65534") for line in single]
        cases["wrong_mask"] = (), *float_cases.live(half, bad), "REFUTED"

    trunc = ["%2:_(i1) = G_TRUNC %1(i32)", "S_ENDPGM 0, implicit %2(i1)"]
    direct = ["%0:_(f32) = COPY $vgpr0", f"%1:_(i1) = {op} %0(f32)", "S_ENDPGM 0, implicit %1(i1)"]
    expanded = [direct[0], f"%1:_(i32) = {op} %0(f32)", *trunc]
    cases[f"truncate_bit_{sign}"] = (), *float_cases.live(direct, expanded), "PROVED"

vector = ["%0:_(<2 x i32>) = COPY $vgpr0_vgpr1", "%1:_(<2 x f32>) = G_SITOFP %0",
          "$vgpr4_vgpr5 = COPY %1(<2 x f32>)"]
for label, lanes, verdict in (("ordered", "%3, %4", "PROVED"), ("swapped", "%4, %3", "REFUTED")):
    scalar = [vector[0], "%1:_(i32), %2:_(i32) = G_UNMERGE_VALUES %0",
              "%3:_(f32) = G_SITOFP %1", "%4:_(f32) = G_SITOFP %2",
              f"%5:_(<2 x f32>) = G_BUILD_VECTOR {lanes}", "$vgpr4_vgpr5 = COPY %5(<2 x f32>)"]
    cases[f"lanes_{label}"] = (), *float_cases.live(vector, scalar), verdict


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
        if name in ("trip_s16", "constant_half_s16", "history_s16", "type_s16", "unused_s16"):
            # An operation on s16 has the format IEEE half, because no register has the type bf16.
            want = "PROVED"
        if name == "remainder":
            # The same G_FREM of the same operand after two G_FNEG.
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
            # The function has no input, so there is only one witness.
            pairs = [[x, x | quiet if i == 14 else x] for i, x in enumerate(bits)]
            assert row["witness"] == [[], pairs], row
    assert rows["wrong_high_bits"]["exit"] == "VGPR4_VGPR5"
    for name in ("wrong_high_bits", "wrong_mask", "twice_bf16"):
        counterexample(rows[name], [32], 1)
    # Only the bit one gives a different result.
    assert counterexample(rows["wrong_bit_sign"], [32], 1) == [(0xBF800000, 0x3F800000)]
    assert rows["lanes_ordered"]["exit"] == "VGPR4_VGPR5[0:2xi32],VGPR4_VGPR5[1:2xi32]"
    first, second = counterexample(rows["lanes_swapped"], [32] * 2, 2)
    assert first == second[::-1]
    # The conversion without saturation can only add poison.
    (_, new), = counterexample(rows["s_from_sat_f32_i8"], [32], 1)
    assert new is None
    # The function has no input, so there is only one witness.
    assert [end[2] for end in rows["trip_at_2_24_1"]["witness"][1]] == [[1 << 24], [(1 << 24) + 1]]
    assert rows["site_and_masks"]["exit"] == "VGPR0,VGPR1"
    assert "unsupported G_UITOFP: instruction flags" in rows["ui_flag"]["reason"]
    assert "floating constant format" in rows["constant_bfloat_s16"]["reason"], rows["constant_bfloat_s16"]
    # The integer type i16 names no format.
    for name in ("trip_i16", "constant_half_i16"):
        assert rows[name]["status"] == "UNSUPPORTED", rows[name]
    for name in TARGET:
        assert "G_AMDGPU_" in cases[f"branch_{name}"][2]
        assert rows[f"branch_{name}"]["reason"] == "unsupported control or effect", rows[f"branch_{name}"]
    for name in ("trip_in_branch", "reverse_in_branch", "branch_bfloat", "branch_write"):
        assert rows[name]["profile"] == "amdgpu-fp-cfg/v1" and rows[name]["blocks"] == 3
        assert rows[name]["exit"] == "VGPR0,VGPR3"
    assert rows["branch_write"]["ends"] == {"old": "returns", "new": "returns"}
    assert rows["trip_to_empty_branch"]["exit"] == "VGPR0"
    # The other register has a constant on each side.
    (old, new), other = counterexample(rows["reverse_in_branch"], [32] * 2, 2)
    assert old != new and other == (7, 7)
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
