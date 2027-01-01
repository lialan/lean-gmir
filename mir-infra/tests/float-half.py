"""Check floating-point operations on the untyped s16 of AMDGPU, which has the format IEEE half."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gm = ".lake/build/bin/gmir"
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests"))
import float_cases

READ = ["%90:_(i32) = COPY $vgpr0", "%0:_(s16) = G_TRUNC %90(i32)", "%91:_(i32) = COPY $vgpr1", "%1:_(s16) = G_TRUNC %91(i32)"]
# 0x3C00 is 1.0 as half and 0.0078125 as bfloat. 0x3F80 is 1.875 as half and 1.0 as bfloat.
FORMAT = "requires typed floating-point operation"


def scalar(*lines, ty="s16"):
    return [*READ, *lines, f"%99:_(i32) = G_ZEXT %9({ty})", "$vgpr0 = COPY %99(i32)"]


def bits(value, name="%9"):
    return f"{name}:_(s16) = G_CONSTANT i16 {value}"


def vector(*lines):
    return ["%0:_(<2 x s16>) = COPY $vgpr0", "%1:_(<2 x s16>) = COPY $vgpr1", *lines, "$vgpr0 = COPY %9(<2 x s16>)"]


def moves(count, sites, first, second):
    """A function with `count` integer operations and `sites` floating-point operations on two lanes. The last one has the operands
    `first` and `second`, where None is the result before it."""
    lines = [f"%{k + 1}:_(<2 x s16>) = G_XOR %{k}, %{k - 1}" for k in range(1, count + 1)]
    lines += [f"%{k + 1}:_(<2 x s16>) = G_FADD %{k}, %0" for k in range(count + 1, count + sites)]
    first, second = (count + sites if k is None else k for k in (first, second))
    return ["%0:_(<2 x s16>) = COPY $vgpr0", "%1:_(<2 x s16>) = COPY $vgpr1", *lines, f"%300:_(<2 x s16>) = G_FADD %{first}, %{second}",
            "$vgpr0 = COPY %300(<2 x s16>)"]


SUM = bits(0x3F80, "%2"), "%9:_(s16) = G_FADD %2, %2"
ADD, SWAPPED = "%9:_(s16) = G_FADD %0, %1", "%9:_(s16) = G_FADD %1, %0"
# A register of the type bf16 that the result does not use.
OTHER = "%7:_(bf16) = G_BITCAST %0(s16)"
ONE = "%2:_(s16) = G_FCONSTANT half 1.000000e+00"
DIFFERENCE = "%9:_(s16) = G_FSUB %0, %1"

CASES = {
    "commute": (scalar(ADD), scalar(SWAPPED), "PROVED"),
    "subtract_exchanged": (scalar(DIFFERENCE), scalar("%9:_(s16) = G_FSUB %1, %0"), "REFUTED"),
    "minimum_same": (scalar("%9:_(s16) = G_FMINNUM %0, %0"), scalar("%9:_(s16) = COPY %0"), "PROVED"),
    "fused_same": (scalar("%9:_(s16) = G_FMA %0, %0, %0"), scalar("%9:_(s16) = COPY %0"), "REFUTED"),
    # Only the format half gives 3.75 for this sum. The format bfloat gives 0x4000.
    "half_sum": (scalar(*SUM), scalar(bits(0x4380)), "PROVED"),
    "bfloat_sum": (scalar(*SUM), scalar(bits(0x4000)), "REFUTED"),
    "constant": (scalar(ONE, "%9:_(s16) = G_FADD %2, %2"), scalar("%9:_(s16) = G_FCONSTANT half 2.000000e+00"), "PROVED"),
    "wrong_constant": (scalar(ONE, "%9:_(s16) = G_FADD %2, %2"), scalar("%9:_(s16) = G_FCONSTANT half 3.000000e+00"), "REFUTED"),
    "lanes": (vector("%9:_(<2 x s16>) = G_FADD %0, %1"), vector("%9:_(<2 x s16>) = G_FADD %1, %0"), "PROVED"),
    "lanes_exchanged": (vector("%9:_(<2 x s16>) = G_FSUB %0, %1"), vector("%9:_(<2 x s16>) = G_FSUB %1, %0"), "REFUTED"),
    # These functions have more than 128 instructions of the model. Few of them are floating-point operations.
    "moves": (moves(66, 1, None, 0), moves(66, 1, 0, None), "PROVED"),
    "moves_changed": (moves(66, 1, None, 0), moves(66, 1, 1, None), "REFUTED"),
    "many_sites": (moves(54, 13, None, 0), moves(54, 13, 0, None), "floating-point lane limit"),
    # Each lane is the low half of a register.
    "packed": (["%90:_(s32) = COPY $vgpr0", "%91:_(s32) = COPY $vgpr1", "%0:_(<2 x s16>) = G_BUILD_VECTOR_TRUNC %90(s32), %91(s32)",
                "%9:_(<2 x s16>) = G_FADD %0, %0", "$vgpr0 = COPY %9(<2 x s16>)"],
               ["%90:_(s32) = COPY $vgpr0", "%91:_(s32) = COPY $vgpr1", "%0:_(s16) = G_TRUNC %90(s32)", "%1:_(s16) = G_TRUNC %91(s32)",
                "%2:_(s16) = G_FADD %0, %0", "%3:_(s16) = G_FADD %1, %1", "%9:_(<2 x s16>) = G_BUILD_VECTOR %2(s16), %3(s16)",
                "$vgpr0 = COPY %9(<2 x s16>)"], "PROVED"),
    "packed_exchanged": (["%90:_(s32) = COPY $vgpr0", "%91:_(s32) = COPY $vgpr1", "%0:_(<2 x s16>) = G_BUILD_VECTOR_TRUNC %90(s32), %91(s32)",
                          "%9:_(<2 x s16>) = G_FADD %0, %0", "$vgpr0 = COPY %9(<2 x s16>)"],
                         ["%90:_(s32) = COPY $vgpr0", "%91:_(s32) = COPY $vgpr1", "%0:_(<2 x s16>) = G_BUILD_VECTOR_TRUNC %91(s32), %90(s32)",
                          "%9:_(<2 x s16>) = G_FADD %0, %0", "$vgpr0 = COPY %9(<2 x s16>)"], "REFUTED"),
    # The keyword of the constant is not the format of the type.
    "bfloat_constant": (scalar("%2:_(s16) = G_FCONSTANT bfloat 1.000000e+00", "%9:_(s16) = G_FADD %0, %2"),
                        scalar("%2:_(s16) = G_FCONSTANT bfloat 1.000000e+00", "%9:_(s16) = G_FADD %2, %0"),
                        "missing or mismatched floating constant format"),
    # With bf16 in one of the functions, s16 names no format.
    "bfloat_in_old": (scalar(OTHER, ADD), scalar(SWAPPED), FORMAT),
    "bfloat_in_new": (scalar(ADD), scalar(OTHER, SWAPPED), FORMAT),
    "bfloat_operation": (scalar("%2:_(bf16) = G_BITCAST %0(s16)", "%3:_(bf16) = G_BITCAST %1(s16)", "%4:_(bf16) = G_FADD %2, %3",
                                "%9:_(s16) = G_BITCAST %4(bf16)"), scalar(ADD), FORMAT),
}

# The type f16 names the format, so each of these pairs has the same verdict with it.
TWINS = "commute", "subtract_exchanged", "minimum_same", "fused_same", "constant", "wrong_constant", "lanes", "lanes_exchanged"
for name in TWINS:
    old, new, verdict = CASES[name]
    CASES[name + "_f16"] = *([line.replace("s16", "f16") for line in lines] for lines in (old, new)), verdict


def module(side):
    text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    for name in CASES:
        text += f'  define void @{name}() "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" {{ ret void }}\n'
    for name, case in CASES.items():
        lines = float_cases.live(*case[:2])[side]
        lines = lines if lines[0].startswith("bb.") else ["bb.0:", *lines]
        text += f"...\n---\nname: {name}\nbody: |\n" + "".join(
            ("  " if line.startswith("bb.") else "    ") + line + "\n" for line in [*lines, "S_ENDPGM 0, implicit $vgpr0"])
    path = Path(f"half-{side}.mir")
    path.write_text(float_cases.declared(text + "...\n"))
    return path


if sys.argv[1] == "prove":
    p = subprocess.run([gm, "diff", module(0), module(1), "--forward", "--strict-ci", "--output", "float-half"],
                       text=True, capture_output=True)
    assert p.returncode == 4, (p.stdout, p.stderr)
    rows = json.loads(p.stdout)["runs"][0]["functions"]
    assert rows.keys() == CASES.keys()
    for name, row in rows.items():
        want = CASES[name][-1]
        if want not in ("PROVED", "REFUTED"):
            assert row["status"] == "UNSUPPORTED" and want in row["reason"], (name, row)
            continue
        assert row["status"] == want and row["scope"] == "Function", (name, row)
    counterexample(rows["subtract_exchanged"], [32] * 2, 1)
    for name, pair in (("bfloat_sum", (0x4380, 0x4000)), ("wrong_constant", (0x4000, 0x4200))):
        # The result does not depend on an input, so each witness has these two values.
        assert counterexample(rows[name], [32] * 2, 1) == [pair], rows[name]
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "float-half"]))
    assert replay["status"] == "ACCEPTED"
