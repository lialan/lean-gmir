"""MIR pairs for 29A09 to 29A12. The expected results come from LangRef.md, before any run.

Each case is (attribute, old body, new body, expected, witness). `attribute` is the text of `denormal_fpenv`, or
None for the default. `expected` is True if the new side refines the old side in that environment. `witness` is an
input that separates a wrong pair, for a function that reads `$vgpr0`. tests/RegionFloatMode.lean has one theorem
with the name of each case, about the same two programs.

The rules of LangRef.md, "denormal_fpenv": the first entry is the output mode and the second one the input mode. A
flushed input "must" be zero. A flushed output "may" be zero. The entry `float:` is for f32 only.
"""
import re

import region_fixtures as fx
from float_site_cases import keep, narrow, trip

KEYWORD = {"f16": "half", "bf16": "bfloat", "f32": "float", "f64": "double"}
WIDTH = {"f16": 16, "bf16": 16, "f32": 32, "f64": 64}


def convert(source, target, patterns, via=None, op=None):
    """Convert each constant pattern. The bits of result `k` go to `$vgpr<k>`. `via` is a format between the two."""
    lines, ends, n = [], [], 0

    def add(ty, text):
        nonlocal n
        lines.append(f"%{n}:_({ty}) = {text}")
        n += 1
        return f"%{n - 1}({ty})"

    for k, x in enumerate(patterns):
        value, last = add(source, f"G_FCONSTANT {KEYWORD[source]} f0x{x:0{WIDTH[source] // 4}X}"), source
        for ty in [via, target] if via else [target]:
            value, last = add(ty, f"{op or ('G_FPEXT' if WIDTH[last] < WIDTH[ty] else 'G_FPTRUNC')} {value}"), ty
        word = add("i32", ("G_BITCAST " if WIDTH[target] == 32 else "G_ZEXT ") + value)
        ends.append(f"$vgpr{k} = COPY {word}")
    return lines + ends  # only the copies at the end of a function without a return are its results


def words(values):
    return [f"%{k}:_(i32) = G_CONSTANT i32 {x - (x >> 31 << 32)}" for k, x in enumerate(values)] + [
        f"$vgpr{k} = COPY %{k}(i32)" for k in range(len(values))]


# 29A09. The middle of 1 and the next value (even below), the middle after that (odd below), and the neighbors.
TO_HALF = [0x3F801000, 0xBF801000, 0x3F803000, 0xBF803000, 0x3F800FFF, 0x3F801001]
TO_BFLOAT = [0x3F808000, 0xBF808000, 0x3F818000, 0xBF818000, 0x3F807FFF, 0x3F808001]
TO_SINGLE = [0x3FF0000010000000, 0xBFF0000010000000, 0x3FF0000030000000, 0xBFF0000030000000, 0x3FF000000FFFFFFF,
             0x3FF0000010000001]
# 29A10. The least and the largest subnormal value and the least normal value of f16, with both signs, and in f32.
HALF_EDGE = [0x0001, 0x8001, 0x03FF, 0x83FF, 0x0400, 0x8400]
HALF_WIDE = [0x33800000, 0xB3800000, 0x387FC000, 0xB87FC000, 0x38800000, 0xB8800000]
HALF_ZERO = [0x0000, 0x8000, 0x0000, 0x8000, 0x0400, 0x8400]
HALF_PLUS = [0x0000, 0x0000, 0x0000, 0x0000, 0x0400, 0x8400]
WIDE_ZERO = [0, 1 << 31, 0, 1 << 31, 0x38800000, 0xB8800000]
WIDE_PLUS = [0, 0, 0, 0, 0x38800000, 0xB8800000]
BFLOAT_EDGE = [0x0001, 0x8001, 0x007F, 0x807F, 0x0080, 0x8080]
BFLOAT_ZERO = [0x0000, 0x8000, 0x0000, 0x8000, 0x0080, 0x8080]
BFLOAT_WIDE = [x << 16 for x in BFLOAT_EDGE]

IN, IN_PLUS = "ieee|preservesign, float: ieee", "ieee|positivezero, float: ieee"
OUT, OUT_PLUS = "preservesign|ieee, float: ieee", "positivezero|ieee, float: ieee"

MODE_CASES = {
    # 29A09: round to nearest, ties to even. Truncation is wrong.
    "round_half": (None, convert("f32", "f16", TO_HALF), words([0x3C00, 0xBC00, 0x3C02, 0xBC02, 0x3C00, 0x3C01]), True, None),
    "round_bfloat": (None, convert("f32", "bf16", TO_BFLOAT), words([0x3F80, 0xBF80, 0x3F82, 0xBF82, 0x3F80, 0x3F81]), True, None),
    "round_single": (None, convert("f64", "f32", TO_SINGLE),
                     words([0x3F800000, 0xBF800000, 0x3F800002, 0xBF800002, 0x3F800000, 0x3F800001]), True, None),
    "truncate_positive": (None, convert("f32", "f16", [0x3F803000]), words([0x3C01]), False, None),
    "truncate_negative": (None, convert("f32", "f16", [0xBF803000]), words([0xBC01]), False, None),
    "away_from_even": (None, convert("f32", "f16", [0x3F801000]), words([0x3C01]), False, None),
    # The number of roundings: f64 to f16 or bf16 is one rounding, and through f32 there are two.
    "one_rounding": (None, convert("f64", "bf16", [0x3FF0100000000001]), words([0x3F81]), True, None),
    "two_roundings": (None, convert("f64", "f16", [0x3FF0020000000001]),
                      convert("f64", "f16", [0x3FF0020000000001], via="f32"), False, None),
    # 29A10, input: the operand is zero, and the mode gives the sign.
    "input_default": (None, convert("f16", "f32", HALF_EDGE), words(HALF_WIDE), True, None),
    "input_preserve": (IN, convert("f16", "f32", HALF_EDGE), words(WIDE_ZERO), True, None),
    "input_positive": (IN_PLUS, convert("f16", "f32", HALF_EDGE), words(WIDE_PLUS), True, None),
    "input_kept": (IN, convert("f16", "f32", [0x0001]), words([0x33800000]), False, None),
    "input_sign": (IN, convert("f16", "f32", [0x8001]), words([0]), False, None),
    # The output mode of f16 does not change an f16 operand, and the input mode does not change an f16 result.
    "output_mode_reads": (OUT, convert("f16", "f32", HALF_EDGE), words(HALF_WIDE), True, None),
    "output_mode_no_read": (OUT, convert("f16", "f32", [0x0001]), words([0]), False, None),
    "input_mode_writes": (IN, convert("f32", "f16", HALF_WIDE), words(HALF_EDGE), True, None),
    "input_mode_no_write": (IN, convert("f32", "f16", [0x33800000]), words([0]), False, None),
    # 29A10, output: a flush is permitted and not mandated.
    "output_preserve": (OUT, convert("f32", "f16", HALF_WIDE), words(HALF_ZERO), True, None),
    "output_kept": (OUT, convert("f32", "f16", HALF_WIDE), words(HALF_EDGE), True, None),
    "output_positive": (OUT_PLUS, convert("f32", "f16", HALF_WIDE), words(HALF_PLUS), True, None),
    "output_sign": (OUT_PLUS, convert("f32", "f16", [0xB3800000]), words([0x8000]), False, None),
    "output_choice": (OUT, words([0x0001]), convert("f32", "f16", [0x33800000]), False, None),
    # The mode of f32 is separate. bf16 has the exponents of f32, so both formats have the same subnormal values.
    "single_input": ("float: ieee|preservesign", convert("f32", "bf16", BFLOAT_WIDE), words(BFLOAT_ZERO), True, None),
    "single_output": ("float: preservesign|ieee", convert("bf16", "f32", BFLOAT_EDGE),
                      words([x << 16 for x in BFLOAT_ZERO]), True, None),
    "single_output_kept": ("float: preservesign|ieee", convert("bf16", "f32", BFLOAT_EDGE), words(BFLOAT_WIDE), True, None),
    "double_input": (IN_PLUS, convert("f64", "f32", [0x8000000000000001, 0x800FFFFFFFFFFFFF]), words([0, 0]), True, None),
    "canonicalize_flush": ("preservesign", convert("f16", "f16", HALF_EDGE, op="G_FCANONICALIZE"), words(HALF_ZERO), True, None),
    "canonicalize_default": (None, convert("f16", "f16", HALF_EDGE, op="G_FCANONICALIZE"), words(HALF_EDGE), True, None),
    "canonicalize_kept": ("preservesign", convert("f16", "f16", [0x0001], op="G_FCANONICALIZE"), words([0x0001]), False, None),
    # 29A11: one pair of functions, and a different result in a different environment.
    "trip_f16_flush32": ("float: preservesign", trip("f16"), keep("f16"), True, None),
    "trip_f16_flush": ("preservesign", trip("f16"), keep("f16"), False, 0x0001),
    "trip_bf16_flush32": ("float: preservesign", trip("bf16"), keep("bf16"), False, 0x0001),
}

# 29A12. Each function has an instruction whose meaning is not only its result, and nothing uses that result. The
# second body of a pair does not have the instruction. No pair may get a verdict.
LIMITS = {
    "strict_add": ("fp-strict: G_STRICT_FADD", "%2:_(f32) = G_STRICT_FADD %1, %1"),
    "strict_add_quiet": ("fp-strict: G_STRICT_FADD", "%2:_(f32) = nofpexcept G_STRICT_FADD %1, %1"),
    "strict_sqrt": ("fp-strict: G_STRICT_FSQRT", "%2:_(f32) = G_STRICT_FSQRT %1"),
    "get_rounding": ("fp-environment-access: G_GET_ROUNDING", "%2:_(i32) = G_GET_ROUNDING"),
    "set_rounding": ("fp-environment-access: G_SET_ROUNDING", "G_SET_ROUNDING %0(i32)"),
    "get_mode": ("fp-environment-access: G_GET_FPMODE", "%2:_(i32) = G_GET_FPMODE"),
    "set_mode": ("fp-environment-access: G_SET_FPMODE", "G_SET_FPMODE %0(i32)"),
    "reset_mode": ("fp-environment-access: G_RESET_FPMODE", "G_RESET_FPMODE"),
    "set_environment": ("fp-environment-access: G_SET_FPENV", "G_SET_FPENV %0(i32)"),
    "reset_environment": ("fp-environment-access: G_RESET_FPENV", "G_RESET_FPENV"),
    "round_upward": ("fp-rounding-mode: G_INTRINSIC_FPTRUNC_ROUND", "%2:_(f16) = G_INTRINSIC_FPTRUNC_ROUND %1(f32), 2"),
}


def limited(line=None):
    """A function that negates the bits of `$vgpr0`, with one more instruction."""
    return ["%0:_(i32) = COPY $vgpr0", "%1:_(f32) = G_BITCAST %0(i32)", *([line] if line else []),
            "%3:_(f32) = G_FNEG %1", "$vgpr0 = COPY %3(f32)"]


def machine_mode(attribute):
    """`machineFunctionInfo` for `denormal_fpenv(attribute)`. SIMachineFunctionInfo.h, SIMode: a field is false for
    `preservesign` only, and LLVM does not print a true field."""
    base, single = "ieee|ieee", None
    for part in (attribute or base).split(", "):
        if part.startswith("float: "):
            single = part.removeprefix("float: ")
        else:
            base = part
    fields = []
    for key, pair in (("fp32", single or base), ("fp64-fp16", base)):
        output, _, given = pair.partition("|")
        fields += [f"    {key}-{side}-denormals: false\n" for side, kind in (("input", given or output), ("output", output))
                   if kind == "preservesign"]
    return "machineFunctionInfo:\n  mode:\n" + "".join(fields) if fields else ""


def moded(functions):
    """A snapshot as LLVM prints it. `functions` maps a name to (body, attribute), so each function has its own mode."""
    text = fx.module({name: body for name, (body, _) in functions.items()})
    head, *parts = text.split("---\nname:")
    group = re.search(r"  attributes #0 = \{ (.*) \}\n", head)
    groups = ""
    for k, (name, (_, attribute)) in enumerate(functions.items(), 1):
        head = head.replace(f"define void @{name}() #0 ", f"define void @{name}() #{k} ")
        extra = f"denormal_fpenv({attribute}) " if attribute else ""
        groups += f"  attributes #{k} = {{ {extra}{group[1]} }}\n"
        parts[k - 1] = parts[k - 1].replace("body:", machine_mode(attribute) + "body:", 1)
    return "---\nname:".join([head.replace(group[0], groups), *parts])


__all__ = ["LIMITS", "MODE_CASES", "convert", "limited", "machine_mode", "moded", "narrow", "words"]
