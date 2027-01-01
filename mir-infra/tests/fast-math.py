"""Check the rewrites that a fast-math flag permits, and the flags that the two sides keep, with fixed function pairs."""
import json
import os
import re
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
gm = ".lake/build/bin/gmir"
os.environ["GMIR_LLC"] = str(root / ".build/llvm/out/bin/llc")

HEAD = '''--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
  target triple = "amdgcn-amd-amdhsa"
'''
# The modes of the function attribute: the results, then the operands. The first part of the case name selects one.
MODES = {"": "", "flush": "preservesign|ieee", "zero": "preservesign|preservesign", "read": "ieee|preservesign"}
TAIL = "".join(f'  attributes #{at} = {{ {mode and f"denormal_fpenv({mode}) "}"target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }}\n'
               for at, mode in enumerate(MODES.values())) + "...\n"
P, L, R, N, U = "PROVED", "LICENSED", "REFUTED", "UNKNOWN", "UNSUPPORTED"
REWRITES = "contract", "reassoc", "arcp", "afn"


def op(name, *args, flags="", to="r"):
    return f"%{to}:_(f32) = {flags + ' ' if flags else ''}G_{name} " + ", ".join(f"%{a}" for a in args)


def number(name, text):
    return f"%{name}:_(f32) = G_FCONSTANT float {text}"


def fused(flags="", args="xyz"):
    return [op("FMA", *args, flags=flags)]


def separate(product, total=None, name="FADD", args="mz"):
    return [op("FMUL", "x", "y", flags=product, to="m"), op(name, *args, flags=product if total is None else total)]


def inverse(flags="", args="xy", divide=None):
    """x * (1 / y)"""
    return [number("o", "1.000000e+00"), op("FDIV", "o", args[1], flags=flags if divide is None else divide, to="i"),
            op("FMUL", args[0], "i", flags=flags)]


C, A = "contract", "arcp"
THREE, THIRD = number("c", "3.000000e+00"), number("i", "0x3FD5555560000000")
UNIT, TENTH = number("o", "1.000000e+00"), number("t", "0x3FB99999A0000000")
HUNDREDTH = number("h", "0x3F847AE160000000")
# The set of the forms of the old side is not known.
FORMS = "permits forms that have no model"
PLAIN_PRODUCT = op("FMUL", "x", "y", to="m")
QUOTIENT, WRONG = [op("FDIV", "x", "y", flags=A)], [op("FDIV", "y", "x", flags="afn")]
NEGATED = op("FNEG", "z", to="n")

# Name: old side, new side, status, and the flags of the licence or a part of the reason.
CASES = {
    # The proof uses the flag of the old side. The new side can have the flag or not.
    "fuse": (separate(C), fused(C), L, [C]),
    "fuse_drop": (separate(C), fused(), L, [C]),
    "fuse_commuted": (separate(C, args="zm"), fused(), L, [C]),
    "fuse_subtract": (separate(C, name="FSUB"), [NEGATED, *fused(args="xyn")], L, [C]),
    "fuse_more_flags": (separate("nnan nsz contract"), fused("nnan nsz contract"), L, [C]),
    "reciprocal": (QUOTIENT, inverse(A), L, [A]),
    "reciprocal_drop": (QUOTIENT, inverse(), L, [A]),
    "reciprocal_constant": ([THREE, op("FDIV", "x", "c", flags=A)], [THIRD, op("FMUL", "x", "i")], L, [A]),
    # LLVM permits this rewrite in the two directions.
    "quotient": (inverse(A), QUOTIENT, L, [A]),
    "fuse_double": (separate(C), fused(C), L, [C]),
    "fuse_vector": (separate(C), fused(C), L, [C]),
    # Two rewrites in one function.
    "fuse_chain": ([op("FMUL", "x", "y", flags=C, to="m"), op("FADD", "m", "z", flags=C, to="s"), op("FMUL", "s", "y", flags=C, to="t"),
                    op("FADD", "t", "x", flags=C)], [op("FMA", "x", "y", "z", flags=C, to="s"), op("FMA", "s", "y", "x", flags=C)], L, [C]),
    # The fused result can be infinite if the two separate results are finite. Then ninf gives poison.
    "fuse_ninf": (separate("ninf contract"), fused("ninf contract"), R, None),
    # Each instruction of the expression needs the flag.
    "fuse_plain": (separate(""), fused(), R, None),
    "fuse_product": (separate(C, ""), fused(), R, None),
    "fuse_total": (separate("", C), fused(), R, None),
    "reciprocal_plain": ([op("FDIV", "x", "y")], inverse(), R, None),
    # The reverse of a contraction is not a contraction.
    "split": (fused(), separate(""), R, None),
    "split_flag": (fused(C), separate(C), N, FORMS),
    # The flag does not permit these results.
    "fuse_wrong": (separate(C), fused(args="xzy"), R, None),
    "reciprocal_wrong": (QUOTIENT, inverse(args="yx"), N, FORMS),
    # Each use of a product has its own fusion.
    "second_use": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="s"), op("FSUB", "s", "m")],
                   [PLAIN_PRODUCT, op("FMA", "x", "y", "z", to="s"), op("FSUB", "s", "m")], L, [C]),
    "second_use_wrong": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="s"), op("FSUB", "s", "m")],
                         [PLAIN_PRODUCT, op("FMA", "x", "z", "y", to="s"), op("FSUB", "s", "m")], R, None),
    # The old side has a permitted fusion, but no result depends on it.
    "dead_rewrite": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="d"), *fused()], fused(), P, "programVerified"),
    # The new side permits a rewrite that the old side does not permit.
    "contract_added": (separate(""), separate(C), R, None),
    "arcp_added": ([op("FDIV", "x", "y")], QUOTIENT, R, None),
}
# No rewrite is necessary, so the proof has no licence. A side with fewer flags is also a permitted form.
for flag in REWRITES:
    CASES[f"{flag}_kept"] = ([op("FADD", "x", "y", flags=flag), NEGATED], [op("FADD", "x", "y", flags=flag)], P, None)
    CASES[f"{flag}_dropped"] = ([op("FADD", "x", "y", flags=flag)], [op("FADD", "x", "y")], P, None)
    CASES[f"{flag}_new"] = ([op("FADD", "x", "y")], [op("FADD", "x", "y", flags=flag)], N,
                            f"each rewrite flag of the new G_FADD: {flag}")
CASES |= {
    # The change has its own proof, which does not use the flag.
    "independent": ([op("FNEG", "x", to="n"), op("FNEG", "n", to="m"), op("FADD", "m", "y", flags=C)], [op("FADD", "x", "y")], P, None),
    "subset": ([op("FMUL", "x", "y", flags="contract reassoc arcp")], [op("FMUL", "x", "y", flags="contract arcp")], P, None),
    "not_subset": ([op("FMUL", "x", "y", flags="contract")], [op("FMUL", "x", "y", flags="contract afn")], N,
                   "each rewrite flag of the new G_FMUL: contract afn"),
    # An approximate value is not known. The same operation has the same value.
    "approximate": ([op("FDIV", "x", "y", flags="afn"), NEGATED], [op("FDIV", "x", "y", flags="afn")], P, "opaqueVerified"),
    "approximate_other": ([op("FDIV", "x", "y", flags="afn")], WRONG, N, "value of an operation is not known: G_FDIV with the flag afn"),
    # The model does not have each permitted form of these old sides, so a difference is no counterexample.
    "divide_to_multiply": ([op("FDIV", "y", "z", flags=A, to="p"), op("FDIV", "x", "p", flags=A)],
                           [op("FDIV", "z", "y", flags=A, to="q"), op("FMUL", "x", "q", flags=A)], N, FORMS),
    "multiply_to_divide": ([op("FDIV", "z", "y", flags=A, to="q"), op("FMUL", "x", "q", flags=A)],
                           [op("FDIV", "y", "z", flags=A, to="p"), op("FDIV", "x", "p", flags=A)], N, FORMS),
    "two_reciprocals": ([number("o", "1.000000e+00"), THREE, number("b", "7.000000e+00"), op("FDIV", "o", "c", flags=A, to="i"),
                         op("FMUL", "b", "i", flags=A, to="d"), op("FDIV", "x", "d", flags=A)],
                        [THREE, number("b", "7.000000e+00"), op("FDIV", "c", "b", flags=A, to="q"), op("FMUL", "x", "q", flags=A)], N,
                        FORMS),
    "through_integer": ([*separate(C)[:1], "%i:_(i32) = G_BITCAST %m(f32)", "%w:_(i64) = G_ZEXT %i(i32)", "%t:_(i32) = G_TRUNC %w(i64)",
                         "%n:_(f32) = G_BITCAST %t(i32)", op("FADD", "n", "z", flags=C)], fused(C), N, "the flag contract of G_FMUL and G_FADD"),
    "through_negation": ([*separate(C)[:1], op("FNEG", "m", to="n"), op("FSUB", "z", "n", flags=C)], fused(C), N,
                         "the flag contract of G_FMUL and G_FSUB"),
    "through_product": ([number("o", "1.000000e+00"), *separate(C)[:1], op("FMUL", "m", "o", to="n"), op("FADD", "n", "z", flags=C)], fused(C), N,
                        "the flag contract of G_FMUL and G_FADD"),
    "three_products": ([op("FMUL", "x", "y", flags=C, to="m"), op("FMUL", "m", "z", flags=C)],
                       [op("FMUL", "y", "z", flags=C, to="m"), op("FMUL", "x", "m", flags=C)], N, "the flag contract of G_FMUL and G_FMUL"),
    "nsz_of_sum": (separate(C, "nsz contract"), [op("FMA", "x", "y", "z", flags="nsz contract")], N, "a part of the nsz flags"),
    "wrong_constant": ([THREE, op("FDIV", "x", "c", flags=A)], [THREE, op("FMUL", "x", "c")], N, FORMS),
    "constant_factor": ([THIRD, op("FMUL", "x", "i", flags=A)], [THREE, op("FDIV", "x", "c")], N, FORMS),
    # A constant can be the value of a folded expression. The two steps of the first pair are the next two pairs.
    "constant_numerator": ([THIRD, op("FDIV", "i", "y", flags=A)], [UNIT, THREE, op("FDIV", "o", "y", to="p"), op("FDIV", "p", "c")], N,
                           FORMS),
    "constant_numerator_product": ([THIRD, op("FDIV", "i", "y", flags=A)],
                                   [UNIT, THIRD, op("FDIV", "o", "y", flags=A, to="p"), op("FMUL", "i", "p", flags=A)], L, [A]),
    "constant_numerator_quotient": ([UNIT, THIRD, op("FDIV", "o", "y", flags=A, to="p"), op("FMUL", "i", "p", flags=A)],
                                    [UNIT, THREE, op("FDIV", "o", "y", to="p"), op("FDIV", "p", "c")], N, FORMS),
    "reciprocal_of_input": ([UNIT, op("FDIV", "o", "y", flags=A)], [UNIT, op("FDIV", "y", "o")], N, FORMS),
    # The constant is the rounded product of 0.1 and 0.1.
    "constant_addend": ([HUNDREDTH, op("FADD", "h", "z", flags=C)], [TENTH, op("FMA", "t", "t", "z")], N, "a fusion with a constant product"),
    "constant_addend_fused": ([HUNDREDTH, *separate(C, args="mh")], [TENTH, PLAIN_PRODUCT, op("FMA", "t", "t", "m")], N,
                              "a fusion with a constant product"),
    # LLVM changes `fma x, 1, z` to `x + z`, and the constant is the rounded product of 0.1 and 0.1.
    "fma_by_one": ([HUNDREDTH, UNIT, op("FMA", "h", "o", "z", flags=C)], [TENTH, op("FMA", "t", "t", "z")], N, FORMS),
    "fma_by_one_swapped": ([HUNDREDTH, UNIT, op("FMA", "o", "h", "z", flags=C)], [TENTH, op("FMA", "t", "t", "z")], N, FORMS),
    "fma_plus_zero": ([THIRD, number("n", "-0.000000e+00"), op("FMA", "x", "i", "n", flags=A)], [THREE, op("FDIV", "x", "c")], N, FORMS),
    # An exact identity and one step: x / y is 1 * (x / y), and x * y is x * (y / 1).
    "identity_quotient": (QUOTIENT, [UNIT, op("FDIV", "y", "x", to="q"), op("FDIV", "o", "q")], N, FORMS),
    "identity_product": ([op("FMUL", "x", "y", flags=A)], [UNIT, op("FDIV", "o", "y", to="q"), op("FDIV", "x", "q")], N, FORMS),
    "approximate_root": ([op("FSQRT", "x", flags="afn")], [op("FSQRT", "x")], N, "G_FSQRT"),
}


def half(*lines, start=("x", "y", "z")):
    """The low halves of the inputs are 16-bit values: %ix is the integer, and %hx is the number. The lines give the number %s."""
    code = [line for name in start for line in (f"%j{name}:_(i32) = G_BITCAST %{name}(f32)", f"%i{name}:_(i16) = G_TRUNC %j{name}(i32)",
                                                f"%h{name}:_(f16) = G_BITCAST %i{name}(i16)")]
    return [*code, *lines, "%is:_(i16) = G_BITCAST %s(f16)", "%js:_(i32) = G_ZEXT %is(i16)", "%r:_(f32) = G_BITCAST %js(i32)"]


def short(name, *args, **more):
    return op(name, *args, **more).replace("f32", "f16")


def in_type(steps, inner, outer, prefix, to):
    """The product and the sum, or the G_FMA, in the wider type `outer`, and then the rounding to `inner`."""
    return [*(f"%w{name}:_({outer}) = G_FPEXT %{prefix}{name}({inner})" for name in "xyz"),
            *(step.replace("f32", outer) for step in steps), f"%{to}:_({inner}) = G_FPTRUNC %t({outer})"]


def at_point(ty, bits, prefix, values, special, other, to):
    """The value `special` for one triple of inputs, and `other` for each other triple."""
    code = [line for name, value in zip("xyz", values) for line in (f"%k{name}:_({bits}) = G_CONSTANT {bits} {value}",
                                                                     f"%c{name}:_(i1) = G_ICMP intpred(eq), %{prefix}{name}({bits}), %k{name}")]
    return [*code, "%cc:_(i1) = G_AND %cx, %cy", "%cd:_(i1) = G_AND %cc, %cz", f"%{to}:_({ty}) = G_SELECT %cd(i1), %{special}, %{other}"]


EACH = "nnan ninf contract"
TYPE = "permits forms that have no model for this type"
TWO_STEPS, ONE_STEP = [op("FMUL", "wx", "wy", to="p"), op("FADD", "p", "wz", to="t")], [op("FMA", "wx", "wy", "wz", to="t")]
# These bits give 0x681d with one rounding and with two roundings to f16. The calculation in f32 gives 0x681c.
POINT = 0x503F, 0x53BF, 0x93FF - 0x10000


def narrow(flags, name="FADD"):
    return [short("FMUL", "hx", "hy", flags=flags, to="m"), short(name, "m", "hz", flags=flags, to="s")]


# LLVM calculates an f16 sum in f32 if the target has no f16 instructions. With `nnan ninf contract` it can then remove a rounding between
# the steps. With less flags LLVM does not do this, but LangRef does not exclude it.
PLAIN = [short("FMUL", "hx", "hy", to="m"), short("FADD", "m", "hz", to="d")]
for case, steps, flags in (("promoted", TWO_STEPS, EACH), ("promoted_fused", ONE_STEP, EACH), ("promoted_contract", TWO_STEPS, C),
                           ("promoted_nnan", TWO_STEPS, "nnan contract"), ("promoted_ninf", TWO_STEPS, "ninf contract")):
    CASES[case] = half(*narrow(flags)), half(*in_type(steps, "f16", "f32", "h", "s")), N, TYPE
    CASES[case + "_point"] = (half(*narrow(flags)), half(*PLAIN, *in_type(steps, "f16", "f32", "h", "e"),
                                                         *at_point("f16", "i16", "i", POINT, "e", "d", "s")), N, TYPE)
CASES["promoted_difference"] = (half(*narrow(EACH, "FSUB")), half(*in_type([TWO_STEPS[0], op("FSUB", "p", "wz", to="t")], "f16", "f32", "h", "s")), N,
                                TYPE)


def lanes(*lines):
    """Each input is a vector of two 16-bit values."""
    code = [*(f"%h{name}:_(<2 x f16>) = G_BITCAST %{name}(f32)" for name in "xyz"),
            *(line.replace("(f32)", "(<2 x f32>)").replace("(f16)", "(<2 x f16>)") for line in lines)]
    return [*code, "%r:_(f32) = G_BITCAST %s(<2 x f16>)"]


CASES["promoted_lanes"] = lanes(*narrow(EACH)), lanes(*in_type(TWO_STEPS, "f16", "f32", "h", "s")), N, TYPE
for case, name in (("sum", "FADD"), ("difference", "FSUB"), ("product", "FMUL")):
    # One operation has the same rule. Without the flag, the wrong pair has a counterexample.
    old, new = [half(short(x, "hx", "hz", flags=C, to="s"), start="xz") for x in (name, "FDIV")]
    CASES[f"half_{case}"] = old, new, N, TYPE
    CASES[f"brain_{case}"] = *([line.replace("(f16)", "(bf16)") for line in side] for side in (old, new)), N, TYPE
    CASES[f"wrong_{case}_vector"] = [op(name, "x", "z", flags=C)], [op("FDIV", "x", "z")], N, TYPE
    CASES[f"wrong_{case}_double"] = [op(name, "x", "z", flags=C)], [op("FDIV", "x", "z")], R, None
CASES |= {
    "half_sum_plain": ([*half(short("FADD", "hx", "hz", to="s"), start="xz")], [*half(short("FDIV", "hx", "hz", to="s"), start="xz")], R, None),
    "wrong_vector": (separate(C), fused(C, args="xzy"), N, TYPE),
    "wrong_double": (separate(EACH), fused(EACH, args="xzy"), R, None),
    # No target calculates an f32 sum in f64. These bits give 0x3fc00003 with one rounding and with two, and 0x3fc00002 in f64.
    "wider_point": (separate(EACH), [*(f"%i{name}:_(i32) = G_BITCAST %{name}(f32)" for name in "xyz"), op("FMUL", "x", "y", to="m"),
                                     op("FADD", "m", "z", to="d"), *in_type(TWO_STEPS, "f32", "f64", "", "e"),
                                     *at_point("f32", "i32", "i", (0x3F800001, 0x3FC00001, 0xA87FFFF0 - (1 << 32)), "e", "d", "r")], R, None),
}


def chain(name, *steps, flags="reassoc"):
    """Each step is a result and two operands. An operation name in the step replaces the common one."""
    return [op(step[3] if len(step) > 3 else name, step[1], step[2], flags=flags, to=step[0]) for step in steps]


S = "reassoc"
LEFT, RIGHT = (("m", "x", "y"), ("r", "m", "z")), (("m", "y", "z"), ("r", "x", "m"))
LEFT4, PAIRS = (("m", "x", "y"), ("n", "m", "z"), ("r", "n", "v")), (("m", "x", "v"), ("n", "z", "y"), ("r", "m", "n"))
ONE, TWO, SUM = number("a", "1.000000e+00"), number("b", "2.000000e+00"), number("c", "3.000000e+00")
CASES |= {
    # Each grouping and each order of a chain of one operation is permitted.
    "reassociate": (chain("FADD", *LEFT), chain("FADD", *RIGHT), L, [S]),
    "reassociate_drop": (chain("FADD", *LEFT), chain("FADD", *RIGHT, flags=""), L, [S]),
    "reassociate_product": (chain("FMUL", *LEFT), chain("FMUL", *RIGHT), L, [S]),
    "reassociate_four": (chain("FADD", *LEFT4), chain("FADD", *PAIRS), L, [S]),
    "reassociate_four_back": (chain("FMUL", *PAIRS), chain("FMUL", *LEFT4), L, [S]),
    "reassociate_double": (chain("FADD", *LEFT), chain("FADD", *RIGHT), L, [S]),
    "reassociate_vector": (chain("FMUL", *LEFT), chain("FMUL", *RIGHT), L, [S]),
    # The example of the LLVM Language Reference.
    "reassociate_reference_double": ([op("FMUL", "x", "y", flags="contract reassoc", to="m"), op("FMUL", "m", "z", flags="contract reassoc arcp")],
                                     chain("FMUL", *RIGHT, flags="contract reassoc"), L, [S]),
    "reassociate_cancel": ([*chain("FADD", ("m", "x", "y"), ("n", "m", "y", "FSUB")), op("FNEG", "n")], [op("FNEG", "x")], N, "the flag reassoc of G_F"),
    "reassociate_twice": (chain("FADD", ("r", "x", "x")), [TWO, *chain("FMUL", ("r", "x", "b"))], N, "the flag reassoc of G_FADD"),
    "reassociate_repeated": (chain("FADD", ("m", "x", "y"), ("r", "m", "x")), chain("FADD", ("m", "x", "x"), ("r", "m", "y")), L, [S]),
    "reassociate_subtract": (chain("FADD", ("m", "x", "y", "FSUB"), ("r", "m", "z")), chain("FADD", ("m", "x", "z"), ("r", "m", "y", "FSUB")), L, [S]),
    # -(a + b) and -a - b have different signs for a zero. So a change that subtracts a sum needs nsz on each old
    # instruction, and the licence names it.
    "reassociate_minus_minus": (chain("FSUB", ("m", "y", "z"), ("r", "x", "m"), flags="nsz reassoc"),
                                chain("FSUB", ("m", "x", "z", "FADD"), ("r", "m", "y")), L, [S, "nsz"]),
    "reassociate_minus_sum": (chain("FSUB", ("m", "y", "z", "FADD"), ("r", "x", "m"), flags="nsz reassoc"),
                              chain("FSUB", ("m", "x", "y"), ("r", "m", "z"), flags="nsz reassoc"), L, [S, "nsz"]),
    "reassociate_minus_sum_back": (chain("FSUB", ("m", "x", "y"), ("r", "m", "z"), flags="nsz reassoc"),
                                   chain("FSUB", ("m", "y", "z", "FADD"), ("r", "x", "m")), L, [S, "nsz"]),
    # The negation does not move here, so the change of the inner sum does not need nsz.
    "reassociate_subtracted_part": (chain("FADD", ("m", "x", "y"), ("n", "m", "z"), ("r", "v", "n", "FSUB")),
                                    chain("FADD", ("m", "y", "z"), ("n", "x", "m"), ("r", "v", "n", "FSUB")), L, [S]),
    "reassociate_zero_sign": (chain("FSUB", ("m", "y", "z"), ("r", "x", "m")), chain("FSUB", ("m", "x", "z", "FADD"), ("r", "m", "y")), N,
                              "the flag reassoc of G_F"),
    "reassociate_zero_sign_back": (chain("FSUB", ("m", "x", "y"), ("r", "m", "z")), chain("FSUB", ("m", "y", "z", "FADD"), ("r", "x", "m")), N,
                                   "the flag reassoc of G_FSUB"),
    "reassociate_zero_sign_part": ([*chain("FADD", ("m", "y", "z"), flags="nsz reassoc"), *chain("FSUB", ("r", "x", "m"))],
                                   chain("FSUB", ("m", "x", "y"), ("r", "m", "z")), N, "the flag reassoc of G_F"),
    # The new side has the rounded sum of the two constants.
    "reassociate_constants_minus": ([ONE, TWO, *chain("FSUB", ("m", "x", "a"), ("r", "m", "b"), flags="nsz reassoc")],
                                    [SUM, *chain("FSUB", ("r", "x", "c"))], L, [S, "nsz"]),
    "reassociate_constants_nsz": ([ONE, TWO, *chain("FADD", ("m", "x", "a"), ("r", "m", "b"), flags="nsz reassoc")],
                                  [SUM, *chain("FADD", ("r", "x", "c"), flags="nsz reassoc")], L, [S]),
    "reassociate_constants_product": ([ONE, TWO, *chain("FMUL", ("m", "x", "b"), ("r", "m", "b"), flags="nsz reassoc")],
                                      [number("c", "4.000000e+00"), *chain("FMUL", ("r", "x", "c"))], L, [S]),
    "reassociate_constants_zero_sign": ([ONE, TWO, *chain("FSUB", ("m", "x", "a"), ("r", "m", "b"))], [SUM, *chain("FSUB", ("r", "x", "c"))], N,
                                        "the flag reassoc of G_FSUB"),
    "reassociate_constants": ([ONE, TWO, *chain("FADD", ("m", "x", "a"), ("r", "m", "b"))], [SUM, *chain("FADD", ("r", "x", "c"))], L, [S]),
    # The other flags: a new operation keeps a rewrite flag or nsz only if each old operation has it.
    "reassociate_flags": (chain("FADD", *LEFT, flags="nsz contract reassoc"), chain("FADD", *RIGHT, flags="nsz contract reassoc"), L, [S]),
    "reassociate_new_flag": (chain("FADD", *LEFT), chain("FADD", *RIGHT, flags="contract reassoc"), N, "contract reassoc"),
    "reassociate_new_nsz": ([*chain("FADD", LEFT[0]), *chain("FADD", LEFT[1], flags="nsz reassoc")], chain("FADD", *RIGHT, flags="nsz reassoc"), N,
                            "the flag reassoc of G_FADD"),
    "reassociate_drop_nnan": (chain("FADD", *LEFT, flags="nnan ninf reassoc"), chain("FADD", *RIGHT), L, [S]),
    # The sum of y and z can be infinite if the two old sums are finite.
    "reassociate_keep_ninf": (chain("FADD", *LEFT, flags="ninf reassoc"), chain("FADD", *RIGHT, flags="ninf reassoc"), N,
                              "the flag reassoc of G_FADD"),
    "reassociate_and_fuse": ([op("FMUL", "x", "y", flags="contract reassoc", to="m"), *chain("FADD", ("n", "m", "z"), ("r", "n", "v"), flags="contract reassoc")],
                             [*chain("FADD", ("s", "z", "v")), op("FMA", "x", "y", "s")], L, [C, S]),
    # Each instruction of the chain needs the flag, and the new side must have the same operands.
    "reassociate_part": ([op("FADD", "x", "y", to="m"), op("FADD", "m", "z", flags=S)], chain("FADD", *RIGHT, flags=""), N, "the flag reassoc of G_FADD"),
    "reassociate_top": ([op("FADD", "x", "y", flags=S, to="m"), op("FADD", "m", "z")], chain("FADD", *RIGHT, flags=""), N, "the flag reassoc of G_FADD"),
    "reassociate_operand": (chain("FADD", *LEFT), chain("FADD", ("m", "y", "z"), ("r", "y", "m")), N, "the flag reassoc of G_FADD"),
    "reassociate_sign": (chain("FADD", *LEFT), chain("FADD", ("m", "y", "z", "FSUB"), ("r", "x", "m")), N, "the flag reassoc of G_FADD"),
    "reassociate_mixed": (chain("FADD", ("m", "x", "y", "FMUL"), ("r", "m", "z")), chain("FADD", ("m", "y", "z"), ("r", "x", "m", "FMUL")), N, "the flag reassoc of G_F"),
    "reassociate_distribute": (chain("FADD", ("m", "x", "z", "FMUL"), ("n", "y", "z", "FMUL"), ("r", "m", "n")),
                               chain("FADD", ("m", "x", "y"), ("r", "m", "z", "FMUL")), N, "the flag reassoc of G_F"),
}
# The two orders of a commutative operation have the same results, so no flag is necessary.
ALL = "nnan ninf nsz arcp contract afn reassoc"
EXTREMES = [f"F{way}{kind}" for way in ("MIN", "MAX") for kind in ("NUM", "NUM_IEEE", "IMUM", "IMUMNUM")]
SWAPPED = {f"{name}_{flags.replace(' ', '_')}": (name, flags) for name in ("FADD", "FMUL") for flags in ("", "nnan", "ninf", "nsz", *REWRITES, ALL)}
SWAPPED |= {name: (name, flags) for name, flags in zip(EXTREMES, ("", "nnan", "", "contract", "nnan", "nnan reassoc", "reassoc", ""))}
SWAPPED |= {"FADD_double": ("FADD", C), "FMUL_vector": ("FMUL", "nnan reassoc"), "FMINIMUM_vector": ("FMINIMUM", "contract")}
CASES |= {f"swap_{case}": ([op(name, "x", "y", flags=flags)], [op(name, "y", "x", flags=flags)], P, None) for case, (name, flags) in SWAPPED.items()}
CASES |= {f"{mode}_{name}": ([op(name, "x", "y", flags=C)], [op(name, "y", "x", flags=C)], P, None)
          for mode in ("flush", "zero", "read") for name in ("FADD", "FMUL")}
CASES |= {f"{mode}_FMA": (fused(C), fused(C, args="yxz"), P, None) for mode in ("flush", "zero", "read")}
CASES |= {
    "swap_nested": (separate(ALL), [op("FMUL", "y", "x", flags=ALL, to="m"), op("FADD", "z", "m", flags=ALL)], P, None),
    "swap_dropped": ([op("FADD", "x", "y", flags="contract nsz")], [op("FADD", "y", "x")], P, None),
    "swap_added": ([op("FADD", "x", "y")], [op("FADD", "y", "x", flags=C)], N, "each rewrite flag of the new G_FADD: contract"),
    # The fusion needs its flag, and the exchange does not.
    "swap_and_fuse": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="s"), op("FMINNUM", "s", "x", flags=C)],
                      [op("FMA", "x", "y", "z", flags=C, to="s"), op("FMINNUM", "x", "s", flags=C)], L, [C]),
    "swap_subtract": ([op("FSUB", "x", "y", flags=C)], [op("FSUB", "y", "x", flags=C)], R, None),
    "swap_divide": ([op("FDIV", "x", "y", flags="nsz")], [op("FDIV", "y", "x", flags="nsz")], R, None),
    "swap_divide_open": ([op("FDIV", "x", "y", flags=C)], [op("FDIV", "y", "x", flags=C)], N, f"contract of G_FDIV {FORMS}"),
    "swap_other": ([op("FADD", "x", "y", flags=C)], [op("FADD", "y", "z", flags=C)], R, None),
    # The model also exchanges the two factors of a G_FMA, but not a factor and the addend.
    "swap_factors": (fused(C), fused(C, args="yxz"), P, None),
    "swap_factors_plain": (fused(), fused(args="yxz"), P, None),
    "swap_factors_flags": (fused(ALL), fused(ALL, args="yxz"), P, None),
    "swap_factors_vector": (fused("nnan"), fused("nnan", args="yxz"), P, None),
    "swap_factors_separate": ([op("FMAD", "x", "y", "z")], [op("FMAD", "y", "x", "z")], P, None),
    "swap_addend": (fused("nsz"), fused("nsz", args="xzy"), R, None),
    "swap_addend_open": (fused(C), fused(C, args="xzy"), N, f"contract of G_FMA {FORMS}"),
    # The payload of the target for x - y can be different from its payload for x + (-y).
    "swap_negation": ([op("FSUB", "x", "y")], [op("FNEG", "y", to="n"), op("FADD", "x", "n")], N, "kernel did not"),
    # The product with exchanged factors has the same fusions.
    "swap_fused_factors": (separate(C), fused(C, args="yxz"), L, [C]),
    "swap_negated_factors": ([op("FMUL", "x", "y", flags=C, to="m"), op("FSUB", "z", "m", flags=C)],
                             [op("FNEG", "y", to="n"), op("FMA", "n", "x", "z", flags=C)], L, [C]),
}
UNIT_OUT, OUT = number("w", "1.000000e+00"), "$vgpr0 = COPY %w(f32)"
CASES |= {
    # The input %x and an output have the same physical register. The value of the output is not the value of %x.
    "register_product": ([op("FMUL", "y", "z", flags=C, to="w"), op("FADD", "x", "v", flags=C), OUT],
                         [op("FMUL", "y", "z", to="w"), op("FMA", "y", "z", "v"), OUT], R, None),
    "register_one": ([UNIT_OUT, op("FDIV", "x", "z", flags=A, to="i"), op("FMUL", "y", "i", flags=A), OUT],
                     [UNIT_OUT, op("FDIV", "y", "z"), OUT], N, FORMS),
    "register_reciprocal": ([UNIT_OUT, op("FDIV", "x", "z", flags=A), OUT],
                            [UNIT_OUT, op("FDIV", "w", "z", to="i"), op("FMUL", "x", "i"), OUT], L, [A]),
    "register_reassociate": ([*chain("FADD", *LEFT), "$vgpr0 = COPY %r(f32)"], [*chain("FADD", *RIGHT, flags=""), "$vgpr0 = COPY %r(f32)"], L, [S]),
    "register_two_uses": ([*chain("FADD", ("w", "x", "y"), ("r", "w", "z")), OUT],
                          [*chain("FADD", ("w", "x", "y"), ("m", "y", "z"), ("r", "x", "m"), flags=""), OUT], L, [S]),
    "register_back": ([op("FADD", "x", "y", flags=C), "$vgpr0 = COPY %x(f32)"], [op("FADD", "x", "y"), "$vgpr0 = COPY %x(f32)"], P, None),
    "register_swap": ([op("FADD", "x", "y"), "$vgpr0 = COPY %r(f32)"], [op("FADD", "y", "x"), "$vgpr0 = COPY %r(f32)"], P, None),
    "register_swap_flags": ([op("FMUL", "x", "y", flags=ALL), "$vgpr0 = COPY %r(f32)"],
                            [op("FMUL", "y", "x", flags=ALL), "$vgpr0 = COPY %r(f32)"], P, None),
    "register_swap_wrong": ([op("FADD", "x", "y"), "$vgpr0 = COPY %x(f32)"], [op("FADD", "y", "x"), "$vgpr0 = COPY %r(f32)"], R, None),
}


def brain(instruction):
    """One operation on two bf16 operands."""
    entry = [line for r, value in zip("ab", "xy") for line in (f"%{r}0:_(i32) = G_BITCAST %{value}(f32)", f"%{r}1:_(i16) = G_TRUNC %{r}0(i32)",
                                                               f"%{r}:_(bf16) = G_BITCAST %{r}1(i16)")]
    return [*entry, "%s:_(bf16) = " + instruction, "%s0:_(i16) = G_BITCAST %s(bf16)", "%s1:_(i32) = G_ZEXT %s0(i16)", "%r:_(f32) = G_BITCAST %s1(i32)"]


CASES |= {
    "swap_bf16": (brain("G_FADD %a, %b"), brain("G_FADD %b, %a"), P, None),
    "swap_bf16_factors": (brain("G_FMA %a, %b, %a"), brain("G_FMA %b, %a, %a"), P, None),
    "swap_bf16_wrong": (brain("G_FADD %a, %b"), brain("G_FMUL %b, %a"), R, None),
}
BY_ONE = [UNIT, op("FDIV", "y", "o", to="p"), op("FDIV", "x", "p")]
TWO_FORMS = [UNIT, op("FDIV", "x", "y", to="p"), op("FDIV", "o", "y", to="i"), op("FMUL", "x", "i", to="q")]
CASES |= {
    # A division by 1 changes a subnormal value if the function flushes only results.
    "flush_by_one": (QUOTIENT, BY_ONE, N, FORMS),
    "flush_product_by_one": (inverse(A), BY_ONE, N, FORMS),
    "flush_reciprocal": (QUOTIENT, inverse(), L, [A]),
    "flush_fuse": (separate(C), fused(), L, [C]),
    "flush_fuse_wrong": (separate(C), fused(args="xzy"), R, None),
    "zero_reciprocal": (QUOTIENT, inverse(), L, [A]),
    # 1 * (1 / y) is a rewrite of 1 / y. A product reads a subnormal operand as zero.
    "read_by_one": ([UNIT, op("FDIV", "o", "y", flags=A)], [UNIT, op("FDIV", "o", "y", to="i"), op("FMUL", "o", "i")], N, FORMS),
    "reciprocal_zero_sign": ([UNIT, op("FDIV", "o", "y", flags="nsz arcp")], [UNIT, op("FDIV", "y", "o")], N, FORMS),
    # Two uses of one value can get two different rewrites.
    "two_uses": ([op("FDIV", "x", "y", flags=A, to="m"), op("FSUB", "m", "m")], [*TWO_FORMS, op("FSUB", "p", "q")], N,
                 FORMS),
    "two_uses_later": ([op("FDIV", "x", "y", flags=A, to="m"), op("FADD", "m", "z", to="n"), op("FSUB", "n", "n")],
                       [*TWO_FORMS, op("FADD", "p", "z", to="m"), op("FADD", "q", "z", to="n"), op("FSUB", "m", "n")], N,
                       FORMS),
    "two_uses_fused": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="s"), op("FSUB", "s", "s")],
                       [PLAIN_PRODUCT, op("FADD", "m", "z", to="s"), op("FMA", "x", "y", "z", to="t"), op("FSUB", "s", "t")], N,
                       "the flag contract of G_FADD permits a different rewrite for each use"),
}


def test(predicate="floatpred(oeq)", left="x", right="i", to="b"):
    return f"%{to}:_(i1) = G_{'ICMP' if 'int' in predicate else 'FCMP'} {predicate}, %{left}, %{right}"


def pick(value, other="y", condition="b", to="r"):
    return f"%{to}:_(f32) = G_SELECT %{condition}(i1), %{value}, %{other}"


# If %x can be the rounded product of 0.1 and 0.1, a compiler can change %x + %z to fma(0.1, 0.1, %z).
KNOWN = number("i", "0x3F847AE160000000")
TESTED, FOLDED = [op("FADD", "x", "z", flags=C, to="d")], [TENTH, op("FMA", "t", "t", "z", to="d")]
GIVES = "permits a rewrite with another form of an operand"


def tested(*tests, status=N, detail=GIVES, end=(pick("d"),)):
    return [*tests, *TESTED, *end], [*tests, *FOLDED, *end], status, detail


BITS = "%j:_(i32) = G_BITCAST %x(f32)", "%k:_(i32) = G_CONSTANT i32 1008981771"
CASES |= {
    "test_equal": tested(KNOWN, test()),
    "test_equal_unordered": tested(KNOWN, test("floatpred(une)")),
    "test_integer": tested(*BITS, test("intpred(eq)", "j", "k")),
    # The compiler can compute %x from the operand of the comparison.
    "test_offset": tested(*BITS, "%l:_(i32) = G_ADD %j, %k", test("intpred(eq)", "l", "k")),
    "test_two_ranges": tested(KNOWN, test("floatpred(oge)"), test("floatpred(ole)", to="g"), "%f:_(i1) = G_AND %b, %g", end=(pick("d", condition="f"),)),
    "test_third_value": tested(KNOWN, test(right="v"), test(left="v", to="g"), end=(pick("d", to="s"), pick("s", condition="g"))),
    # The constant is an operand of the sum on one path.
    "test_operand": ([KNOWN, test(), pick("x", to="s"), op("FADD", "s", "z", flags=C)],
                     [KNOWN, test(), *FOLDED, op("FADD", "y", "z", to="f"), pick("d", "f")], N, "the flag contract of G_FADD"),
    "test_constant": ([KNOWN, test(), pick("i", to="s"), op("FADD", "s", "z", flags=C)],
                      [KNOWN, test(), *FOLDED, op("FADD", "y", "z", to="f"), pick("d", "f")], N, "the flag contract of G_FADD"),
    # The other operand of the sum is equal to a product.
    "test_product": ([op("FMUL", "x", "y", flags=C, to="m"), test(left="z", right="m"), op("FADD", "z", "v", flags=C, to="d"), pick("d")],
                     [PLAIN_PRODUCT, test(left="z", right="m"), op("FMA", "x", "y", "v", to="d"), pick("d")], N, GIVES),
    "test_sum": ([HUNDREDTH, test(right="h"), op("FADD", "x", "z", flags=C, to="d"), pick("d")],
                 [HUNDREDTH, test(right="h"), TENTH, op("FMA", "t", "t", "z", to="d"), pick("d")], N, GIVES),
    # A product of two constants is a constant.
    "constant_product": ([TENTH, op("FMUL", "t", "t", flags=C, to="m"), op("FADD", "m", "z", flags=C)],
                         [TENTH, op("FMA", "t", "z", "t")], N, GIVES),
    # Each comparison of an operand opens the set.
    "test_range": tested(KNOWN, test("floatpred(olt)")),
    "test_equal_inputs": tested(test(right="y")),
    # Nothing compares %x or %z.
    "test_other_value": tested(KNOWN, test(left="y"), status=R, detail=None),
    # The only result of x / x that is not poison is 1, and a compiler can write 1 as a product.
    "value_nnan": ([op("FDIV", "x", "x", flags="nnan", to="h"), op("FADD", "h", "z", flags=C)],
                   [number("k", "0x3FF8000020000000"), number("l", "0x3FE5555540000000"), op("FMA", "k", "l", "z")], N, GIVES),
    "value_computed": ([op("FADD", "x", "x", to="h"), op("FADD", "h", "z", flags=C)], [TWO, op("FMA", "x", "b", "z")], N, GIVES),
}


def difference(flags="", first="x", second="z", to="m"):
    return op("FSUB", first, second, flags=flags, to=to)


def top(value, at=31):
    """The sign bit of the value, or the bits from `at`."""
    return [f"%i:_(i32) = G_BITCAST %{value}(f32)", f"%c:_(i32) = G_CONSTANT i32 {at}", "%j:_(i32) = G_LSHR %i, %c(i32)", "%r:_(f32) = G_BITCAST %j(i32)"]


# The sign of a zero result with nsz. LLVM changes -(x - z) to z - x if the difference has nsz, and for x = z the two forms are -0 and +0.
# No counterexample can depend on this sign. The other results of the old side are still a difference.
SIGN = "a zero result with nsz: "
MINUS, SWITCHED = op("FNEG", "m"), difference(first="z", second="x", to="r")
INVERTED = op("FNEG", "m", to="n")
KEPT, DOUBLED, SAME = "$vgpr0 = COPY %m(f32)", "$vgpr0 = COPY %d(f32)", "%r:_(f32) = COPY %x(f32)"
ZERO, PLUS = number("k", "0.000000e+00"), op("FADD", "m", "k")
READS = ZERO, difference("nsz", "k", "x"), op("FDIV", "y", "m", to="d"), INVERTED, KEPT, "$vgpr1 = COPY %d(f32)", "$vgpr2 = COPY %n(f32)"
LANES = [ZERO, "%o:_(<2 x f32>) = G_BUILD_VECTOR %k(f32), %k(f32)", "%w:_(<2 x f32>) = G_BUILD_VECTOR %x(f32), %y(f32)",
         "%u:_(<2 x f32>) = G_BUILD_VECTOR %z(f32), %z(f32)", "%m:_(<2 x f32>) = nsz G_FSUB %o, %w", "%d:_(<2 x f32>) = G_FDIV %u, %m",
         "$vgpr0_vgpr1 = COPY %m(<2 x f32>)", "$vgpr2_vgpr3 = COPY %d(<2 x f32>)"]
LESS, ARM, NEGATED_Y = test("floatpred(olt)", right="y"), "%m:_(f32) = nsz G_SELECT %b(i1), %x, %y", op("FNEG", "y", to="o")
FLAGGED = {"product": ("FMUL", "xy"), "quotient": ("FDIV", "xy"), "fused": ("FMA", "xyz")}
CASES |= {
    "sign_negated": ([difference("nsz"), MINUS], [SWITCHED], N, SIGN + "G_FSUB"),
    "sign_negated_kept": ([difference("nsz"), MINUS], [difference("nsz", "z", "x", "r")], N, SIGN + "G_FSUB"),
    "sign_negated_vector": ([difference("nsz"), MINUS], [SWITCHED], N, SIGN + "G_FSUB"),
    "sign_negated_double": ([difference("nsz"), MINUS], [SWITCHED], N, SIGN + "G_FSUB"),
    "sign_negated_nnan": ([difference("nnan nsz"), MINUS], [SWITCHED], N, SIGN + "G_FSUB"),
    "sign_negated_contract": ([difference("nsz contract"), MINUS], [SWITCHED], N, SIGN + "G_FSUB"),
    "sign_negated_sum": ([op("FADD", "x", "z", flags="nsz", to="m"), MINUS], [NEGATED, difference(first="n", second="x", to="r")], N, SIGN + "G_FADD"),
    "sign_negated_fused": ([op("FMA", "x", "y", "z", flags="nsz", to="m"), MINUS],
                           [op("FNEG", "x", to="a"), NEGATED, op("FMA", "a", "y", "n")], N, SIGN + "G_FMA"),
    "sign_select": ([test("floatpred(olt)", right="y"), difference("nsz"), pick("m", to="s"), op("FNEG", "s")],
                    [test("floatpred(olt)", right="y"), difference(first="z", second="x"), op("FNEG", "y", to="n"), pick("m", "n")], N, SIGN + "G_FSUB"),
    # A small product is a zero with the sign of the exact value. The new side makes it +0.
    **{f"sign_{case}": ([op(name, *args, flags="nsz")], [op(name, *args, to="m"), ZERO, PLUS], N, SIGN + "G_" + name)
       for case, (name, args) in FLAGGED.items()},
    # A later instruction reads the sign that the flag permits.
    "sign_bits": ([difference("nsz"), INVERTED, *top("n")], [difference(first="z", second="x"), *top("m")], N, SIGN + "G_FSUB"),
    # These differences do not need the sign of a zero result with nsz.
    "sign_no_flag": ([difference(), MINUS], [SWITCHED], R, None),
    "sign_new_flag": ([difference(), MINUS], [difference("nsz", "z", "x", "r")], R, None),
    "sign_unread_flag": ([op("FMUL", "x", "y", flags="nsz", to="m"), KEPT, difference(to="d"), op("FNEG", "d")],
                        [op("FMUL", "x", "y", to="m"), KEPT, SWITCHED], R, None),
    "sign_not_negated": ([difference("nsz", to="r")], [SWITCHED], R, None),
    "sign_other_operand": ([difference("nsz"), MINUS], [difference(first="z", second="y", to="r")], R, None),
    "sign_bits_no_flag": ([difference(), INVERTED, *top("n")], [difference(first="z", second="x"), *top("m")], R, None),
    "sign_other_result": ([difference("nsz"), MINUS], [op("FADD", "z", "x")], R, None),
    # LLVM can change the sign in one use and keep the other uses. The two new differences are +0, and the old results have two signs.
    "sign_two_uses": ([difference("nsz"), MINUS, KEPT], [difference(), SWITCHED, KEPT], N, SIGN + "G_FSUB"),
    "sign_use_changed": ([number("k", "0.000000e+00"), difference("nsz", "k", "x"), MINUS, KEPT],
                         [number("k", "0.000000e+00"), difference("nsz", "k", "x"), KEPT, SAME], N, SIGN + "G_FSUB"),
    "sign_two_uses_no_flag": ([difference(), MINUS, KEPT], [difference(), SWITCHED, KEPT], R, None),
    "sign_two_uses_wrong": ([difference("nsz"), MINUS, KEPT], [difference(), op("FADD", "x", "z"), KEPT], R, None),
    # The free sign stays in each value that is computed from the zero. No opcode with the flag is an exception.
    "sign_negation_kept": ([op("FNEG", "x", flags="nsz", to="m"), MINUS, KEPT], [op("FNEG", "x", flags="nsz", to="m"), KEPT, SAME], N, SIGN + "G_FNEG"),
    "sign_select_kept": ([LESS, ARM, MINUS, KEPT], [LESS, ARM, op("FNEG", "x", to="n"), NEGATED_Y, pick("n", "o"), KEPT], N, SIGN + "G_SELECT"),
    "sign_sum_kept": ([ZERO, difference("nsz", "k", "x"), op("FADD", "m", "m", to="d"), op("FNEG", "d"), DOUBLED],
                      [ZERO, difference("nsz", "k", "x"), op("FADD", "m", "m", to="d"), op("FADD", "x", "x"), DOUBLED], N, SIGN + "G_FSUB"),
    # The flag is on the product, and the zero comes from the difference without the flag. The pair is wrong. But each value that is computed
    # from a result with nsz has a free sign, which is more than the flag permits. So the tool gives no counterexample.
    "sign_other_flag": ([op("FMUL", "x", "y", flags="nsz", to="p"), difference(first="p"), MINUS],
                          [op("FMUL", "x", "y", to="p"), difference(first="z", second="p", to="r")], N, SIGN + "G_FMUL"),
    "sign_negation_wrong": ([op("FNEG", "x", flags="nsz", to="m"), MINUS, KEPT], [op("FNEG", "x", flags="nsz", to="m"), KEPT, op("FABS", "x")], R, None),
    "sign_sum_wrong": ([difference("nsz"), op("FADD", "m", "y", to="d"), op("FNEG", "d"), DOUBLED],
                       [difference("nsz"), op("FADD", "m", "y", to="d"), op("FSUB", "y", "m"), DOUBLED], R, None),
    # These wrong pairs have many reads with a free sign. The search has one path for all signs.
    "sign_many": ([op("FMUL", "x", "y", flags="nsz", to="m"), op("FADD", "m", "z", flags="nsz")],
                  [op("FMUL", "x", "y", flags="nsz", to="m"), op("FSUB", "m", "z", flags="nsz")], R, None),
    "sign_many_kept": ([difference("nsz"), op("FSUB", "m", "y", flags="nsz")], [difference(first="z", second="x"), op("FSUB", "m", "y")], R, None),
    # Here the search stops at a limit in each form that has the free signs. Then it finds an entry where no free sign reads a zero.
    "sign_many_reads": ([*READS, *top("m")], [*READS, *top("m", 30)], R, None),
    # With two lanes, the signs of the operands make too many paths too. The constant is the only zero operand of the entry.
    "sign_many_lanes": (*([*LANES, f"%t:_(<2 x f32>) = {last}", "$vgpr4_vgpr5 = COPY %t(<2 x f32>)", SAME] for last in ("G_FNEG %m", "G_FABS %w")), R, None),
    "sign_bf16": (brain("nsz G_FADD %a, %b"), brain("G_FADD %a, %b"), U, "requires IEEE floating LLT"),
}


def load(to, address="p", kind="load (f32), addrspace 1"):
    return f"%{to}:_(f32) = G_LOAD %{address}(p1) :: ({kind})"


def store(value, address="q", kind="store (f32), addrspace 1"):
    return f"G_STORE %{value}(f32), %{address}(p1) :: ({kind})"


def branch(first, second, third, literals=()):
    """bb.0 goes to bb.1 or to bb.2, and bb.1 goes to bb.2."""
    return [*first, *literals, "%t:_(i32) = G_CONSTANT i32 0", "%b:_(i1) = G_ICMP intpred(eq), %n(i32), %t", "G_BRCOND %b(i1), %bb.2", "G_BR %bb.1",
            "bb.1:", *second, "bb.2:", *third]


def choose(value, other="z"):
    return [f"%r:_(f32) = G_PHI %{other}(f32), %bb.0, %{value}(f32), %bb.1"]


def loop(body, count="n", first=()):
    """The value %a is the sum of the last iteration."""
    return [*first, "%o:_(i32) = G_CONSTANT i32 1", "%t:_(i32) = G_CONSTANT i32 0", "G_BR %bb.1", "bb.1:",
            "%a:_(f32) = G_PHI %z(f32), %bb.0, %r(f32), %bb.1", f"%i:_(i32) = G_PHI %{count}(i32), %bb.0, %j(i32), %bb.1", *body,
            "%j:_(i32) = G_SUB %i, %o", "%b:_(i1) = G_ICMP intpred(ne), %j(i32), %t", "G_BRCOND %b(i1), %bb.1", "G_BR %bb.2", "bb.2:"]


def fused_to(name):
    return [op("FMA", "x", "y", "z", to=name)]


def times(number):
    return f"%c:_(i32) = G_CONSTANT i32 {number}"


def nested(first, body):
    """The inner loop bb.2 runs two times. The outer loop has one iteration."""
    return [times(2), "%o:_(i32) = G_CONSTANT i32 1", "%t:_(i32) = G_CONSTANT i32 0", "G_BR %bb.1",
            "bb.1:", "%k:_(i32) = G_PHI %o(i32), %bb.0, %l(i32), %bb.3", *first, "G_BR %bb.2",
            "bb.2:", "%a:_(f32) = G_PHI %z(f32), %bb.1, %r(f32), %bb.2", "%i:_(i32) = G_PHI %c(i32), %bb.1, %j(i32), %bb.2", *body,
            "%j:_(i32) = G_SUB %i, %o", "%b:_(i1) = G_ICMP intpred(ne), %j(i32), %t", "G_BRCOND %b(i1), %bb.2", "G_BR %bb.3",
            "bb.3:", "%l:_(i32) = G_SUB %k, %o", "%g:_(i1) = G_ICMP intpred(ne), %l(i32), %t", "G_BRCOND %g(i1), %bb.1", "G_BR %bb.4", "bb.4:"]


def flagged(start):
    """The flag nnan on the instruction that has this start."""
    lines = [line.replace(start, start.replace("G_", "nnan G_") if "G_" in start else start.replace("COPY", "nnan COPY")) for line in EVERY]
    assert lines != EVERY, start
    return lines


FUSED_SUM = fused_to("s")
# The two forms of SPLIT_SUM.
LOOP_FORMS = [PLAIN_PRODUCT, op("FADD", "m", "z", to="d"), op("FMA", "x", "y", "z", to="e")]
SPLIT_SUM = [op("FMUL", "x", "y", flags=C, to="m"), op("FADD", "m", "z", flags=C, to="s")]
LOADED = [load("u"), op("FMUL", "u", "y", flags=C, to="m"), op("FADD", "m", "z", flags=C, to="s"), store("s")]
# A function with each kind of instruction that the model reads without its flags.
EVERY = [line.replace("contract ", "") for line in branch([load("u"), store("u")], SPLIT_SUM, choose("s"))]
VOLATILE = load("w", "q", "volatile load (f32), addrspace 1")
# Functions with more than one block, a load or a store. Each row has the form of CASES.
FLOW = {
    # A rewrite in one block of a branch.
    "branch": (branch([], SPLIT_SUM, choose("s")), branch([], FUSED_SUM, choose("s")), L, [C]),
    "branch_kept": (branch([], SPLIT_SUM, choose("s")), branch([op("FNEG", "x", to="d")], SPLIT_SUM, choose("s")), P, None),
    "branch_wrong": (branch([], SPLIT_SUM, choose("s")), branch([], [op("FMA", "x", "z", "y", to="s")], choose("s")), R, None),
    "branch_reassociate": (branch([], chain("FADD", ("m", "x", "y"), ("s", "m", "z")), choose("s")),
                           branch([], chain("FADD", ("m", "y", "z"), ("s", "x", "m")), choose("s")), L, ["reassoc"]),
    # The flag of one block permits nothing in another block.
    "leak": (branch([op("FMUL", "x", "y", flags=C, to="k")], [PLAIN_PRODUCT, op("FADD", "m", "z", flags=C, to="s")], choose("s", "k")),
             branch([op("FMUL", "x", "y", flags=C, to="k")], FUSED_SUM, choose("s", "k")), R, None),
    # LangRef permits a rewrite of two instructions in different blocks. The model does not have it.
    "across": (branch([op("FMUL", "x", "y", flags=C, to="m")], [op("FADD", "m", "z", flags=C, to="s")], choose("s")),
               branch([], FUSED_SUM, choose("s")), N, "permits a rewrite across blocks, iterations or accesses"),
    "loop": (loop([op("FMUL", "a", "y", flags=C, to="m"), op("FADD", "m", "z", flags=C)]), loop([op("FMA", "a", "y", "z")]), L, [C]),
    "loop_wrong": (loop([op("FMUL", "a", "y", to="m"), op("FADD", "m", "z")]), loop([op("FMA", "a", "y", "z")]), R, None),
    # The operand of the rewrite is loaded, and its result is stored.
    "memory": (LOADED, [load("u"), op("FMA", "u", "y", "z", to="s"), store("s")], L, [C]),
    "memory_kept": ([*LOADED, op("FNEG", "z", to="d")], LOADED, P, None),
    "memory_wrong": (LOADED, [load("u"), op("FMA", "u", "z", "y", to="s"), store("s")], R, None),
    # The two orders of a commutative operation have the same results.
    "branch_swap": (branch([], SPLIT_SUM, choose("s")),
                    branch([], [op("FMUL", "y", "x", flags=C, to="m"), op("FADD", "z", "m", flags=C, to="s")], choose("s")), P, None),
    "branch_swap_factors": (branch([], SPLIT_SUM, choose("s")), branch([], [op("FMA", "y", "x", "z", to="s")], choose("s")), L, [C]),
    "branch_swap_subtract": (branch([], [op("FSUB", "x", "y", flags=C, to="s")], choose("s")),
                             branch([], [op("FSUB", "y", "x", flags=C, to="s")], choose("s")), R, None),
    "loop_swap": (loop([op("FMUL", "a", "y", to="m"), op("FADD", "m", "z")]), loop([op("FMUL", "y", "a", to="m"), op("FADD", "z", "m")]), P, None),
    "memory_swap": (LOADED, [load("u"), op("FMUL", "y", "u", to="m"), op("FADD", "z", "m", to="s"), store("s")], P, None),
    "memory_plain": ([line.replace("contract ", "") for line in LOADED], [load("u"), op("FMA", "u", "y", "z", to="s"), store("s")], R, None),
    "memory_new_flag": ([line.replace("contract ", "") for line in LOADED], LOADED, R, None),
    "memory_afn": ([load("u"), op("FSQRT", "u", flags="afn", to="s"), store("s")], [load("u"), op("FSQRT", "u", to="s"), store("s")], U, "G_FSQRT with the flag afn"),
    # Each part has its own rewrite. The address is an expression.
    "two_parts": (branch([load("u"), op("FMUL", "u", "y", flags=C, to="m"), op("FADD", "m", "z", flags=C, to="s"), store("s")],
                         [op("FDIV", "x", "y", flags=A, to="v")], choose("v")),
                  branch([load("u"), op("FMA", "u", "y", "z", to="s"), store("s")], inverse(A)[:2] + [op("FMUL", "x", "i", to="v")], choose("v")), L, [C, A]),
    "offset": (["%c:_(i64) = G_CONSTANT i64 4", "%k:_(p1) = G_PTR_ADD %p, %c(i64)", load("u", "k"), *LOADED[1:3], store("s", "k")],
               ["%c:_(i64) = G_CONSTANT i64 4", "%k:_(p1) = G_PTR_ADD %p, %c(i64)", load("u", "k"), op("FMA", "u", "y", "z", to="s"), store("s", "k")], L, [C]),
    # The loaded value can be the product, and a constant can be the value of an expression of another block.
    "reload": ([op("FMUL", "x", "y", flags=C, to="m"), store("m", "p"), load("u"), op("FADD", "u", "z", flags=C, to="s"), store("s")],
               [op("FMUL", "x", "y", flags=C, to="m"), store("m", "p"), load("u"), op("FADD", "u", "x", to="s"), store("s")], N,
               "a common flag of G_FMUL and G_FADD"),
    "constant_across": (branch([THIRD, op("FNEG", "i", to="k")], [op("FADD", "k", "y", flags=C, to="s")], choose("s")),
                        branch([THIRD, op("FNEG", "i", to="k")], [op("FADD", "z", "y", to="s")], choose("s")), N, "a rewrite with a constant"),
    # Two uses of one value: in two blocks, and by a load after a store.
    "two_uses_blocks": (branch(SPLIT_SUM, [op("FNEG", "s", to="e")], ["%k:_(f32) = G_PHI %z(f32), %bb.0, %e(f32), %bb.1", op("FSUB", "k", "s")]),
                        branch([PLAIN_PRODUCT, op("FADD", "m", "z", to="s"), *fused_to("h")], [op("FNEG", "s", to="e")],
                               ["%k:_(f32) = G_PHI %z(f32), %bb.0, %e(f32), %bb.1", op("FSUB", "k", "h")]), N, "a different rewrite for each use"),
    "two_uses_memory": ([*SPLIT_SUM, store("s", "p"), load("u"), op("FSUB", "s", "u")],
                        [PLAIN_PRODUCT, op("FADD", "m", "z", to="s"), *fused_to("h"), store("h", "p"), load("u"), op("FSUB", "s", "u")], N,
                        "a different rewrite for each use"),
    "minimum_ieee": ([*SPLIT_SUM, op("FMINNUM_IEEE", "s", "y"), store("r")], [*FUSED_SUM, op("FMINNUM_IEEE", "s", "y"), store("r")], L, [C]),
    "minimum_ieee_wrong": ([op("FMINNUM_IEEE", "x", "y"), store("r")], [op("FMAXNUM_IEEE", "x", "y"), store("r")], R, None),
    "stores_exchanged": ([store("x", "p"), store("y"), op("FADD", "x", "y")], [store("y"), store("x", "p"), op("FADD", "x", "y")], R, None),
    # The product of one iteration is an operand of the sum in the next one.
    "loop_next": (loop([op("FADD", "a", "z", flags=C, to="e"), op("FMUL", "x", "y", flags=C)], "c", [times(2)]) + [store("e")],
                  loop([op("FMA", "x", "y", "z", to="e"), op("FMUL", "x", "y", flags=C)], "c", [times(2)]) + [store("e")], N,
                  "permits a rewrite across blocks, iterations or accesses"),
    # The same, but the product goes through a store and a load.
    "loop_memory": (loop([load("u"), op("FADD", "u", "z", flags=C), op("FMUL", "x", "y", flags=C, to="m"), store("m", "p")], "c", [times(2), store("x", "p")]),
                    loop(["%r:_(f32) = G_PHI %d(f32), %bb.0, %e(f32), %bb.1", *fused_to("e"), PLAIN_PRODUCT, store("m", "p")], "c",
                         [times(2), store("x", "p"), op("FADD", "x", "z", to="d")]), N, "permits a rewrite across blocks, iterations or accesses"),
    # Each iteration can use another form of one sum. The first use is through the back edge.
    "loop_uses": (loop(["%g:_(f32) = G_PHI %z(f32), %bb.0, %v(f32), %bb.1", op("FSUB", "a", "g")], "c",
                       [times(3), *SPLIT_SUM[:1], op("FADD", "m", "z", flags=C, to="v")]),
                  loop(["%g:_(f32) = G_PHI %z(f32), %bb.0, %h(f32), %bb.1", "%h:_(f32) = G_PHI %d(f32), %bb.0, %e(f32), %bb.1",
                        op("FSUB", "a", "g")], "c", [times(3), *LOOP_FORMS]), N, "the flag contract of G_FADD permits a different rewrite for each use"),
    "loop_nested": (nested([*SPLIT_SUM[:1], op("FADD", "m", "z", flags=C, to="v")], [op("FSUB", "a", "v")]),
                    nested(LOOP_FORMS, ["%h:_(f32) = G_PHI %d(f32), %bb.1, %e(f32), %bb.2", op("FSUB", "a", "h")]), N,
                    "the flag contract of G_FADD permits a different rewrite for each use"),
    # The flag of an instruction before the loop has no path to the sum.
    "loop_other_flag": (loop([op("FMUL", "a", "y", to="m"), op("FADD", "m", "z")], "c", [times(1), op("FMUL", "x", "y", flags=C, to="e")]) + [store("e")],
                        loop([op("FMA", "a", "y", "z")], "c", [times(1), op("FMUL", "x", "y", flags=C, to="e")]) + [store("e")], R, None),
    "volatile": ([VOLATILE, *LOADED], [VOLATILE, load("u"), op("FMA", "u", "y", "z", to="s"), store("s")], U, "a volatile access"),
}


def decide(tests, first):
    """bb.1 has the division, and bb.2 has another value."""
    return [*tests, "G_BRCOND %b(i1), %bb.1", "G_BR %bb.2", "bb.1:", *first, "G_BR %bb.3", "bb.2:", op("FNEG", "y", to="f"), "bb.3:",
            "%r:_(f32) = G_PHI %d(f32), %bb.1, %f(f32), %bb.2"]


FLOW |= {
    "test_branch": (decide([KNOWN, test()], TESTED), decide([KNOWN, test()], FOLDED), N, GIVES),
    "test_branch_range": (decide([KNOWN, test("floatpred(olt)")], TESTED), decide([KNOWN, test("floatpred(olt)")], FOLDED), N, GIVES),
    "test_branch_other": (decide([KNOWN, test(left="y")], TESTED), decide([KNOWN, test(left="y")], FOLDED), R, None),
    "test_store": tested(KNOWN, test(), end=(pick("d", to="s"), store("s"))),
    # The constant is an operand on one path. The condition of a G_SELECT can also come from a register.
    "test_operand_store": ([KNOWN, test(), pick("x", to="s"), op("FADD", "s", "z", flags=C, to="d"), store("d")],
                           [KNOWN, test(), *FOLDED, op("FADD", "y", "z", to="f"), pick("d", "f", to="s"), store("s")], N, "permits a rewrite with a constant"),
    "test_store_range": tested(KNOWN, test("floatpred(ogt)"), end=(pick("d", to="s"), store("s"))),
    # The value that the store gives is the only value of %u.
    "value_loaded": ([store("y", "p"), load("u"), op("FADD", "u", "z", flags=C, to="s"), store("s")],
                     [store("y", "p"), load("u"), op("FADD", "z", "z", to="s"), store("s")], N, GIVES),
    # The two loads read the same value.
    "test_load": ([load("u"), load("w"), KNOWN, test(left="w"), op("FADD", "u", "z", flags=C, to="d"), pick("d")],
                  [load("u"), load("w"), KNOWN, test(left="w"), *FOLDED, pick("d")], N, GIVES),
}


def phi(flags, value="s", other="z"):
    return [line.replace("G_PHI", flags + " G_PHI") for line in choose(value, other)]


def chosen(flags):
    """A function with loads, stores and a branch. Only the G_PHI can have a flag."""
    return branch([], [op("FMUL", "x", "y", to="s")], phi(flags) if flags else choose("s"))


LOOP_SUM = [op("FMUL", "x", "y", flags="nnan contract", to="m"), op("FADD", "a", "m", flags="nnan contract")]
LOOP_FUSED = [op("FMA", "x", "y", "a", flags="nnan contract")]


def selected(flags):
    return branch([], [op("FMUL", "x", "y", to="s")], [choose("s")[0].replace("%r:", "%a:"), f"%r:_(f32) = {flags}G_SELECT %b(i1), %a, %x"])


def flagged_loop(flags, body):
    return [line.replace("= G_PHI %z", f"= {flags} G_PHI %z") for line in loop(body)]


def crossed(first, second, body):
    return [times(2), "%o:_(i32) = G_CONSTANT i32 1", "%t:_(i32) = G_CONSTANT i32 0", *body, "G_BR %bb.1",
            "bb.1:", f"%a:_(f32) = {first} G_PHI %s(f32), %bb.0, %r(f32), %bb.1", f"%r:_(f32) = {second} G_PHI %z(f32), %bb.0, %a(f32), %bb.1",
            "%i:_(i32) = G_PHI %c(i32), %bb.0, %j(i32), %bb.1", "%j:_(i32) = G_SUB %i, %o", "%b:_(i1) = G_ICMP intpred(ne), %j(i32), %t",
            "G_BRCOND %b(i1), %bb.1", "G_BR %bb.2", "bb.2:"]


HALF = number("h", "5.000000e-01")
# The flags of a G_PHI are about the value that it selects.
for flag in ("nnan", "ninf", "nsz"):
    FLOW |= {f"phi_{flag}": (chosen(flag), chosen(""), P, None), f"phi_new_{flag}": (chosen(""), chosen(flag), R, None),
             f"phi_kept_{flag}": (branch([], SPLIT_SUM, phi(flag)), branch([], FUSED_SUM, phi(flag)), L, [C])}
FLOW |= {
    "phi_all": (chosen("nnan ninf nsz"), chosen("nsz"), P, None),
    "phi_wrong": (chosen("nnan nsz"), branch([], [op("FMUL", "x", "z", to="s")], phi("nnan nsz")), R, None),
    # A rewrite flag on a G_PHI permits no rewrite of the model. LangRef permits a rewrite through it.
    "phi_contract": (branch([], SPLIT_SUM, phi(C)), branch([], FUSED_SUM, phi(C)), L, [C]),
    "phi_kept_dropped": (branch([], SPLIT_SUM, phi("nnan ninf nsz")), branch([], FUSED_SUM, choose("s")), L, [C]),
    "phi_contract_alone": (chosen(C), branch([], [op("FMUL", "x", "z", to="s")], choose("s")), N, FORMS),
    "phi_contract_dropped": (chosen(C), chosen(""), P, None),
    "phi_new_contract": (chosen(""), chosen(C), N, "each rewrite flag of the new G_PHI: contract"),
    # LangRef permits a fusion through the G_PHI, and the model does not have it.
    "phi_through": (branch([], [op("FMUL", "x", "y", flags=C, to="s")], [phi(C)[0].replace("%r:", "%a:"), op("FADD", "a", "z", flags=C)]),
                    branch([op("FADD", "z", "z", to="d")], fused_to("s"), choose("s", "d")), N,
                    FORMS),
    "phi_loop": (flagged_loop("nnan", LOOP_SUM), flagged_loop("nnan", LOOP_FUSED), L, [C]),
    # A test that only the old side has is no condition of the new side, but a value without the test is not poison.
    "phi_nnan_other": (chosen("nnan"), branch([], [op("FMUL", "x", "z", to="s")], choose("s")), R, None),
    "phi_loop_dropped": (flagged_loop("nnan", LOOP_SUM), loop(LOOP_FUSED), L, [C]),
    "select_flow_nsz": (selected("nsz "), selected(""), P, None),
}
# One value of a flagged G_PHI has one use in the G_PHI, and each use after it is a use of the value.
FAST = "nnan nsz arcp contract"
QUOTIENT_PHI = [op("FDIV", "x", "y", flags=A, to="s")]
FLOW |= {
    "phi_two_uses": (branch([], SPLIT_SUM, [*phi("nsz"), op("FSUB", "r", "r", to="e"), store("e")]),
                     branch([], LOOP_FORMS, ["%w:_(f32) = nsz G_PHI %z(f32), %bb.0, %d(f32), %bb.1", "%r:_(f32) = nsz G_PHI %z(f32), %bb.0, %e(f32), %bb.1",
                                                op("FSUB", "r", "w", to="k"), store("k")]), N, "permits a different rewrite for each use"),
    # The set of the forms is known here, and the new side has no sum.
    "phi_one_use": (branch([], SPLIT_SUM, phi("nsz")), branch([], [op("FMUL", "x", "y", to="s")], phi("nsz")), R, None),
    # The rule for free values has no proof for a test after the expression.
    "phi_one_use_nnan": (branch([], SPLIT_SUM, phi("nnan")), branch([], [op("FMA", "x", "z", "y", to="s")], phi("nnan")), N, GIVES),
    "phi_quotient": (branch([], QUOTIENT_PHI, phi("nnan")), branch([], [*inverse()[:-1], op("FMUL", "x", "i", to="s")], phi("nnan")), L, [A]),
    "phi_most_flags": (branch([], [op("FMUL", "x", "y", flags=FAST, to="m"), op("FADD", "m", "z", flags=FAST, to="s")], phi(FAST)),
                       branch([], [op("FMA", "x", "y", "z", flags=FAST, to="s")], phi(FAST)), L, [C]),
    "phi_literal": (branch([], SPLIT_SUM, ["%r:_(f32) = nnan G_PHI %h(f32), %bb.0, %s(f32), %bb.1"], [HALF]),
                    branch([], FUSED_SUM, ["%r:_(f32) = nnan G_PHI %h(f32), %bb.0, %s(f32), %bb.1"], [HALF]), L, [C]),
    # Each G_PHI reads the value that the other one had before.
    "phi_exchange": (crossed("nnan", "nsz", SPLIT_SUM), crossed("nnan", "nsz", FUSED_SUM), L, [C]),
}
FLOW["select_flow_new_nsz"] = (selected(""), selected("nsz "), R, None)
for name, old, new, status in (("", "nsz ", "", P), ("_new", "", "nsz ", R)):
    TEST = "%b:_(i1) = G_FCMP floatpred(olt), %x(f32), %y"
    CASES[f"select_zero{name}"] = *([TEST, f"%r:_(f32) = {flags}G_SELECT %b(i1), %y, %z"] for flags in (old, new)), status, None
FLOW |= {
    "sign_flow": (branch([], [difference("nsz"), op("FNEG", "m", to="s")], choose("s")), branch([], [difference(first="z", second="x", to="s")], choose("s")),
                  N, SIGN + "G_FSUB"),
    "sign_flow_after": (branch([], [difference("nsz", to="s")], ["%m:_(f32) = G_PHI %z(f32), %bb.0, %s(f32), %bb.1", MINUS]),
                        branch([op("FNEG", "z", to="k")], [difference(first="z", second="x", to="s")], choose("s", "k")), N, SIGN + "G_FSUB"),
    **{f"sign_store{case}": ([load("u"), difference(flags, first="u"), op("FNEG", "m", to="s"), store("s")],
                             [load("u"), difference(first="z", second="u", to="s"), store("s")], status, detail)
       for case, flags, status, detail in (("", "nsz", N, SIGN + "G_FSUB"), ("_no_flag", "", R, None))},
    # LLVM can replace a loaded value by the stored value, so the sign is free at each read of the loaded value too.
    **{f"sign_load{case}": ([ZERO, difference("nsz", "k", "x"), store("m"), load("u", "q"), op("FNEG", "u"), "$vgpr0 = COPY %u(f32)"],
                            [ZERO, difference("nsz", "k", "x"), store("m"), new, KEPT], status, detail)
       for case, new, status, detail in (("", SAME, N, SIGN + "G_FSUB"), ("_wrong", op("FABS", "x"), R, None))},
    # The two edges of the phi read the same difference, and one read is after a negation.
    "sign_flow_uses": (branch([difference("nsz")], [op("FNEG", "m", to="s")], choose("s", "m")),
                       branch([difference()], [difference(first="z", second="x", to="s")], choose("s", "m")), N, SIGN + "G_FSUB"),
    "sign_store_many": ([load("u"), op("FMUL", "u", "y", flags="nsz", to="m"), op("FADD", "m", "z", flags="nsz", to="s"), store("s")],
                        [load("u"), op("FMUL", "u", "y", flags="nsz", to="m"), op("FSUB", "m", "z", flags="nsz", to="s"), store("s")], R, None),
    "sign_many_stores": (*([ZERO, difference("nsz", "k", "x"), op("FDIV", "y", "m", to="d"), op("FSQRT", "m", to="s"), MINUS, store("m", "p"), store(value),
                            KEPT, "$vgpr1 = COPY %d(f32)", "$vgpr2 = COPY %s(f32)"] for value in "rm"), R, None),
    "sign_flow_no_flag": (branch([], [difference(), op("FNEG", "m", to="s")], choose("s")),
                          branch([], [difference(first="z", second="x", to="s")], choose("s")), R, None),
    "sign_flow_wrong": (branch([], [difference("nsz"), op("FNEG", "m", to="s")], choose("s")),
                        branch([], [op("FADD", "x", "z", to="s")], choose("s")), R, None),
}
# A flag that has no model is never ignored.
FLOW |= {f"flag_{case}": (EVERY, flagged(start), U, f"the flag nnan of {name} has no model") for case, name, start in (
    ("load", "G_LOAD", "%u:_(f32) = G_LOAD"), ("store", "G_STORE", "G_STORE"), ("jump", "G_BR", "G_BR %bb.1"),
    ("branch", "G_BRCOND", "G_BRCOND"), ("constant", "G_CONSTANT", "%t:_(i32) = G_CONSTANT"))}
EQUIV = {
    # Forward and reverse status, and the status of the two directions together.
    "quotient": (QUOTIENT, inverse(A), L, L, L),
    "kept": ([op("FADD", "x", "y", flags=C), NEGATED], [op("FADD", "x", "y", flags=C)], P, P, P),
    # A new G_FMA with the flag permits forms that have no model, so there is no counterexample for the reverse direction.
    "fuse": (separate(C), fused(C), L, N, N),
    "fuse_plain": (separate(C), fused(), L, R, R),
    "reassociate": (*CASES["reassociate"][:2], L, L, L),
}


def successors(lines):
    """The text of the successors of each block. A block without a jump goes to the next one."""
    blocks = [line for line in lines if line.startswith("bb.")]
    edges = {block: set() for block in blocks}
    for line in lines:
        if line in edges:
            block = line
        elif "G_BR" in line:
            edges[block].update(re.findall(r"%bb\.\d+", line))
    for block, following in zip(blocks, blocks[1:]):
        edges[block] = edges[block] or {"%" + following[:-1]}
    return {block: ", ".join(sorted(names)) for block, names in edges.items() if names}


def body(name, lines):
    """The function reads only the inputs that it uses. The name of the case can select a type with 64 bits."""
    kept = "".join(f"implicit {line.split()[0]}, " for line in lines if line.startswith("$vgpr"))
    ty = "f64" if name.endswith("_double") else "<2 x f32>" if name.endswith("_vector") else "f32"

    def register(at):
        return f"$vgpr{at}" if ty == "f32" else f"$vgpr{2 * at}_vgpr{2 * at + 1}"

    if name in FLOW:
        # A function without %r returns no value.
        used = set(re.findall(r"%(\w+)", " ".join(lines)))
        edges = successors(["bb.0:", *lines])
        result = ["$vgpr16 = COPY %r(f32)", "S_ENDPGM 0, " + kept + "implicit $vgpr16"] if "r" in used else ["S_ENDPGM 0"]
        entry = [f"%{x}:_({ty}) = COPY {at}" for x, ty, at in (("x", "f32", "$vgpr0"), ("y", "f32", "$vgpr1"), ("z", "f32", "$vgpr2"), ("n", "i32", "$vgpr3"),
                 ("p", "p1", "$vgpr4_vgpr5"), ("q", "p1", "$vgpr6_vgpr7")) if x in used]
        body = ["bb.0:", "liveins: " + ", ".join(f"$vgpr{i}" for i in range(8)), *entry, *lines, *result]
        return [part for line in body for part in ((line, f"successors: {edges[line]}") if line in edges else (line,))]
    used = set(re.findall(r"%(\w+)", " ".join(lines)))
    entry = [f"%{x}:_({ty}) = COPY {register(at)}" for at, x in enumerate("xyzv") if x in used]
    return ["bb.0:", "liveins: " + ", ".join(f"$vgpr{i}" for i in range(8)), *entry, *(line.replace("(f32)", f"({ty})") for line in lines),
            f"{register(16)} = COPY %r({ty})",
            "S_ENDPGM 0, " + kept + f"implicit {register(16)}"]


def module(cases, side):
    modes = {name: name.split("_")[0] if name.split("_")[0] in MODES else "" for name in cases}
    names = "".join(f"  define void @{name}() #{list(MODES).index(mode)} {{\n    unreachable\n  }}\n" for name, mode in modes.items())

    def machine(mode):
        """The same mode for the machine function."""
        parts = zip(("output", "input"), MODES[mode].split("|"))
        lines = [f"    {kind}-{part}-denormals: false\n" for part, value in parts for kind in ("fp32", "fp64-fp16") if value == "preservesign"]
        return "machineFunctionInfo:\n  mode:\n" + "".join(lines) if lines else ""

    functions = "".join(f"---\nname: {name}\ntracksRegLiveness: true\n{machine(modes[name])}body: |\n" +
                        "".join(("  " if line.startswith("bb.") else "    ") + line + "\n" for line in body(name, case[side])) + "...\n"
                        for name, case in cases.items())
    return HEAD + names + TAIL + functions


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return json.loads(result.stdout) if result.stdout else result.stderr


def compare(directory, cases, code, *options):
    paths = []
    for side in range(2):
        path = Path(f"{directory}-{side}.mir")
        path.write_text(module(cases, side))
        paths.append(path)
    report = run("diff", *paths, *options, "--strict-ci", "--no-cache", "--output", directory, code=code)
    rows = report["runs"][0]["functions"]
    assert rows.keys() == cases.keys(), rows.keys()
    return rows, report["summary"]


def decided(name, row, status, detail):
    assert row["status"] == status, (name, row)
    assert ("licence" in row, "witness" in row, "claim" in row) == (status == L, status == R, status not in (N, U)), (name, row)
    if status == L:
        assert row["licence"] == {"flags": detail} and row["conclusion"] == "licensed_refinement", (name, row)
    elif status in (N, U):
        assert detail in row["reason"], (name, row)
    elif detail:
        assert row["theorem"] == detail, (name, row)


def rewrite(name, old, new):
    text = "inputs %x:_(f32), %y:_(f32), %z:_(f32)\n" + "\n".join([*old, "ret %r", "=>", *new, "ret %r"]) + "\n"
    return text.replace("i32", "i16").replace("i64", "i32").replace("f32", "f16") if name in HALF else text


def rejected(directory, name, change, message):
    path = Path(directory) / name
    saved = path.read_text()
    changed = change(saved)
    assert changed != saved, name
    path.write_text(changed)
    error = run("replay", "--strict", "--evidence", directory, code=2)
    path.write_text(saved)
    assert message in error, error


# Claims that a wrong driver could write. The second expression and the new side agree, but no flag permits the expression.
FORGED = [
    # Another operand order.
    ("only", [(".wide (.fma .single) 131072 0 1 2", ".wide (.fma .single) 131072 0 2 1"),
              (".wide (.fma .single) 8192 0 1 2", ".wide (.fma .single) 8192 0 2 1")]),
    ("regrouped", [(".arith .add .single 131074 0 65536", ".arith .add .single 131074 1 65536"),
                   (".arith .add .single 8194 0 3", ".arith .add .single 8194 1 3"), (".same 6 [(0,0)", ".same 6 [(1,1)")]),
    # One instruction does not have the flag.
    ("only", [('"G_FMUL",[.contract]', '"G_FMUL",[]')]),
    ("inverse", [('"G_FDIV",[.arcp]⟩ .single) 8193 8192', '"G_FDIV",[.contract]⟩ .single) 8193 8192')]),
    ("regrouped", [('"G_FADD",[.reassoc]⟩ .single) 8193 8192', '"G_FADD",[.contract]⟩ .single) 8193 8192')]),
    # The numerator is 2.
    ("inverse", [("0x3F800000", "0x40000000"), ("0x3f800000", "0x40000000")]),
    # The function returns another value.
    ("only", [("131073) (.input (n:=32) 8195)⟩),\n.base (.det ⟨32,3145736, (.input (n:=32) 4)", "131073) (.input (n:=32) 8195)⟩),\n.base (.det ⟨32,3145736, (.input (n:=32) 2)"),
              (".base (.det ⟨32,3145736, (.input (n:=32) 3)", ".base (.det ⟨32,3145736, (.input (n:=32) 2)"), (",.copy 8193])]", ",.copy 1048578])]")]),
    # The second expression is not in the list, or it has another flag.
    ("only", [(".site .contract true", ".new")]),
    ("only", [(".site .contract true", ".keep")]),
    ("regrouped", [(".site .reassoc true", ".keep")]),
    ("only", [(".site .contract true", ".site .arcp true"), ("Extends [.contract]", "Extends [.arcp]"), ("Licensed [.contract]", "Licensed [.arcp]")]),
    # A function with blocks. The flag is on one instruction, or the original function uses a new register.
    ("flow-only", [('"G_FMUL",[.contract]', '"G_FMUL",[]')]),
    ("flow-only", [(".wide (.fma .single) 131072 0 1 2", ".wide (.fma .single) 131072 0 2 1"),
                   (".wide (.fma .single) 3 0 1 2", ".wide (.fma .single) 3 0 2 1")]),
    ("flow-only", [(".site .contract true", ".keep")]),
    ("flow-only", [("(32,262146,393218)", "(32,131073,393218)"), ("(.input (n:=32) 262146)", "(.input (n:=32) 131073)")]),
    ("flow-only", [("([.part o0_0A", "([.part x1_0A"), ("([.part x1_0A x1_0Acts", "([.part o0_0A x1_0Acts")]),
]


def lean(directory, changes, accepted):
    text = Path(directory, "claim-0.lean").read_text()
    for before, after in changes:
        assert before in text, (directory, before)
        text = text.replace(before, after)
    path = Path("forged.lean").resolve()
    path.write_text(text)
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=root, capture_output=True, text=True)
    assert (result.returncode == 0 and "KERNEL_CHECKED" in result.stdout) == accepted, (directory, changes, result.stdout[-2000:])
    assert accepted or "rewritesPermitted" in text and re.search("xtendsOK|original|before", result.stdout), (changes, result.stdout[-2000:])


# The rewrite path has no model of these flags. Its fallback gives the answer of the functions. A function of the fallback has no
# G_FCONSTANT.
FILES = {name: CASES[name] for name in ("fuse", "split", "contract_dropped", "contract_new", "reassociate")}
HALF = "fuse_product", "multiply_to_divide", "through_integer", "through_negation", "fuse_commuted", "swap_FADD_contract", "swap_FMUL_"
FILES |= {name: CASES[name] for name in HALF}
# The product in this file is an f16 operation. LLVM can calculate it in f32, so the flag gives no counterexample (c3a4c55c).
FILES["fuse_product"] = (*CASES["fuse_product"][:2], N, "the flag contract of G_FMUL permits forms that have no model for this type")
FILES["reciprocal"] = (QUOTIENT, ["%k:_(i32) = G_CONSTANT i32 1065353216", "%o:_(f32) = G_BITCAST %k(i32)", *inverse(A)[1:]], L, [A])

if __name__ == "__main__" and sys.argv[1] == "prove":
    rows, summary = compare("licence", CASES, 4, "--forward")
    for name, (_, _, status, detail) in CASES.items():
        decided(name, rows[name], status, detail)
    count = [case[2] for case in CASES.values()].count
    assert (summary["proven"], summary["licensed"], summary["refuted"], summary["unknown"]) == tuple(map(count, (P, L, R, N))), summary
    rows, summary = compare("flow", FLOW, 4, "--forward")
    for name, (_, _, status, detail) in FLOW.items():
        decided(name, rows[name], status, detail)
    compare("flow-only", {name: FLOW[name] for name in ("branch", "memory")}, 8, "--forward")
    compare("flow-wrong", {name: FLOW[name] for name in ("branch_wrong", "memory_wrong")}, 4, "--forward")
    # The verdict of a report is also different from the verdict of a plain proof.
    _, summary = compare("only", {"fuse": CASES["fuse"]}, 8, "--forward")
    assert summary["verdict"] == L and summary["proven"] == 0, summary
    _, summary = compare("mixed", {name: CASES[name] for name in ("fuse", "contract_kept")}, 8, "--forward")
    assert summary["verdict"] == L and summary["proven"] == 1, summary
    compare("regrouped", {"reassociate": CASES["reassociate"]}, 8, "--forward")
    compare("swapped", {"swap_FADD_contract": CASES["swap_FADD_contract"]}, 0, "--forward")
    compare("inverse", {"reciprocal_drop": CASES["reciprocal_drop"]}, 8, "--forward")
    for directory in ("only", "regrouped", "inverse", "flow-only"):
        lean(directory, [], True)
    for directory, changes in FORGED:
        lean(directory, changes, False)
    result = subprocess.run(["lake", "env", "lean", str(root / "mir-infra/tests/licence-claims.lean")], cwd=root, capture_output=True, text=True)
    assert result.returncode == 0 and "LICENCE_CLAIMS_CHECKED" in result.stdout, result.stdout
    _, summary = compare("partial", {name: CASES[name] for name in ("fuse", "not_subset")}, 6, "--forward")
    assert summary["verdict"] == "PARTIAL", summary
    rows, _ = compare("both", EQUIV, 4)
    for name, (_, _, forward, reverse, status) in EQUIV.items():
        row = rows[name]
        assert (row["forwardStatus"], row["reverse"]["status"], row["status"]) == (forward, reverse, status), (name, row)
        assert ("licence" in row, "licence" in row["reverse"]) == (forward == L, reverse == L), (name, row)
        if status == N:
            assert FORMS in row["reverse"]["reason"] and row["conclusion"] == "unresolved", (name, row)
        elif status != R:
            assert row["conclusion"] == ("licensed_equivalence" if status == L else "behavioral_equivalence"), (name, row)
    for name, (old, new, _, _) in FILES.items():
        Path(f"file-{name}.mir").write_text(rewrite(name, old, new))
    report = run("verify", *(f"file-{name}.mir" for name in FILES), "--strict-ci", "--output", "files", code=4)
    for (name, (_, _, status, detail)), row in zip(FILES.items(), report["results"], strict=True):
        assert row["status"] == status, (name, row)
        if status == N:
            assert detail in row["reason"] and "replay" not in row, (name, row)
            continue
        assert row["path"] == "function" and row["replay"] == "ACCEPTED", (name, row)
        assert row.get("licence") == ({"flags": detail} if status == L else None), (name, row)

if __name__ == "__main__" and sys.argv[1] == "replay":
    for directory in ("licence", "only", "regrouped", "swapped", "mixed", "partial", "both", "files", "flow", "flow-only", "flow-wrong"):
        assert run("replay", "--strict", "--evidence", directory, code=0)["status"] == "ACCEPTED", directory
    # A changed answer, a changed flag, a changed theorem and a changed input have no acceptance.
    rejected("only", "report.json", lambda text: text.replace('"LICENSED"', '"PROVED"'), "mismatch")
    rejected("only", "report.json", lambda text: text.replace('"flags":["contract"]', '"flags":["arcp"]'), "mismatch")
    rejected("only", "claim-0.lean", lambda text: text.replace("Licensed [.contract]", "Licensed [.contract,.arcp]"), "missing witness")
    rejected("only", "right.mir", lambda text: text.replace("G_FMA %x, %y, %z", "G_FMA %x, %z, %y"), "mismatch")
    rejected("regrouped", "report.json", lambda text: text.replace('"flags":["reassoc"]', '"flags":["contract"]'), "mismatch")
    rejected("regrouped", "claim-0.lean", lambda text: text.replace(".site .reassoc true", ".site .reassoc false"), "missing witness")
    rejected("regrouped", "right.mir", lambda text: text.replace("G_FADD %y, %z", "G_FADD %y, %x"), "mismatch")
    rejected("swapped", "right.mir", lambda text: text.replace("G_FADD %y, %x", "G_FADD %y, %y"), "mismatch")
    rejected("swapped", "claim-0.lean", lambda text: text.replace(".exchange", ".keep"), "missing witness")
    rejected("flow-only", "report.json", lambda text: text.replace('"LICENSED"', '"PROVED"'), "mismatch")
    rejected("flow-only", "report.json", lambda text: text.replace('"flags":["contract"]', '"flags":["reassoc"]'), "mismatch")
    for index in 0, 1:
        rejected("flow-only", f"claim-{index}.lean", lambda text: text.replace("FlowLicensed [.contract]", "FlowLicensed [.contract,.arcp]"), "claim rejected")
    rejected("flow-only", "right.mir", lambda text: text.replace("G_STORE %s(f32), %q(p1)", "G_STORE %s(f32), %p(p1)"), "mismatch")
    rejected("flow-wrong", "report.json", lambda text: text.replace('"REFUTED"', '"LICENSED"'), "mismatch")
