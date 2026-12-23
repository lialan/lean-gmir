"""Executable copy of GMIR/FPWide.lean: G_FMA and the eight minimum and maximum operations (Phase 2.9, B3).

The search and the tests use it, and a proof never does. An outcome is a number, or None for a NaN of the operands. `outcomes`
lists them for ALL readings of the open points `bf16-fused`, `minnum-zero` and `minnum-snan` of docs/phase29/forms.json, so a
result that depends on a reading has more than one outcome. tests/test_region_fused.py compares this file with an independent
reference and with Lean.

G_FMAD has no site: region_float.py writes it as G_FMUL and then G_FADD (`fmad_steps` in GMIR/FPWideRules.lean).
"""
import float_arith
from float_format import BFLOAT, FORMATS, SINGLE, cast_value, nan_result, rounded

# The opcode -> the constructor of `GMIR.FPExtreme`.
EXTREMA = {"G_FMINNUM": "minnum", "G_FMAXNUM": "maxnum", "G_FMINNUM_IEEE": "minnum_ieee", "G_FMAXNUM_IEEE": "maxnum_ieee",
           "G_FMINIMUM": "minimum", "G_FMAXIMUM": "maximum", "G_FMINIMUMNUM": "minimumnum", "G_FMAXIMUMNUM": "maximumnum"}
WIDE = {"G_FMA": "fma", **EXTREMA}
FUSED = ("G_FMA", "G_FMAD")     # They have three operands.
# `FPExtreme.rule`: the treatment of a NaN.
RULES = {"minnum": "num", "minnum_ieee": "ieee", "minimum": "propagate", "minimumnum": "number"}
RULES |= {name.replace("min", "max", 1): rule for name, rule in RULES.items()}
# `FPExtreme.relaxes`: the operation on the left can become the one on the right.
RELAXED = {"minnum": "minimumnum", "maxnum": "maximumnum"}


def fused(f, x, y, z):
    """`GMIR.FPFormat.fused`: `x * y + z` with one rounding, or None for an invalid operation. No operand is a NaN."""
    def infinite(v):
        return f.exponent(v) == f.top

    def zero(v):
        return not v & ~f.signbit
    sign = f.sign(x) ^ f.sign(y)
    if infinite(x) and zero(y) or zero(x) and infinite(y):
        return None
    if infinite(x) or infinite(y):
        return None if infinite(z) and f.sign(z) != sign else sign << f.width - 1 | f.top << f.frac
    if infinite(z):
        return z
    total = f.value(x) * f.value(y) + f.value(z)
    return rounded(f, total, int(total < 0) if total or sign != f.sign(z) else sign)


def fused_twice(x, y, z):
    """G_FMA of `bf16` as AMDGPULegalizerInfo.cpp widens it: G_FMA of `f32`, then G_FPTRUNC."""
    value = fused(SINGLE, x << 16, y << 16, z << 16)
    return None if value is None else cast_value(SINGLE, BFLOAT, value)


def pick(f, maximum, x, y):
    """`GMIR.FPFormat.pick`. -0 is directly below +0."""
    def place(v):
        magnitude = v & f.signbit - 1
        return -magnitude - 1 if f.sign(v) else magnitude
    less = place(x) <= place(y)
    return (y if less else x) if maximum else x if less else y


def nan_operands(op, f, xs):
    """`FPWide.ins`: an IEEE operation first makes its NaN operands quiet."""
    xs = xs if op == "fma" else xs[:2]
    return [f.nan(f.sign(x), 1, f.payload(x)) if RULES.get(op) == "ieee" and f.is_nan(x) else x for x in xs]


def outcomes(op, f, xs, low=True, high=True):
    """`FPWide.outcomes`. `low` and `high` are the bits of a choice number that select a number."""
    x, y, z = xs
    if op == "fma":
        return [None] if any(map(f.is_nan, xs)) else [fused(f, x, y, z), fused_twice(x, y, z) if f == BFLOAT else fused(f, x, y, z)]
    rule, maximum = RULES[op], op.startswith("max")
    if f.is_nan(x) and f.is_nan(y):
        return [None]
    if f.is_nan(x) or f.is_nan(y):
        m, v = (x, y) if f.is_nan(x) else (y, x)
        if rule == "propagate" or rule == "ieee" and not f.quiet(m):
            return [None]
        return [v, None] if rule == "num" and not f.quiet(m) and high else [v]
    if rule == "num" and low and not (x | y) & ~f.signbit:
        return [pick(f, maximum, x, y), pick(f, not maximum, x, y)]
    return [pick(f, maximum, x, y)]


def selected(op, f, xs, coin):
    """`FPWide.selected`: the outcomes for the choice number `coin`, or for each one."""
    return outcomes(op, f, xs) if coin is None else outcomes(op, f, xs, coin % 2 == 1, coin >> f.coins & 1 == 1)


def nan_fixed(op, f, xs, n):
    """`nanFixed` for the NaN operands of the operation: a NaN that each target has, or None."""
    n %= 1 << f.coins
    return None if n >> 1 & 3 == 3 else nan_result(f, (), float_arith.nans(f, nan_operands(op, f, xs)), n)


def exact(op, f, xs):
    """The result if it is one number for each choice and each reading, else None."""
    found = set(outcomes(op, f, xs))
    return found.pop() if len(found) == 1 else None


def permitted(op, f, xs, n):
    """`FPWide.fixed`: the result for the choice `n` that each environment has, or None."""
    first, *rest = selected(op, f, xs, n)
    if any(v != first for v in rest):
        return None
    return nan_fixed(op, f, xs, n) if first is None else first


def choices(op, f, xs):
    """Choice numbers that give each result of `permitted`."""
    some = outcomes(op, f, xs)
    if len(set(some)) == 1 and some[0] is not None:
        return range(1)
    count = len(float_arith.nans(f, nan_operands(op, f, xs)))
    small = [0, 1, *(8 * k + 2 * case + s for k in range(count) for case in (1, 2) for s in (0, 1))]
    return [n | bit << f.coins for bit in ((0,) if op == "fma" else (0, 1)) for n in small]


def run(op, f, xs, n, zeros=False, signaling=False, doubled=False):
    """`FPWide.run` for a target without extra payloads, in one reading of the open points."""
    if op == "fma":
        found = outcomes(op, f, xs)
        value = found[-1] if doubled else found[0]
    else:
        value = selected(op, f, xs, n)[-1]
        if not f.is_nan(xs[0]) and not f.is_nan(xs[1]):
            value = value if zeros else outcomes(op, f, xs, low=False)[0]
        elif not signaling:
            value = outcomes(op, f, xs, high=False)[0]
    return nan_result(f, (), float_arith.nans(f, nan_operands(op, f, xs)), n % (1 << f.coins)) if value is None else value


def returned(op, f, regs, values):
    """The position of the operand that the operation can always return, with the rule, or None: `same₃` and `keep₃`.

    `regs` are the registers of the operands, and `values` their constants or None.
    """
    if op != "fma":
        return ("sameOperands", 0) if RULES[op] != "ieee" and regs[0] == regs[1] else None
    if values[2] == f.signbit:
        for at, rule in ((1, "fusedKeep"), (0, "fusedKeepLeft")):
            if values[at] == f.bias << f.frac:
                return rule, 1 - at
    return None


def format_of(inst):
    """The operation and the format of a site `("wide", op, a, w, dst, x, y, z)`."""
    return inst[1], FORMATS[inst[2]]
