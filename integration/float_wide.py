"""Executable copy of GMIR/FPWide.lean: G_FMA and the eight minimum and maximum operations (Phase 2.9, B3).

The search and the tests use it, and a proof never does. An outcome is a number, or None for a NaN of the operands. `outcomes`
lists them for ALL readings of the open points `bf16-fused`, `minnum-zero`, `minnum-snan` and `flush-minmax` of
docs/phase29/forms.json, so a result that depends on a reading has more than one outcome. `modes` is the input mode and the output
mode of a minimum or maximum operation, or () for the default ones (`FPWide.extremeIn`). The arithmetic operations and the operand of a
comparison are here only with modes (`FPWide.moded`, GMIR/FPModed.lean). tests/test_float_joined.py checks the arithmetic
through function verification and strict replay. tests/test_float_minmax.py checks the extrema.

G_FMAD has no site: region_float.py writes it as G_FMUL and then G_FADD (`fmad_steps` in GMIR/FPWideRules.lean).
"""
from fractions import Fraction

import float_arith
from float_format import BFLOAT, FORMATS, SINGLE, cast_value, flushed, nan_result, rounded

# The opcode -> the constructor of `GMIR.FPExtreme`.
EXTREMA = {"G_FMINNUM": "minnum", "G_FMAXNUM": "maxnum", "G_FMINNUM_IEEE": "minnum_ieee", "G_FMAXNUM_IEEE": "maxnum_ieee",
           "G_FMINIMUM": "minimum", "G_FMAXIMUM": "maximum", "G_FMINIMUMNUM": "minimumnum", "G_FMAXIMUMNUM": "maximumnum"}
WIDE = {"G_FMA": "fma", **EXTREMA}
FUSED = ("G_FMA", "G_FMAD")     # They have three operands.
# `FPExtreme.rule`: the treatment of a NaN.
RULES = {"minnum": "num", "minnum_ieee": "ieee", "minimum": "propagate", "minimumnum": "number"}
# The opcode -> the operation of `GMIR.FPModed`. `FP_READ` is the operand of a G_FCMP. Only families/floats.py writes it.
READ = "FP_READ"
MODED = {**float_arith.BINARY, "G_FSQRT": "root", "G_FMA": "fma", READ: "read"}
COUNT = {**dict.fromkeys(float_arith.BINARY.values(), 2), "root": 1, "fma": 3, "read": 1}
RULES |= {name.replace("min", "max", 1): rule for name, rule in RULES.items()}
# `FPExtreme.relaxes`: the operation on the left can become the one on the right.
RELAXED = {"minnum": "minimumnum", "maxnum": "maximumnum"}


ROUNDING = {"G_FCEIL": "ceil", "G_FFLOOR": "floor", "G_INTRINSIC_TRUNC": "trunc",
            "G_INTRINSIC_ROUND": "round", "G_INTRINSIC_ROUNDEVEN": "roundeven",
            "G_FRINT": "rint", "G_FNEARBYINT": "nearbyint"}
TARGET = {"G_AMDGPU_FMED3": "med3_true_true", "G_AMDGPU_CLAMP": "clamp_true_true"}
INTEGRAL = {**ROUNDING, **TARGET}
ARITY = {**COUNT, **dict.fromkeys(ROUNDING.values(), 1), "med3_true_true": 3, "clamp_true_true": 1}


def integral_lean(op):
    return f"(.{op.split('_')[0]} .gfx1250)" if op in TARGET.values() else "." + op


def integral(op, f, xs, modes, number=False):
    """FPIntegral.value. Work in exact rational magnitudes including ties below one."""
    given, out = modes
    x = flushed(given, f, xs[0])
    if op in ROUNDING.values():
        if f.is_nan(x):
            return None
        if f.exponent(x) == f.top:
            return x
        q, r = divmod(abs(f.value(x)), 1)
        if op in ("ceil", "floor", "trunc"):
            up = bool(r) and (op == ("floor" if f.sign(x) else "ceil"))
        else:
            up = 2*r > 1 or 2*r == 1 and (op == "round" or q % 2 == 1)
        return rounded(f, Fraction(q + up), f.sign(x))
    if op == "clamp_true_true":
        return 0 if f.is_nan(x) else flushed(out, f, pick(f, False, pick(f, True, x, 0), f.bias << f.frac))

    def minimum(a, b):
        if not number:
            if f.is_nan(a) and not f.quiet(a):
                return a | 1 << (f.frac - 1)
            if f.is_nan(b) and not f.quiet(b):
                return b | 1 << (f.frac - 1)
        if f.is_nan(a):
            return (a | 1 << (f.frac - 1)) if f.is_nan(b) else b
        return a if f.is_nan(b) else pick(f, False, a, b)

    y, z = (flushed(given, f, v) for v in xs[1:])
    v = minimum(minimum(x, y), z) if any(map(f.is_nan, xs)) else pick(f, True, minimum(x, y), minimum(pick(f, True, x, y), z))
    return flushed(out, f, v)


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
    xs = xs[:ARITY.get(op, 2)]
    return [f.nan(f.sign(x), 1, f.payload(x)) if RULES.get(op) == "ieee" and f.is_nan(x) else x for x in xs]


def number(op, f, xs):
    """`FPModed.value`: the number for the operands, or None."""
    xs = xs[:COUNT[op]]
    if any(map(f.is_nan, xs)):
        return None
    if op == "read":
        return xs[0]
    return fused(f, *xs) if op == "fma" else float_arith.square_root(f, *xs) if op == "root" else float_arith.arithmetic(op, f, *xs)


def outcomes(op, f, xs, low=True, high=True, last=True, modes=()):
    """`FPWide.outcomes`. `low` and `high` are the bits of a choice number that select a number, and `last` flushes a result."""
    if op in INTEGRAL.values():
        return [integral(op, f, xs, modes, number) for number in (False, True)]
    if modes:
        given, out = modes
        if op in COUNT:
            read = [number(op, f, xs), number(op, f, [flushed(given, f, x) for x in xs])]
            return [*([] if last and not high else read), *(v if v is None else flushed(out, f, v) for v in read if last)]
        read = outcomes(op, f, [flushed(given, f, x) for x in xs], low, high)
        return [*outcomes(op, f, xs, low, high), *read, *(v if v is None else flushed(out, f, v) for v in read if last)]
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


def selected(op, f, xs, coin, modes=()):
    """`FPWide.selected`: the outcomes for the choice number `coin`, or for each one."""
    bits = () if coin is None else (coin % 2 == 1, coin >> f.coins & 1 == 1, coin >> f.coins + 1 & 1 == 1)
    return outcomes(op, f, xs, *bits, modes=modes)


def nan_fixed(op, f, xs, n):
    """`nanFixed` for the NaN operands of the operation: a NaN that each target has, or None."""
    n %= 1 << f.coins
    return None if n >> 1 & 3 == 3 else nan_result(f, (), float_arith.nans(f, nan_operands(op, f, xs)), n)


def exact(op, f, xs, modes=()):
    """The result if it is one number for each choice and each reading, else None."""
    found = set(outcomes(op, f, xs, modes=modes))
    return found.pop() if len(found) == 1 else None


def permitted(op, f, xs, n, modes=()):
    """`FPWide.fixed`: the result for the choice `n` that each environment has, or None."""
    first, *rest = selected(op, f, xs, n, modes)
    if any(v != first for v in rest):
        return None
    return nan_fixed(op, f, xs, n) if first is None else first


def choices(op, f, xs, modes=()):
    """Choice numbers that give each result of `permitted`, and each result of `run` in each reading."""
    some = outcomes(op, f, xs, modes=modes)
    if len(set(some)) == 1 and some[0] is not None:
        return range(1)
    count = len(float_arith.nans(f, nan_operands(op, f, xs)))
    small = [0, 1, *(8 * k + 2 * case + s for k in range(count) for case in (1, 2) for s in (0, 1))]
    return [n | bit << f.coins for bit in range(1 if op in INTEGRAL.values() else 4 if modes else 1 if op == "fma" else 2) for n in small]


def run(op, f, xs, n, modes=(), zeros=False, signaling=False, doubled=False, obeyed=False):
    """`FPWide.run` for a target without extra payloads, in one reading of the open points. `obeyed` is `FPEnv.flushed`."""
    if op in INTEGRAL.values():
        value = integral(op, f, xs, modes)
        return nan_result(f, (), float_arith.nans(f, xs[:1]), n % (1 << f.coins)) if value is None else value
    if modes and op in COUNT:
        value = number(op, f, [flushed(modes[0], f, x) for x in xs] if obeyed else xs)
        if value is None:
            return nan_result(f, (), float_arith.nans(f, nan_operands(op, f, xs)), n % (1 << f.coins))
        return flushed(modes[1], f, value) if n >> f.coins + 1 & 1 else value
    if modes and obeyed:
        value = run(op, f, [flushed(modes[0], f, x) for x in xs], n, (), zeros, signaling)
        return flushed(modes[1], f, value) if n >> f.coins + 1 & 1 else value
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


def is_wide(inst):
    return inst[0] in ("wide", "wideIn")


def parts(inst):
    """The operation, the format and the modes of `("wide", op, a, w, dst, x, y, z)` or `("wideIn", given, out, op, a, w, ...)`."""
    return (inst[3], FORMATS[inst[4]], inst[1:3]) if inst[0] == "wideIn" else (inst[1], FORMATS[inst[2]], ())
