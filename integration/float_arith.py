"""Executable copy of the arithmetic of GMIR/FPArith.lean: G_FADD, G_FSUB, G_FMUL, G_FDIV and G_FSQRT (Phase 2.9, B2).

The search and the tests use it, and a proof never does. The values are exact fractions, so no result comes from a host float.
tests/test_region_arith.py compares it with an independent reference and with Lean.
"""
from fractions import Fraction
from math import isqrt

from float_format import cast_value, nan_result, rounded, carried
from region_convert import from_integer

# The opcode -> the constructor of `GMIR.FPArithOp`.
BINARY = {"G_FADD": "add", "G_FSUB": "sub", "G_FMUL": "mul", "G_FDIV": "div"}


def arithmetic(op, f, x, y):
    """`GMIR.FPFormat.arith` for two patterns that are not NaNs. None is an invalid operation."""
    if op == "sub":
        op, y = "add", y ^ f.signbit
    a, b, sign = f.exponent(x) == f.top, f.exponent(y) == f.top, f.sign(x) ^ f.sign(y)
    infinity, zero = sign << (f.width - 1) | f.top << f.frac, sign << (f.width - 1)
    if op == "add":
        if a or b:
            return None if a and b and sign else x if a else y
        total = f.value(x) + f.value(y)
        return rounded(f, total, int(total < 0) if total or sign else f.sign(x))
    empty = [not v & ~f.signbit for v in (x, y)]
    if op == "mul":
        if a or b:
            return None if any(empty) else infinity
        return rounded(f, f.value(x) * f.value(y), sign)
    if a or b:
        return None if a and b else infinity if a else zero
    if empty[1]:
        return None if empty[0] else infinity
    return rounded(f, f.value(x) / f.value(y), sign)


def square_root(f, x):
    """`GMIR.FPFormat.root` for a pattern that is not a NaN."""
    if not x & ~f.signbit or x == f.top << f.frac:
        return x
    if f.sign(x):
        return None
    # The root in units of 2**-k. The last bit says that the root is not exact.
    k = f.bias + 2 * f.frac + 8
    scaled = f.value(x) * (1 << 2 * k)
    n = scaled.numerator // scaled.denominator
    r = isqrt(n)
    return rounded(f, Fraction(2 * r + (r * r != scaled), 1 << k + 1), 0)


def nans(f, xs):
    """`GMIR.FPFormat.nans`."""
    return [(f.quiet(x), f.payload(x)) for x in xs if f.is_nan(x)]


def exact(inst, formats, xs):
    """The result of a site that is not a NaN, or None. `inst` is a site of region_float.py, and `xs` are its operands."""
    kind, f = inst[0], formats[0]
    if kind == "int":
        return from_integer(inst[1], f, inst[2], *xs)
    if any(map(f.is_nan, xs)):
        return None
    if kind == "arith":
        return arithmetic(inst[1], f, *xs)
    return square_root(f, *xs) if kind == "root" else cast_value(f, formats[1], *xs) if kind == "cast" else xs[0]


def inputs(inst, formats, xs):
    """The NaN operands in the result format, as (quiet bit, payload)."""
    if inst[0] == "cast":
        return [(q, carried(*formats, p)) for q, p in nans(formats[0], xs)]
    return nans(formats[0], xs)


def permitted(inst, formats, xs, n):
    """The result for the choice `n` that each target has, or None: `FPOp.fixed` and `nanFixed` in GMIR/FPProgram.lean."""
    value = exact(inst, formats, xs)
    if value is not None:
        return value
    if inst[0] == "canon" or n >> 1 & 3 == 3:
        return None
    return nan_result(formats[-1], (), inputs(inst, formats, xs), n)


def choices(inst, formats, xs):
    """Choice numbers that give each result of `permitted`."""
    if exact(inst, formats, xs) is not None:
        return range(1)
    count = len(inputs(inst, formats, xs))
    return [0, 1, *(8 * k + 2 * case + s for k in range(count) for case in (1, 2) for s in (0, 1))]
