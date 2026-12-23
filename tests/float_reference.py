"""An independent numeric reference for the floating-point operations of Phase 2.9 (29G04).

It uses exact fractions and the Python library only. It imports no module of this repository, and no production module may
import it. `test_float_inventory` compares it with the host processor. A pattern is an integer. Rounding is to nearest, ties
to even, with subnormals preserved. A NaN result is the text "nan", because the permitted set is a question of the model
and not of arithmetic. A conversion to an integer that is poison is None.
"""
from fractions import Fraction
from math import isqrt

FORMATS = {"f16": (5, 10), "bf16": (8, 7), "f32": (8, 23), "f64": (11, 52)}      # exponent bits, fraction bits
NAN = "nan"


def width(fmt):
    return 1 + sum(FORMATS[fmt])


def infinity(fmt, neg=False):
    e, m = FORMATS[fmt]
    return (int(neg) << e + m) | ((1 << e) - 1) << m


def decode(fmt, bits):
    """(kind, negative, magnitude) with the kinds "nan", "inf" and "num"."""
    e, m = FORMATS[fmt]
    neg, exp, frac = bool(bits >> e + m), bits >> m & (1 << e) - 1, bits & (1 << m) - 1
    if exp == (1 << e) - 1:
        return (NAN if frac else "inf"), neg, None
    emin = 2 - (1 << e - 1)
    return "num", neg, Fraction(frac + (exp > 0) * 2 ** m) * Fraction(2) ** (max(exp, 1) - 1 + emin - m)


def encode(fmt, x, neg=False):
    """The nearest pattern for an exact value. `neg` is the sign of a zero."""
    e, m = FORMATS[fmt]
    if x:
        neg = x < 0
    sign, x = int(neg) << e + m, abs(Fraction(x))
    if not x:
        return sign
    emin, k = 2 - (1 << e - 1), x.numerator.bit_length() - x.denominator.bit_length()
    k = max(k - (Fraction(2) ** k > x), emin)
    q = x / Fraction(2) ** (k - m)
    n, rest = divmod(q.numerator, q.denominator)
    n += 2 * rest > q.denominator or 2 * rest == q.denominator and n % 2
    return sign | min((k - emin << m) + n, infinity(fmt))


def value(neg, x):
    return -x if neg else x


def add(fmt, a, b):
    (ka, na, xa), (kb, nb, xb) = decode(fmt, a), decode(fmt, b)
    if NAN in (ka, kb) or ka == kb == "inf" and na != nb:
        return NAN
    if "inf" in (ka, kb):
        return infinity(fmt, na if ka == "inf" else nb)
    return encode(fmt, value(na, xa) + value(nb, xb), na and nb)


def negate(fmt, a):
    return a ^ 1 << width(fmt) - 1


def sub(fmt, a, b):
    return add(fmt, a, negate(fmt, b))


def fma(fmt, a, b, c=None):
    """The exact a * b + c with one rounding. Without c it is the product."""
    (ka, na, xa), (kb, nb, xb) = decode(fmt, a), decode(fmt, b)
    neg = na != nb
    if NAN in (ka, kb) or "inf" in (ka, kb) and 0 in (xa, xb):
        return NAN
    if c is None:
        return infinity(fmt, neg) if "inf" in (ka, kb) else encode(fmt, value(neg, xa * xb), neg)
    kc, nc, xc = decode(fmt, c)
    if kc == NAN or "inf" in (ka, kb) and kc == "inf" and nc != neg:
        return NAN
    if "inf" in (ka, kb, kc):
        return infinity(fmt, nc if kc == "inf" else neg)
    return encode(fmt, value(neg, xa * xb) + value(nc, xc), neg and nc)


def mul(fmt, a, b):
    return fma(fmt, a, b)


def fmad(fmt, a, b, c):
    product = mul(fmt, a, b)
    return NAN if product == NAN else add(fmt, product, c)


def div(fmt, a, b):
    (ka, na, xa), (kb, nb, xb) = decode(fmt, a), decode(fmt, b)
    neg = na != nb
    if NAN in (ka, kb) or ka == kb == "inf" or xa == 0 and xb == 0:
        return NAN
    if ka == "inf" or xb == 0:
        return infinity(fmt, neg)
    return encode(fmt, 0 if kb == "inf" else value(neg, xa / xb), neg)


def sqrt(fmt, a):
    k, neg, x = decode(fmt, a)
    if k == NAN or neg and x != 0:
        return NAN
    if k == "inf" or not x:
        return a
    scale = 4 ** 1200                    # Enough bits below each root. A half unit marks an inexact root.
    n = x * scale
    root = isqrt(n.numerator // n.denominator)
    return encode(fmt, Fraction(2 * root + (root * root != n), 2 ** 1201))


def convert(src, dst, a):
    """fpext and fptrunc."""
    k, neg, x = decode(src, a)
    return NAN if k == NAN else infinity(dst, neg) if k == "inf" else encode(dst, value(neg, x), neg)


def from_int(signed, bits, dst, n):
    return encode(dst, n - (1 << bits) if signed and n >> bits - 1 else n)


def to_int(signed, bits, src, a, saturate=False):
    """The result bits, or None for poison."""
    k, neg, x = decode(src, a)
    low, high = (-(1 << bits - 1), (1 << bits - 1) - 1) if signed else (0, (1 << bits) - 1)
    if k == NAN:
        return 0 if saturate else None
    if k == "inf":
        return (low if neg else high) % (1 << bits) if saturate else None
    n = value(neg, x.numerator // x.denominator)
    return min(max(n, low), high) % (1 << bits) if saturate or low <= n <= high else None


def relation(fmt, a, b):
    """The relation of a comparison: "uno", "lt", "eq" or "gt"."""
    keys = []
    for bits in (a, b):
        k, neg, x = decode(fmt, bits)
        if k == NAN:
            return "uno"
        keys.append(value(neg, Fraction(2) ** 2000 if k == "inf" else x))
    return "eq" if keys[0] == keys[1] else "lt" if keys[0] < keys[1] else "gt"


def compare(fmt, predicate, a, b):
    """G_FCMP. A predicate is "true", "false", "ord", "uno", or "o" or "u" with a relation."""
    r = relation(fmt, a, b)
    if predicate in ("true", "false"):
        return predicate == "true"
    if predicate in ("ord", "uno"):
        return (r == "uno") == (predicate == "uno")
    held = {"eq": ("eq",), "ne": ("lt", "gt"), "lt": ("lt",), "le": ("lt", "eq"), "gt": ("gt",), "ge": ("gt", "eq")}[predicate[1:]]
    return r in held or r == "uno" and predicate[0] == "u"


def class_bit(fmt, a):
    """The bit number of llvm.is.fpclass, from 0 for a signaling NaN to 9 for positive infinity."""
    k, neg, x = decode(fmt, a)
    m = FORMATS[fmt][1]
    if k == NAN:
        return a >> m - 1 & 1
    kind = 0 if k == "inf" else 3 if not x else 1 if a >> m & (1 << FORMATS[fmt][0]) - 1 else 2
    return 2 + kind if neg else 9 - kind


FUNCTIONS = {f.__name__: f for f in (add, sub, mul, div, sqrt, fma, fmad, convert, from_int, to_int, compare, class_bit)}
