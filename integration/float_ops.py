"""The deterministic floating-point operations of the program model: G_FCMP, G_IS_FPCLASS and G_FCOPYSIGN.

region_float.py writes these keys, after it has read the formats and the environment:

    G_FCMP:PREDICATE     `Expr.fcmp` on two values of i16, i32 or i64
    G_IS_FPCLASS:MASK    `Expr.fpClass`
    G_FCOPYSIGN          `Expr.copySign`

A width selects the format `f16`, `f32` or `f64` here. region_float.py writes a `bf16` operand of the first two as
the upper half of an i32 value (`class_bfloat` and `units_bfloat` in GMIR/FPCompare.lean). The graph reader never
makes these keys, so an operation that region_float.py did not read has no meaning.

This module imports no other module. region_program.py uses `shape` and `lean`, region_semantics.py uses
`function` and region-core uses `corners`.
"""
import re

# The position is the number of the predicate in `FPBits.predicates`: EQ 1, GT 2, LT 4, UNORDERED 8.
PREDICATES = ("false", "oeq", "ogt", "oge", "olt", "ole", "one", "ord", "uno", "ueq", "ugt", "uge", "ult", "ule",
              "une", "true")
FRACTION = {16: 10, 32: 23, 64: 52}
KEY = re.compile(r"G_FCMP:(?:" + "|".join(PREDICATES) + r")|G_IS_FPCLASS:(?:0|[1-9][0-9]{0,3})|G_FCOPYSIGN")


def known(key):
    """The key is an operation of this module."""
    return bool(KEY.fullmatch(key)) and not (key.startswith("G_IS_FPCLASS:") and int(key[13:]) > 1023)


def shape(key, out, widths):
    """The operand widths are correct for the result width."""
    if not known(key) or any(w not in FRACTION for w in widths):
        return False
    if key == "G_FCOPYSIGN":
        return len(widths) == 2 and widths[0] == out
    return out == 1 and len(widths) == (2 if key.startswith("G_FCMP:") else 1) and len(set(widths)) == 1


def lean(key, texts):
    if key == "G_FCOPYSIGN":
        return ".copySign " + " ".join(texts)
    op, _, extra = key.partition(":")
    if op == "G_FCMP":
        return f".fcmp {PREDICATES.index(extra)} {' '.join(texts)}"
    return f".fpClass {int(extra)} {texts[0]}"


# Execution. The results are untrusted: tests and searches use them, a proof never does.


def class_bit(x, w):
    """`FPBits.classBit`."""
    f, negative, m = FRACTION[w], x >> (w - 1), x & ((1 << (w - 1)) - 1)
    top = ((1 << (w - 1 - f)) - 1) << f
    if m > top:
        return 2 if m >> (f - 1) & 1 else 1
    if m == top:
        return 4 if negative else 512
    if not m:
        return 32 if negative else 64
    if m < 1 << f:
        return 16 if negative else 128
    return 8 if negative else 256


def order_bit(x, y, w):
    """`FPBits.orderBit`."""
    if class_bit(x, w) <= 2 or class_bit(y, w) <= 2:
        return 8
    a, b = (-(z & ((1 << (w - 1)) - 1)) if z >> (w - 1) else z for z in (x, y))
    return 1 if a == b else 4 if a < b else 2


def function(key, widths, out):
    """The Python function of the operation on patterns, or None."""
    if not shape(key, out, widths):
        return None
    op, _, extra = key.partition(":")
    w = widths[0]
    if op == "G_FCMP":
        p = PREDICATES.index(extra)
        return lambda x, y: int(order_bit(x, y, w) & p != 0)
    if op == "G_IS_FPCLASS":
        mask = int(extra)
        return lambda x: int(class_bit(x, w) & mask != 0)
    sign, v = 1 << (w - 1), widths[1]
    return lambda x, y: x & (sign - 1) | (sign if y >> (v - 1) else 0)


def boundary(w, f):
    """One pattern or more of each class, and 1 and -1."""
    sign, top = 1 << (w - 1), ((1 << (w - 1 - f)) - 1) << f
    one = top >> 1 & ~((1 << f) - 1)
    magnitudes = (0, 1, (1 << f) - 1, 1 << f, one, top - 1, top, top | 1, top | 1 << (f - 1))
    return [m | s for m in magnitudes for s in (0, sign)]


def corners(key, types):
    """Patterns that show a difference between two operations. An i32 value can also have a `bf16` value."""
    if not known(key):
        return []
    found = []
    for w in sorted({int(t[1:]) for t in types if re.fullmatch("i(16|32|64)", t)}):
        found += boundary(w, FRACTION[w])
        if w == 32:
            found += boundary(16, 7)
    return found
