"""Concrete integer semantics for the untrusted executor.

Tests compare each operation with the Lean evaluator on random samples.
Poison propagates through every operand except the arm that a select skips.
"""
from functools import cache
import re

import fixed_point
import float_ops
import region_asserts
from mir import Invalid
import region_convert
from region_graph import DIVREM, PAIRS, TRAPS, check_operands, results as result_count
import region_pointer
from region_core.exec import POISON, Unsupported


def signed(x, w):
    return x - (1 << w) if x >> (w - 1) else x


def clamp(x, lo, hi):
    return min(max(x, lo), hi)


def truncated(a, b):
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


def leading(x, w):
    return w - x.bit_length()


def trailing(x, w):
    return w if not x else (x & -x).bit_length() - 1


def polynomial(a, b):
    """Multiply without carries."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        a, b = a << 1, b >> 1
    return result


PREDICATES = {
    "eq": lambda a, b, w: a == b, "ne": lambda a, b, w: a != b,
    "ult": lambda a, b, w: a < b, "ule": lambda a, b, w: a <= b,
    "ugt": lambda a, b, w: a > b, "uge": lambda a, b, w: a >= b,
    "slt": lambda a, b, w: signed(a, w) < signed(b, w), "sle": lambda a, b, w: signed(a, w) <= signed(b, w),
    "sgt": lambda a, b, w: signed(a, w) > signed(b, w), "sge": lambda a, b, w: signed(a, w) >= signed(b, w),
}


def binary(op, w, flags):
    """Return f(a, b) giving an unbounded integer, or None for poison."""
    m = (1 << w) - 1

    def s(x):
        return signed(x, w)
    if op in ("G_ADD", "G_SUB", "G_MUL"):
        f = {"G_ADD": lambda a, b: a + b, "G_SUB": lambda a, b: a - b, "G_MUL": lambda a, b: a * b}[op]
        nuw, nsw = "nuw" in flags, "nsw" in flags
        if not nuw and not nsw:
            return f

        def checked(a, b):
            if nuw and not 0 <= f(a, b) <= m:
                return None
            if nsw and not -(1 << (w-1)) <= f(s(a), s(b)) < 1 << (w-1):
                return None
            return f(a, b)
        return checked
    exact = "exact" in flags
    table = {
        "G_AND": lambda a, b: a & b, "G_XOR": lambda a, b: a ^ b,
        "G_OR": (lambda a, b: None if a & b else a | b) if "disjoint" in flags else (lambda a, b: a | b),
        "G_UMIN": min, "G_UMAX": max,
        "G_SMIN": lambda a, b: min(s(a), s(b)), "G_SMAX": lambda a, b: max(s(a), s(b)),
        "G_UMULH": lambda a, b: a * b >> w, "G_SMULH": lambda a, b: s(a) * s(b) >> w,
        "G_UADDSAT": lambda a, b: min(a + b, m), "G_USUBSAT": lambda a, b: max(a - b, 0),
        "G_SADDSAT": lambda a, b: clamp(s(a) + s(b), -(1 << (w-1)), (1 << (w-1)) - 1),
        "G_SSUBSAT": lambda a, b: clamp(s(a) - s(b), -(1 << (w-1)), (1 << (w-1)) - 1),
        "G_UDIV": lambda a, b: None if not b or exact and a % b else a // b,
        "G_UREM": lambda a, b: None if not b else a % b,
        "G_SDIV": lambda a, b: (None if not b or s(a) == -(1 << (w-1)) and s(b) == -1
                                or exact and s(a) % s(b) else truncated(s(a), s(b))),
        "G_SREM": lambda a, b: (None if not b or s(a) == -(1 << (w-1)) and s(b) == -1
                                else s(a) - truncated(s(a), s(b)) * s(b)),
        "G_UAVGFLOOR": lambda a, b: a + b >> 1, "G_UAVGCEIL": lambda a, b: a + b + 1 >> 1,
        "G_SAVGFLOOR": lambda a, b: s(a) + s(b) >> 1, "G_SAVGCEIL": lambda a, b: s(a) + s(b) + 1 >> 1,
        "G_ABDU": lambda a, b: abs(a - b), "G_ABDS": lambda a, b: abs(s(a) - s(b)),
        "G_CLMUL": polynomial, "G_CLMULH": lambda a, b: polynomial(a, b) >> w,
        "G_CLMULR": lambda a, b: polynomial(a, b) >> (w - 1),
    }
    return table.get(op)


def shift(op, w, flags):
    m = (1 << w) - 1
    exact, nuw, nsw = "exact" in flags, "nuw" in flags, "nsw" in flags

    def shl(a, n):
        if nuw and a << n > m or nsw and signed(a, w) << n != signed(a << n & m, w):
            return None
        return a << n
    table = {
        "G_SHL": shl,
        "G_LSHR": lambda a, n: None if exact and a & ((1 << n) - 1) else a >> n,
        "G_ASHR": lambda a, n: None if exact and a & ((1 << n) - 1) else signed(a, w) >> n,
        "G_USHLSAT": lambda a, n: min(a << n, m),
        "G_SSHLSAT": lambda a, n: clamp(signed(a, w) << n, -(1 << (w-1)), (1 << (w-1)) - 1),
    }
    return table.get(op)


def unary(op, w, out):
    return {
        "G_BSWAP": lambda a: int.from_bytes(a.to_bytes(w // 8, "little"), "big"),
        "G_BITREVERSE": lambda a: int(f"{a:0{w}b}"[::-1], 2),
        "G_ABS": lambda a: abs(signed(a, w)),
        "G_CTPOP": lambda a: a.bit_count(),
        "G_CTLZ": lambda a: leading(a, w), "G_CTTZ": lambda a: trailing(a, w),
        "G_CTLS": lambda a: leading(~a & (1 << w) - 1 if a >> (w-1) else a, w) - 1,
        "G_ORC_B": lambda a: sum(255 << k for k in range(0, w, 8) if a >> k & 255),
        "G_TRUNC_SSAT_S": lambda a: clamp(signed(a, w), -(1 << (out-1)), (1 << (out-1)) - 1),
        "G_TRUNC_SSAT_U": lambda a: clamp(signed(a, w), 0, (1 << out) - 1),
        "G_TRUNC_USAT_U": lambda a: min(a, (1 << out) - 1),
        "G_CTLZ_ZERO_POISON": lambda a: leading(a, w) if a else None,
        "G_CTTZ_ZERO_POISON": lambda a: trailing(a, w) if a else None,
    }.get(op)


def pair(op, w):
    """The two results of one operation. Both come from the same exact value.

    This is `Overflow.eval`, `Carry.eval` and `divRem` of the Lean model. A
    borrow input is subtracted. The carry input is unsigned for each operation.
    """
    m, signed_op = (1 << w) - 1, op[2] == "S"

    def read(x):
        return signed(x, w) if signed_op else x
    if op in DIVREM:
        def divide(a, b):
            x, y = read(a), read(b)
            if not y or signed_op and x == -(1 << (w - 1)) and y == -1:
                return None  # A trap. `traps` decides it before the values are used.
            q = truncated(x, y)
            return q & m, x - q * y & m
        return divide
    kind = op[3:6]

    def compute(a, b, c=0):
        x, y = read(a), read(b)
        exact = x + y + c if kind == "ADD" else x - y - c if kind == "SUB" else x * y
        low = exact & m
        return low, int(read(low) != exact)
    return compute


@cache
def function(op, flags, ins, outs):
    """Compile one operation to a Python function that returns a tuple."""
    if op == "not":
        return lambda a: (POISON if a == POISON else a ^ 1,)
    if len(outs) != result_count(op, outs) or any(not re.fullmatch("i[1-9][0-9]*", t) for t in (*ins, *outs)):
        raise Unsupported(op)
    if fixed_point.parse(op) and len(ins) == 3:
        # The program model has the rounding direction as an operand.
        w = int(outs[0][1:])
        if flags or ins != (outs[0], outs[0], "i1") or not fixed_point.legal(op, w):
            raise Unsupported(op)

        def rounded(*xs):
            y = None if POISON in xs else fixed_point.value(op, w, *xs)
            return (POISON if y is None else y,)
        return rounded
    if float_ops.known(op):
        f = float_ops.function(op, [int(t[1:]) for t in ins], int(outs[0][1:]))
        if f is None or flags:
            raise Unsupported(op)
        return lambda *xs: (POISON if POISON in xs else f(*xs),)
    try:
        check_operands(op, outs, ins)
    except Invalid as exc:
        raise Unsupported(str(exc)) from exc
    if op in PAIRS:
        if flags:
            raise Unsupported(op)
        both = pair(op, int(outs[0][1:]))

        def results(*xs):
            # A poison operand makes both results poison. The poison operands of a division that traps are in `traps`.
            return (None if POISON in xs else both(*xs)) or (POISON, POISON)
        return results
    widths = [int(t[1:]) for t in ins]
    out = int(outs[0][1:])
    m = (1 << out) - 1
    name, _, extra = op.partition(":")
    f = None
    if name == "G_UNMERGE_VALUES":
        # Equal parts, the least significant one first (`Expr.part`). A poison source makes each part poison.
        if flags:
            raise Unsupported(op)
        count = len(outs)
        return lambda a: (POISON,) * count if a == POISON else tuple(a >> (out * k) & m for k in range(count))
    if name == "G_SELECT":
        def select(c, a, b):
            return (POISON if c == POISON else a if c else b,)
        return select
    if name == "COPY":
        return lambda a: (a,)
    if name == "G_ICMP" and widths[0] == widths[1]:
        p, w = PREDICATES[extra], widths[0]
        if "samesign" in flags:
            f = lambda a, b: None if (a ^ b) >> (w-1) else int(p(a, b, w))  # noqa: E731
        else:
            f = lambda a, b: int(p(a, b, w))  # noqa: E731
    elif name in ("G_TRUNC", "G_ZEXT"):
        w = widths[0]
        if "nuw" in flags or "nsw" in flags:
            def f(a):
                if "nuw" in flags and a > m or "nsw" in flags and signed(a, w) != signed(a & m, out):
                    return None
                return a
        elif "nneg" in flags:
            f = lambda a: None if a >> (w-1) else a  # noqa: E731
        else:
            f = lambda a: a  # noqa: E731
    elif name == "G_SEXT":
        f = lambda a, w=widths[0]: signed(a, w)  # noqa: E731
    elif name == "G_SEXT_INREG":
        n = int(extra)
        f = lambda a: signed(a & ((1 << n) - 1), n)  # noqa: E731
    elif region_asserts.size(op):
        f = region_asserts.evaluate(op, out)
    elif name == "G_MERGE_VALUES":
        w = widths[0]
        f = lambda *xs: sum(x << (w * k) for k, x in enumerate(xs))  # noqa: E731
    elif name == "G_EXTRACT" and not flags:
        f = lambda a, at=int(extra): a >> at  # noqa: E731
    elif name == "G_INSERT" and not flags:
        def f(a, b, at=int(extra), field=(1 << widths[1]) - 1):
            return a & ~(field << at) | b << at
    elif name in ("G_BITCAST", "G_CONSTANT_FOLD_BARRIER") and not flags:
        f = lambda a: a  # noqa: E731
    elif name in ("G_FSHL", "G_FSHR"):
        w = out
        if name == "G_FSHL":
            f = lambda a, b, n: ((a << w | b) << n % w) >> w  # noqa: E731
        else:
            f = lambda a, b, n: (a << w | b) >> n % w  # noqa: E731
    elif name in ("G_ROTL", "G_ROTR"):
        w = out
        if name == "G_ROTL":
            f = lambda a, n: a << n % w | a >> (w - n % w)  # noqa: E731
        else:
            f = lambda a, n: a >> n % w | a << (w - n % w)  # noqa: E731
    elif fixed_point.exact(op):
        f = lambda a, b: fixed_point.value(op, out, a, b)  # noqa: E731
    elif name in ("G_UBFX", "G_SBFX"):
        w = out

        def f(a, lo, size):
            if not 0 < size <= w - lo:
                return None
            x = a >> lo & ((1 << size) - 1)
            return signed(x, size) if name == "G_SBFX" else x
    elif name in ("G_UCMP", "G_SCMP") and widths[0] == widths[1]:
        less, w = PREDICATES["ult" if name == "G_UCMP" else "slt"], widths[0]
        f = lambda a, b: less(b, a, w) - less(a, b, w)  # noqa: E731
    elif name in region_convert.KEYS:
        f = region_convert.function(name, out, widths[0])
    elif len(ins) == 1:
        f = unary(name, widths[0], out)
    elif len(ins) == 2:
        if g := shift(name, out, flags):
            f = lambda a, n: None if n >= out else g(a, n)  # noqa: E731
        else:
            f = binary(name, out, flags)
    if f is None:
        raise Unsupported(op)

    def apply(*xs):
        if POISON in xs:
            return (POISON,)
        y = f(*xs)
        return (POISON if y is None else y & m,)
    return apply


def traps(op, types, values):
    """Undefined behavior of a division: a zero or poison divisor, or signed overflow.

    This is `Expr.traps` of GMIR/Program.lean. A poison divisor can be zero, and
    a poison dividend can be the signed minimum.
    """
    if fixed_point.parse(op):
        return fixed_point.traps(op, int(types[0][1:]), *(None if v == POISON else v for v in values))
    if op not in TRAPS:
        return False
    (a, b), w = values, int(types[1][1:])
    return b in (POISON, 0) or op[2] == "S" and b == (1 << w) - 1 and a in (POISON, 1 << (w - 1))


def limit(op, outs):
    """The operand that has a limit, and the limit. A shift by the width of the value or more is poison."""
    return (1, int(outs[0][1:])) if op in ("G_SHL", "G_LSHR", "G_ASHR") and re.fullmatch("i[1-9][0-9]*", outs[0]) else None


class Semantics:
    function = staticmethod(function)
    limit = staticmethod(limit)
    place = staticmethod(region_pointer.place)
    corners = staticmethod(float_ops.corners)
    traps = staticmethod(traps)
