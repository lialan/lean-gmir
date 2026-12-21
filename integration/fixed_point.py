"""The eight generic fixed-point operations. GMIR/FixedPoint.lean owns their meaning.

The key of an operation is `NAME:SCALE`, for example `G_SMULFIX:2`. In a program it has a third
operand: the rounding direction of this execution, a value of width 1 (1 is up). `NAME:SCALE:edge`
is the second reading of a result that fits on one side only (`edge` in GMIR/FixedPoint.lean).

A multiplication with the scale zero is exact, so its direction does not count
(`FixOp.value_scale_zero`) and the deterministic model accepts it. Each other form is a
nondeterministic value. `region_choice.py` imports it with a choice site for the direction.
"""
from functools import cache
import re

NAMES = tuple(f"G_{sign}{op}FIX{sat}" for sat in ("", "SAT") for op in ("MUL", "DIV") for sign in "SU")
SCALE = "0|[1-9][0-9]{0,2}"
KEY = re.compile(rf"G_([SU])(MUL|DIV)FIX(SAT)?:({SCALE})(:edge)?")


@cache
def parse(key):
    """(signed, division, saturating, scale, edge), or None for another operation."""
    m = KEY.fullmatch(key)
    return (m[1] == "S", m[2] == "DIV", bool(m[3]), int(m[4]), bool(m[5])) if m else None


def exact(key):
    """The operation has one result for each input: a multiplication with the scale zero."""
    form = parse(key)
    return form is not None and not form[1] and form[3] == 0


def written(key, args):
    """The operands in the rewrite syntax. An exact product has no direction there: `mir.parse_side` adds it."""
    return args[:2] if exact(key) else args


def legal(key, w):
    """`FixOp.scaleOK`: the limits of the IR verifier. MachineVerifier.cpp has none."""
    signed, _, _, scale, _ = parse(key)
    return scale < w if signed else scale <= w


def lean(key, args):
    signed, div, sat, scale, edge = parse(key)
    flags = ", ".join(str(x).lower() for x in (signed, div, sat))
    return f".fix ⟨{flags}⟩ {scale} {str(edge).lower()} {' '.join(args)}"


def number(x, w, signed):
    return x - (1 << w) if signed and x >> (w - 1) else x


def value(key, w, a, b, up=0):
    """`FixOp.value` on defined operands, as a number below `2^w`. None is poison."""
    signed, div, sat, scale, edge = parse(key)
    x, y = number(a, w, signed), number(b, w, signed)
    n, d = (x << scale, y) if div else (x * y, 1 << scale)
    if d == 0:
        return None
    low, high = (-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed else (0, (1 << w) - 1)
    floor, ceiling = n // d, -(-n // d)
    result, other = (ceiling, floor) if up else (floor, ceiling)
    if sat:
        result = min(max(result, low), high)
    elif not low <= result <= high:
        if not (edge and low <= other <= high):
            return None
        result = other
    return result % (1 << w)


def traps(key, divisor):
    """`Expr.traps`: a zero divisor is undefined behavior, also with saturation. None is a poison divisor."""
    form = parse(key)
    return form is not None and form[1] and divisor in (None, 0)
