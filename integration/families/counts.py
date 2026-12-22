"""Counts of bits. The result can have any width."""
from family import Family, Operation


def leading(x, w):
    return w - x.bit_length()


def trailing(x, w):
    return w if not x else (x & -x).bit_length() - 1


def sign(x, w):
    """The number of bits below the sign bit that are equal to it."""
    return leading(~x & (1 << w) - 1 if x >> (w - 1) else x, w) - 1


def count(name, lean, f, stable=True, defined=True):
    return Operation(name, 1, lambda outs, ins, extra: True, f".count .{lean} {{0}}",
                     lambda shape: lambda a, w=shape.ins[0]: f(a, w), stable, defined=defined)


FAMILY = Family(
    name="counts",
    operations=(
        count("G_CTPOP", "population", lambda a, w: a.bit_count()),
        count("G_CTLZ", "leading", leading),
        count("G_CTTZ", "trailing", trailing),
        count("G_CTLS", "sign", sign, stable=False),
        # A zero operand gives poison.
        count("G_CTLZ_ZERO_POISON", "leadingNZ", lambda a, w: leading(a, w) if a else None, stable=False, defined=False),
        count("G_CTTZ_ZERO_POISON", "trailingNZ", lambda a, w: trailing(a, w) if a else None, stable=False, defined=False),
    ),
    tests=("test_region_alignment",),
    document="docs/families/counts.md",
    lemmas=("GMIR/CountRules.lean",),
)
