"""Counts of bits. The result can have any width that holds the largest count."""
from family import Family, Operation


def leading(x, w):
    return w - x.bit_length()


def trailing(x, w):
    return w if not x else (x & -x).bit_length() - 1


def sign(x, w):
    """The number of bits below the sign bit that are equal to it."""
    return leading(~x & (1 << w) - 1 if x >> (w - 1) else x, w) - 1


def scan_bits(trailing):
    """First set bit in scan order, or the input width if no bit is set."""
    def transfer(logic, w, args):
        (defined, bits), = args
        ordered = bits if trailing else bits[::-1]
        result = logic.lit(w, len(bits))
        for i in reversed(range(len(bits))):
            result = logic.mux(ordered[i], logic.lit(w, i), result)
        return defined, result[1]
    return transfer


def count(name, lean, f, stable=True, defined=True, largest=0, diagram=None):
    """`largest`: the largest count of a defined input is the width plus this number. LLVM does not say what a count that
    does not fit gives, and `Expr.count` would truncate it. So a result type that is too narrow is unsupported."""
    return Operation(name, 1, lambda outs, ins, extra: True, f".count .{lean} {{0}}",
                     lambda shape: lambda a, w=shape.ins[0]: f(a, w), stable, defined=defined, diagram=diagram,
                     limits=lambda outs, ins, extra, args: ins[0] + largest < 1 << outs[0])


FAMILY = Family(
    name="counts",
    operations=(
        count("G_CTPOP", "population", lambda a, w: a.bit_count()),
        count("G_CTLZ", "leading", leading, diagram=scan_bits(False)),
        count("G_CTTZ", "trailing", trailing, diagram=scan_bits(True)),
        count("G_CTLS", "sign", sign, stable=False, largest=-1),
        # A zero operand gives poison.
        count("G_CTLZ_ZERO_POISON", "leadingNZ", lambda a, w: leading(a, w) if a else None, stable=False, defined=False,
              largest=-1),
        count("G_CTTZ_ZERO_POISON", "trailingNZ", lambda a, w: trailing(a, w) if a else None, stable=False, defined=False,
              largest=-1),
    ),
    tests=("test_region_alignment",),
    document="docs/families/counts.md",
    lemmas=("GMIR/CountRules.lean",),
)
