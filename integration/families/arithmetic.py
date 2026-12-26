"""Integer arithmetic with one result of the operand type: sums, products, minimum, maximum, saturation and averages."""
from families import _selected, _special
from family import Family, Operation, Strategy, clamp, node, same, signed


def no_overflow(sign):
    """The overflow bit of the operation with two results is 0."""
    def condition(x):
        both = ("node", f"G_{sign}{x.op[2:]}O", [x.w, 1], 1, x.args)
        return node("G_ICMP:eq", 1, both, ("lit", 1, "0"))
    return condition


def wrapping(f):
    """The value modulo 2^w. `nuw` and `nsw` make it poison if the exact value does not fit."""
    def run(shape):
        w, nuw, nsw = shape.outs[0], "nuw" in shape.flags, "nsw" in shape.flags

        def checked(a, b):
            if nuw and not 0 <= f(a, b) < 1 << w:
                return None
            if nsw and not -(1 << (w - 1)) <= f(signed(a, w), signed(b, w)) < 1 << (w - 1):
                return None
            return f(a, b)
        return checked
    return run


def unsigned(f):
    """`f(a, b, w)` on the unsigned values."""
    return lambda shape: lambda a, b, w=shape.outs[0]: f(a, b, w)


def two(f):
    """`f(a, b, w)` on the signed values."""
    return lambda shape: lambda a, b, w=shape.outs[0]: f(signed(a, w), signed(b, w), w)


def fits(x, w):
    return clamp(x, -(1 << (w - 1)), (1 << (w - 1)) - 1)


def masked_bits(value, mask, deposit):
    """Visit the lowest remaining mask bit, with packed bit positions 1, 2, 4, ..."""
    result, packed = 0, 1
    while mask:
        bit = mask & -mask
        if value & (packed if deposit else bit):
            result |= bit if deposit else packed
        packed <<= 1
        mask ^= bit
    return result


def polynomial(a, b):
    """Multiply without carries."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        a, b = a << 1, b >> 1
    return result


def binary(name, lean, run, stable=True, flags=None):
    return Operation(name, 2, same, f".bin .{lean} {{0}} {{1}}", run, stable, flags=flags, defined=True)


WRAP = dict(nuw=no_overflow("U"), nsw=no_overflow("S"))

FAMILY = Family(
    name="arithmetic",
    operations=(
        binary("G_ADD", "add", wrapping(lambda a, b: a + b), flags=WRAP),
        binary("G_SUB", "sub", wrapping(lambda a, b: a - b), flags=WRAP),
        binary("G_MUL", "mul", wrapping(lambda a, b: a * b), flags=WRAP),
        binary("G_UMULH", "umulh", unsigned(lambda a, b, w: a * b >> w)),
        binary("G_SMULH", "smulh", two(lambda a, b, w: a * b >> w)),
        binary("G_UMIN", "umin", unsigned(lambda a, b, w: min(a, b))),
        binary("G_UMAX", "umax", unsigned(lambda a, b, w: max(a, b))),
        binary("G_SMIN", "smin", two(lambda a, b, w: min(a, b))),
        binary("G_SMAX", "smax", two(lambda a, b, w: max(a, b))),
        binary("G_UADDSAT", "uaddsat", unsigned(lambda a, b, w: min(a + b, (1 << w) - 1))),
        binary("G_USUBSAT", "usubsat", unsigned(lambda a, b, w: max(a - b, 0))),
        binary("G_SADDSAT", "saddsat", two(lambda a, b, w: fits(a + b, w))),
        binary("G_SSUBSAT", "ssubsat", two(lambda a, b, w: fits(a - b, w))),
        binary("G_UAVGFLOOR", "uavgfloor", unsigned(lambda a, b, w: a + b >> 1), stable=False),
        binary("G_UAVGCEIL", "uavgceil", unsigned(lambda a, b, w: a + b + 1 >> 1), stable=False),
        binary("G_SAVGFLOOR", "savgfloor", two(lambda a, b, w: a + b >> 1), stable=False),
        binary("G_SAVGCEIL", "savgceil", two(lambda a, b, w: a + b + 1 >> 1), stable=False),
        binary("G_ABDU", "abdu", unsigned(lambda a, b, w: abs(a - b)), stable=False),
        binary("G_ABDS", "abds", two(lambda a, b, w: abs(a - b)), stable=False),
        binary("G_PEXT", "pext", unsigned(lambda a, b, w: masked_bits(a, b, False)), stable=False),
        binary("G_PDEP", "pdep", unsigned(lambda a, b, w: masked_bits(a, b, True)), stable=False),
        binary("G_CLMUL", "clmul", unsigned(lambda a, b, w: polynomial(a, b)), stable=False),
        binary("G_CLMULH", "clmulh", unsigned(lambda a, b, w: polynomial(a, b) >> w), stable=False),
        binary("G_CLMULR", "clmulr", unsigned(lambda a, b, w: polynomial(a, b) >> (w - 1)), stable=False),
        Operation("G_ABS", 1, same, ".abs {0}", lambda shape: lambda a, w=shape.ins[0]: abs(signed(a, w)), True,
                  defined=True),
    ),
    # The strategy also proves statements with the saturating truncations, the three-way comparisons and G_CTLS.
    strategies=(Strategy("special", 45, _special.candidate, _special.theorem),),
    tests=("test_selected", "test_flags", "test_region_alignment", "test_special_folds", "tests/RegionFlags.lean"),
    document="docs/families/arithmetic.md",
    lemmas=("GMIR/Machine/Selected.lean", "GMIR/Integer.lean", "GMIR/Flags.lean", "GMIR/Folds.lean", "GMIR/SpecialFolds.lean"),
)
