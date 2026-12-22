"""Shifts, rotations and funnel shifts. The last operand is an amount of any width."""
from family import Family, Operation, amount, clamp, node, signed


def restored(back):
    """The opposite shift gives the operand again."""
    return lambda x: node("G_ICMP:eq", 1, x.a, node(back, x.w, x.value, x.b))


def below_width(f):
    """`f(a, n, w, flags)`, or poison if the amount is the width or more."""
    def run(shape):
        w, flags = shape.outs[0], shape.flags
        return lambda a, n: None if n >= w else f(a, n, w, flags)
    return run


def left(a, n, w, flags):
    if "nuw" in flags and a << n >= 1 << w or "nsw" in flags and signed(a, w) << n != signed(a << n & (1 << w) - 1, w):
        return None
    return a << n


def right(read):
    def f(a, n, w, flags):
        return None if "exact" in flags and a & ((1 << n) - 1) else read(a, w) >> n
    return f


def shift(name, lean, f, flags=None):
    return Operation(name, 2, amount(1), lean, below_width(f), True, flags=flags,
                     # The search needs a limit only for the three plain shifts.
                     limit=1 if flags else None)


def modular(name, operands, lean, f):
    """The amount counts modulo the width. `f(operands.., n, w)`."""
    def run(shape):
        w = shape.outs[0]
        return lambda *xs: f(*xs[:-1], xs[-1] % w, w)
    return Operation(name, operands, amount(1), lean, run, True)


FAMILY = Family(
    name="shifts",
    operations=(
        shift("G_SHL", ".shl {0} {1}", left, dict(nuw=restored("G_LSHR"), nsw=restored("G_ASHR"))),
        shift("G_LSHR", ".lshr {0} {1}", right(lambda a, w: a), dict(exact=restored("G_SHL"))),
        shift("G_ASHR", ".ashr {0} {1}", right(signed), dict(exact=restored("G_SHL"))),
        shift("G_USHLSAT", ".shlSat false {0} {1}", lambda a, n, w, flags: min(a << n, (1 << w) - 1)),
        shift("G_SSHLSAT", ".shlSat true {0} {1}",
              lambda a, n, w, flags: clamp(signed(a, w) << n, -(1 << (w - 1)), (1 << (w - 1)) - 1)),
        modular("G_ROTL", 2, ".rotateBy true {0} {1}", lambda a, n, w: a << n | a >> (w - n)),
        modular("G_ROTR", 2, ".rotateBy false {0} {1}", lambda a, n, w: a >> n | a << (w - n)),
        modular("G_FSHL", 3, ".funnelShift true {0} {1} {2}", lambda a, b, n, w: ((a << w | b) << n) >> w),
        modular("G_FSHR", 3, ".funnelShift false {0} {1} {2}", lambda a, b, n, w: (a << w | b) >> n),
    ),
    tests=("test_shifts", "tests/RegionShifts.lean"),
    document="docs/families/shifts.md",
    lemmas=("GMIR/Shifts.lean", "GMIR/BitShift.lean", "GMIR/Flags.lean"),
)
