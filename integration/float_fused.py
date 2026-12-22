"""G_FMA, G_FMAD and the eight minimum and maximum operations: names, values and the rule for a NaN operand.

region_float.py imports the operations and makes the sites. This module has the part that needs only a format, so
it imports no other module. The definitions are those of GMIR/FPFused.lean and GMIR/FPExtreme.lean. The results are
untrusted: tests and searches use them, a proof never does.

The sources of the pin do not agree about G_FMINNUM and G_FMAXNUM. `zeros` and `signaling` of the environment are
the two open points, as in `GMIR.FPEnv`. A claim must hold for each value of the two.
"""

# The name in `GMIR.FPFused` and in `GMIR.FPExtreme`.
FUSED = {"G_FMA": "fma", "G_FMAD": "fmad"}
EXTREMA = {"G_FMINNUM": "minnum", "G_FMAXNUM": "maxnum", "G_FMINNUM_IEEE": "minnum_ieee",
           "G_FMAXNUM_IEEE": "maxnum_ieee", "G_FMINIMUM": "minimum", "G_FMAXIMUM": "maximum",
           "G_FMINIMUMNUM": "minimumnum", "G_FMAXIMUMNUM": "maximumnum"}
OPCODES = {name: key for key, name in {**FUSED, **EXTREMA}.items()}
# LangRef.md: "`llvm.minnum` can be refined into `llvm.minimumnum`".
WIDER = {"minimumnum": "minnum", "maximumnum": "maxnum"}
NUMBER, PROPAGATE, IEEE, EITHER = "number", "propagate", "ieee", "num"


def fused_coins(f, kind):
    """`GMIR.FPFused.coins`. G_FMAD has the choices of two operations."""
    return 2 * f.coins if kind == "fmad" else f.coins


def extreme_coins(f):
    """`GMIR.FPExtreme.coins`."""
    return f.coins + 1


def fused(f, x, y, z, rounded):
    """`GMIR.FPFormat.fused` for three patterns that are not NaNs, from exact fractions. None is an invalid operation."""
    top, product = f.top << f.frac, f.sign(x) ^ f.sign(y)
    size = [v & ~f.signbit for v in (x, y, z)]
    if top in size[:2]:
        if 0 in size[:2] or size[2] == top and f.sign(z) != product:
            return None
        return product << (f.width - 1) | top
    if size[2] == top:
        return z
    total = f.value(x) * f.value(y) + f.value(z)
    # An exact zero from different signs is +0.
    return rounded(f, total, int(total < 0) if total or product != f.sign(z) else product)


def rule(op):
    """`GMIR.FPExtreme.rule`: the treatment of a NaN."""
    if op.endswith("_ieee"):
        return IEEE
    return {"minnum": EITHER, "maxnum": EITHER, "minimum": PROPAGATE, "maximum": PROPAGATE}.get(op, NUMBER)


def is_max(op):
    return op.startswith("max")


def pick(f, maximum, x, y):
    """`GMIR.FPFormat.pick`: the lesser or the greater one of two patterns that are not NaNs. -0 is below +0."""
    a, b = ((-1 - (v & ~f.signbit) if f.sign(v) else v) for v in (x, y))
    return (y if a <= b else x) if maximum else (x if a <= b else y)
