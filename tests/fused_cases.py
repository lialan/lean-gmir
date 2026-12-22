"""MIR pairs for 29B10 to 29B13. The expected results come from GenericOpcodes.td and LangRef.md, before any run.

Each case is name -> (old body, new body, expected, witness). `expected` is True if the new side refines the old
side for each target, False if it does so for no target, and None if the sources of the pin give no answer: the
result depends on the reading of G_FMINNUM or G_FMAXNUM (GMIR/FPExtreme.lean). `witness` has the operands that
separate the two sides. tests/RegionFused.lean has a claim of the same kind for each case.
"""
from float_fused import EXTREMA, is_max, rule

QUIET, SIGNALING, ONE, TWO = 0x7FC00000, 0x7F800001, 0x3F800000, 0x40000000
MINUS_ZERO = 0x80000000
# 29B10: 1 + 2^-23, 1 - 2^-23 and -1. The separate result is +0, and the fused one is -2^-46.
FUSION = (0x3F800001, 0x3F7FFFFE, 0xBF800000)
FUSION64 = (0x3FF0000000000001, 0x3FEFFFFFFFFFFFFE, 0xBFF0000000000000)
FUSED_RESULT, EXACT = 0xA8800000, (0x40000000, 0x40400000, 0x40800000)


def function(*code, args=3, out=("%4",), ty="f32"):
    """`%0`, `%1` and `%2` are the arguments, and `out` the results. All have the type `ty`."""
    place = (lambda k: f"$vgpr{k}") if ty == "f32" else (lambda k: f"$vgpr{2 * k}_vgpr{2 * k + 1}")
    return [*(f"%{k}:_({ty}) = COPY {place(k)}" for k in range(args)), *code,
            *(f"{place(k)} = COPY {r}({ty})" for k, r in enumerate(out))]


def fused(op, ty="f32", to="%4"):
    return f"{to}:_({ty}) = {op} %0, %1, %2"


def mul_add(ty="f32"):
    return [f"%3:_({ty}) = G_FMUL %0, %1", f"%4:_({ty}) = G_FADD %3, %2"]


def constants(*values):
    """The constants `%0`, `%1` and so on, as the patterns `values`."""
    return [f"%{k}:_(f32) = G_FCONSTANT float f0x{v:08X}" for k, v in enumerate(values)]


def folded(op, *values):
    """`op` on constants. The function has no argument."""
    return function(*constants(*values), f"%4:_(f32) = {op} {', '.join(f'%{k}' for k in range(len(values)))}", args=0)


def value(x):
    return function(*constants(x), args=0, out=("%0",))


MUL = "%3:_(f32) = G_FMUL %0, %1"
SAME = function(args=1, out=("%0",))
BOTH = ("%3", "%4")


def with_one(op, zero):
    """`%0 * 1 + zero`."""
    return function(f"%1:_(f32) = G_FCONSTANT float f0x{ONE:08X}", f"%2:_(f32) = G_FCONSTANT float f0x{zero:08X}",
                    fused(op), args=1)


FUSION_CASES = {
    # 29B10.
    "fuse_to_fma": (function(*mul_add()), function(fused("G_FMA")), False, FUSION),
    "fuse_to_fma_f64": (function(*mul_add("f64"), ty="f64"), function(fused("G_FMA", "f64"), ty="f64"), False, FUSION64),
    "split_fma": (function(fused("G_FMA")), function(*mul_add()), False, FUSION),
    # 29B11.
    "fuse_to_fmad": (function(*mul_add()), function(fused("G_FMAD")), True, None),
    "fuse_to_fmad_f64": (function(*mul_add("f64"), ty="f64"), function(fused("G_FMAD", "f64"), ty="f64"), True, None),
    "split_fmad": (function(fused("G_FMAD")), function(*mul_add()), True, None),
    "fmad_to_fma": (function(fused("G_FMAD")), function(fused("G_FMA")), False, FUSION),
    "fma_to_fmad": (function(fused("G_FMA")), function(fused("G_FMAD")), False, FUSION),
    "exact_fma_to_fmad": (folded("G_FMA", *EXACT), folded("G_FMAD", *EXACT), True, None),
    "exact_fmad_to_fma": (folded("G_FMAD", *EXACT), folded("G_FMA", *EXACT), True, None),
    "fold_fma": (folded("G_FMA", *FUSION), value(FUSED_RESULT), True, None),
    "fold_fmad": (folded("G_FMAD", *FUSION), value(0), True, None),
    # CombinerHelper::matchConstantFoldFMA uses APFloat::fusedMultiplyAdd for the two opcodes.
    "fold_fmad_fused": (folded("G_FMAD", *FUSION), value(FUSED_RESULT), False, ()),
    "fma_one_neg_zero": (with_one("G_FMA", MINUS_ZERO), SAME, True, None),
    "fmad_one_neg_zero": (with_one("G_FMAD", MINUS_ZERO), SAME, True, None),
    "fma_one_zero": (with_one("G_FMA", 0), SAME, False, (MINUS_ZERO,)),
    # 29B13. The product is the first result, so it is a second use.
    "shared_split": (function(MUL, fused("G_FMAD"), out=BOTH), function(*mul_add(), out=BOTH), True, None),
    # The product and the sum come from one execution. With two, one can be quiet and the other signaling.
    "shared_fuse_fmad": (function(*mul_add(), out=BOTH), function(MUL, fused("G_FMAD"), out=BOTH), False,
                         (SIGNALING, ONE, ONE)),
    "shared_fuse_fma": (function(*mul_add(), out=BOTH), function(MUL, fused("G_FMA"), out=BOTH), False, FUSION),
    # The sum is correct for these operands, and the product is lost.
    "shared_drop": (function(*mul_add(), out=BOTH), function(fused("G_FMAD"), out=("%4", "%4")), False, EXACT),
}


def pair(old, new):
    def one(op):
        return function(f"%4:_(f32) = {op} %0, %1", args=2)
    return one(old), one(new)


def replaced(old, new):
    """(expected, witness) if the opcode `new` takes the place of `old`."""
    a, b = rule(EXTREMA[old]), rule(EXTREMA[new])
    if is_max(EXTREMA[old]) != is_max(EXTREMA[new]):
        return False, (ONE, TWO)
    if a == "num":
        return {"number": (True, None), "ieee": (None, (SIGNALING, ONE)), "propagate": (False, (QUIET, ONE))}[b]
    if a == "number":
        return {"num": (None, (0, MINUS_ZERO)), "ieee": (False, (SIGNALING, ONE)), "propagate": (False, (QUIET, ONE))}[b]
    if a == "ieee":
        return False, (QUIET, ONE) if b == "propagate" else (SIGNALING, ONE)
    return False, (QUIET, ONE)


def extrema():
    """29B12."""
    for old, a in EXTREMA.items():
        for new, b in EXTREMA.items():
            if old != new:
                yield f"{a}_to_{b}", (*pair(old, new), *replaced(old, new))
        kind = rule(a)
        self_case = (function(f"%4:_(f32) = {old} %0, %0", args=1), SAME)
        yield f"self_{a}", (*self_case, *((False, (SIGNALING,)) if kind == "ieee" else (True, None)))
        # -0 is less than +0. The first operand is the wrong one.
        right, wrong = (0, MINUS_ZERO) if is_max(a) else (MINUS_ZERO, 0)
        zeros = folded(old, wrong, right)
        yield f"zeros_{a}", (zeros, value(right), True, None)
        yield f"zeros_wrong_{a}", (zeros, value(wrong), None if kind == "num" else False, ())
        # One NaN, in the second and in the first position.
        yield f"quiet_{a}", (folded(old, ONE, QUIET), value(QUIET if kind == "propagate" else ONE), True, None)
        signaling = folded(old, SIGNALING, ONE)
        yield f"signaling_number_{a}", (signaling, value(ONE), kind in ("num", "number"), () if kind in ("ieee", "propagate") else None)
        yield f"signaling_nan_{a}", (signaling, value(QUIET), {"num": None, "number": False}.get(kind, True), ())


EXTREME_CASES = dict(extrema())
CASES = {**FUSION_CASES, **EXTREME_CASES}
