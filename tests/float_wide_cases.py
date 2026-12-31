"""MIR pairs for 29B10 to 29B13: G_FMA, G_FMAD, the minimum and maximum operations, and products with two uses.

The expected verdicts come from tests/data/float-ledger.json, GenericOpcodes.td and LangRef.md, before any run. `build` has the form of
`float_cases.CASES`: a name maps to (IDs of the ledger, old body, new body, expected). `expected` is PROVED, REFUTED, the start of
the reason for "no verdict", or None for a name in OPEN. Constants are bit patterns, so no case depends on the text form of a
number.
"""
from float_arith_cases import INF, MINUS_ONE, MINUS_ZERO, NAN, ONE, QUIET, SNAN, ZERO, const, folded, one, pair
from float_cases import FRACTION, PROVED, REFUTED, WIDTH, live, narrow, whole

TWO, THREE, FOUR, TEN = 0x40000000, 0x40400000, 0x40800000, 0x41200000
# The opcode -> (it is a maximum, the treatment of a NaN). GenericOpcodes.td, lines 906 to 991, and LangRef.md.
#   num        one quiet NaN gives the number. A signaling NaN is the open point `minnum-snan`, and two zeros are `minnum-zero`
#   ieee       one quiet NaN gives the number, and a signaling NaN gives a quiet NaN
#   propagate  each NaN gives a NaN
#   number     one NaN gives the number, also a signaling one
EXTREMA = {"G_FMINNUM": (False, "num"), "G_FMAXNUM": (True, "num"), "G_FMINNUM_IEEE": (False, "ieee"), "G_FMAXNUM_IEEE": (True, "ieee"),
           "G_FMINIMUM": (False, "propagate"), "G_FMAXIMUM": (True, "propagate"), "G_FMINIMUMNUM": (False, "number"),
           "G_FMAXIMUMNUM": (True, "number")}
# 29B10: 1 + 2^-23, 1 - 2^-23 and -1. The separate result is +0, and the fused one is -2^-46.
FUSION, FUSED = (0x3F800001, 0x3F7FFFFE, 0xBF800000), 0xA8800000
# The open point `bf16-fused` of tests/data/float-forms.json: one rounding, and the two roundings through f32.
BF16_OPEN, BF16_ONCE, BF16_TWICE = (0x3F88, 0x3F88, 0x2180), 0x3F91, 0x3F90
PLACES = {"f32": ("$vgpr0", "$vgpr1", "$vgpr2"), "f64": ("$vgpr0_vgpr1", "$vgpr2_vgpr3", "$vgpr4_vgpr5")}


def short(op):
    return op[2:].lower()


def triple(ty, *code, results=("%4",)):
    """A function of the values `%0`, `%1` and `%2` of type `ty`."""
    if WIDTH[ty] == 16:
        head = [x for k in range(3) for x in (f"%{20 + k}:_(i32) = COPY $vgpr{k}", f"%{k}:_({ty}) = G_TRUNC %{20 + k}(i32)")]
        return [*head, *code, *(f"%{30 + k}:_(i32) = G_ZEXT {r}({ty})" for k, r in enumerate(results)),
                *(f"$vgpr{k} = COPY %{30 + k}(i32)" for k in range(len(results)))]
    return [*(f"%{k}:_({ty}) = COPY {p}" for k, p in enumerate(PLACES[ty])), *code,
            *(f"{PLACES[ty][k]} = COPY {r}({ty})" for k, r in enumerate(results))]


def product(ty="f32", to="%3"):
    return f"{to}:_({ty}) = G_FMUL %0, %1"


def total(ty="f32", of="%3"):
    return f"%4:_({ty}) = G_FADD {of}, %2"


def three(op, ty="f32", args="%0, %1, %2"):
    return f"%4:_({ty}) = {op} {args}"


def forms(ty="f32"):
    """The three forms of 29B11 as functions."""
    return dict(separate=triple(ty, product(ty), total(ty)), fma=triple(ty, three("G_FMA", ty)), fmad=triple(ty, three("G_FMAD", ty)))


def folded_forms(bits, ty="f32"):
    """The three forms on constants."""
    code = [const(f"%{k}", v, ty) for k, v in enumerate(bits)]

    def end(r):
        if WIDTH[ty] == 16:
            return [f"%30:_(i32) = G_ZEXT {r}({ty})", "$vgpr0 = COPY %30(i32)"]
        return [f"{PLACES[ty][0]} = COPY {r}({ty})"]
    return dict(separate=[*code, product(ty), total(ty), *end("%4")], fma=[*code, three("G_FMA", ty), *end("%4")],
                fmad=[*code, three("G_FMAD", ty), *end("%4")])


def fusion(ty):
    """The operands of 29B10 in another format: 1 + u, 1 - u and -1, and the result -u * u of G_FMA. In f16 it is subnormal."""
    x, m = one(ty), FRACTION[ty]
    sign = 1 << WIDTH[ty] - 1
    return (x + 1, x - 2, x | sign), sign | (0x10 if ty == "f16" else x - (2 * m << m))


def fused(c):
    """29B10 and 29B11"""
    for ty in WIDTH:
        f, end = forms(ty), "" if ty == "f32" else "_" + ty
        c["fuse" + end] = ("29B10.fuse",), f["separate"], f["fma"], REFUTED
        c["split" + end] = ("29B10.split",), f["fma"], f["separate"], REFUTED
        c["fmad_split" + end] = ("29B11.fmad",), f["fmad"], f["separate"], PROVED
        c["fmad_fuse" + end] = ("29B11.fmad",), f["separate"], f["fmad"], PROVED
        c["fma_to_fmad" + end] = ("29B11.different",), f["fma"], f["fmad"], REFUTED
        c["fmad_to_fma" + end] = ("29B11.different",), f["fmad"], f["fma"], REFUTED
        # The operands of 29B10 as constants: the numbers themselves.
        bits, value = fusion(ty)
        g = folded_forms(bits, ty)
        c["fuse_constants" + end] = ("29B10.fuse",), g["separate"], g["fma"], REFUTED
        c["split_constants" + end] = ("29B10.split",), g["fma"], g["separate"], REFUTED
        c["fuse_zero" + end] = (), g["separate"], folded("", 0, ty=ty), PROVED
        c["fuse_value" + end] = (), g["fma"], folded("", value, ty=ty), PROVED
        c["fuse_wrong_value" + end] = (), g["fma"], folded("", 0, ty=ty), REFUTED
    assert fusion("f32") == (FUSION, FUSED)
    # CombinerHelper::matchConstantFoldFMA uses APFloat::fusedMultiplyAdd for G_FMAD too.
    c["fmad_folded_as_fma"] = ("29B11.different",), folded_forms(FUSION)["fmad"], folded("", FUSED), REFUTED
    exact = folded_forms((TWO, THREE, FOUR))
    for a in exact:
        c[f"exact_{a}"] = ("29B11.equal",), exact[a], folded("", TEN), PROVED
        c[f"exact_{a}_wrong"] = (), exact[a], folded("", TEN + 1), REFUTED
        for b in exact:
            if a != b:
                c[f"exact_{a}_to_{b}"] = ("29B11.equal",), exact[a], exact[b], PROVED
    # 29B11.bf16: 29B10 and 29B11 have the pairs with one answer for both readings.
    g = folded_forms(BF16_OPEN, "bf16")["fma"]
    c["bf16_once"] = ("29B11.bf16",), g, folded("", BF16_ONCE, ty="bf16"), None
    c["bf16_twice"] = ("29B11.bf16",), g, folded("", BF16_TWICE, ty="bf16"), None
    c["bf16_neither"] = ("29B11.bf16",), g, folded("", BF16_ONCE + 1, ty="bf16"), REFUTED
    c["bf16_exact"] = ("29B11.bf16",), folded_forms((0x4000, 0x4040, 0x4080), "bf16")["fma"], folded("", 0x4120, ty="bf16"), PROVED
    # Special values. An exact zero has the sign of both terms, or it is +0.
    for name, bits, value, want in (
            ("invalid", (INF, ZERO, ONE), NAN, PROVED), ("invalid_sum", (INF, ONE, INF | MINUS_ZERO), NAN, PROVED),
            ("invalid_number", (INF, ZERO, ONE), ONE, REFUTED), ("infinity", (INF, TWO, ONE), INF, PROVED),
            ("zero_sign", (MINUS_ONE, ZERO, MINUS_ZERO), MINUS_ZERO, PROVED), ("zero_signs", (ONE, ZERO, MINUS_ZERO), ZERO, PROVED),
            ("nan", (ONE, SNAN, ONE), SNAN | QUIET, PROVED), ("nan_unchanged", (ONE, ONE, SNAN), SNAN, PROVED),
            ("nan_number", (ONE, ONE, NAN), ONE, REFUTED)):
        c["fma_" + name] = (), folded_forms(bits)["fma"], folded("", value), want
    # `fma x, 1, -0`, which is x for each x.
    for ty in WIDTH:
        zero, x, code = 1 << WIDTH[ty] - 1, "%1" if WIDTH[ty] == 16 else "%0", narrow if WIDTH[ty] == 16 else whole
        for name, z, args, want in (("keep", zero, f"{x}, %2, %3", PROVED), ("keep_left", zero, f"%2, {x}, %3", PROVED),
                                    ("plus_zero", 0, f"{x}, %2, %3", REFUTED)):
            c[f"fma_{name}_{ty}"] = (), code(ty, const("%2", one(ty), ty), const("%3", z, ty), three("G_FMA", ty, args), result="%4"), code(
                ty, result=x), want
    c["fmad_keep"] = (), whole("f32", const("%2", ONE), const("%3", MINUS_ZERO), three("G_FMAD", args="%0, %2, %3"), result="%4"), whole(
        "f32", result="%0"), PROVED
    # The pin gives no set of extra NaN payloads, and G_FMA and G_FADD can have different ones.
    c["fma_one_to_add"] = (), triple("f32", const("%5", ONE), three("G_FMA", args="%0, %5, %2")), triple("f32", total(of="%0")), None
    c["fma_exchanged"] = (), triple("f32", three("G_FMA")), triple("f32", three("G_FMA", args="%1, %0, %2")), None


def replaced(old, new):
    """The verdict if the opcode `new` takes the place of `old`."""
    (a, first), (b, second) = EXTREMA[old], EXTREMA[new]
    if a == b and (first, second) == ("num", "number"):
        return PROVED       # LangRef.md: "`llvm.minnum` can be refined into `llvm.minimumnum`".
    return None if a == b and (first, second) in (("num", "ieee"), ("number", "num")) else REFUTED


def extrema(c):
    """29B12. The first operand has each kind of NaN, and also the second one."""
    def fold(case, name, op, bits, value, want, ty="f32"):
        assert (key := f"{short(op)}_{name}") not in c, key
        c[key] = (case,) if case else (), folded(op, *bits, ty=ty), folded("", value, ty=ty), want
    for op, (greater, rule) in EXTREMA.items():
        for name, x in (("two", TWO), ("minus_one", MINUS_ONE), ("infinity", INF), ("subnormal", 1)):
            fold("29B12.equal", "equal_" + name, op, (x, x), x, PROVED)
        fold("29B12.equal", "equal_wrong", op, (TWO, TWO), THREE, REFUTED)
        fold("", "less", op, (ONE, TWO), TWO if greater else ONE, PROVED)
        fold("", "greater", op, (TWO, ONE), TWO if greater else ONE, PROVED)
        fold("", "other", op, (ONE, TWO), ONE if greater else TWO, REFUTED)
        fold("", "signs", op, (MINUS_ONE, 1), 1 if greater else MINUS_ONE, PROVED)
        quiet = NAN | 1
        for place, bits in dict(left=(quiet, ONE), right=(ONE, quiet)).items():
            good, bad = (quiet, ONE) if rule == "propagate" else (ONE, quiet)
            fold("29B12.one_nan", "quiet_" + place, op, bits, good, PROVED)
            fold("29B12.one_nan", f"quiet_{place}_wrong", op, bits, bad, REFUTED)
        for place, bits in dict(left=(SNAN, ONE), right=(ONE, SNAN)).items():
            for name, value, wanted in (
                    ("number", ONE, dict(num=PROVED, ieee=REFUTED, propagate=REFUTED, number=PROVED)),
                    ("quieted", SNAN | QUIET, dict(num=None, ieee=PROVED, propagate=PROVED, number=REFUTED)),
                    ("unchanged", SNAN, dict(num=None, ieee=REFUTED, propagate=PROVED, number=REFUTED)),
                    ("other", TWO, dict.fromkeys(("num", "ieee", "propagate", "number"), REFUTED))):
                fold("29B12.snan", f"signaling_{place}_{name}", op, bits, value, wanted[rule])
        fold("29B12.two_nans", "two_nans", op, (quiet, SNAN), SNAN | QUIET, PROVED)
        fold("29B12.two_nans", "two_nans_number", op, (quiet, SNAN), ONE, REFUTED)
        right, wrong = (ZERO, MINUS_ZERO) if greater else (MINUS_ZERO, ZERO)
        for name, bits in dict(minus_plus=(MINUS_ZERO, ZERO), plus_minus=(ZERO, MINUS_ZERO)).items():
            fold("29B12.zeros", "zeros_" + name, op, bits, right, PROVED)
            fold("29B12.zeros", f"zeros_{name}_wrong", op, bits, wrong, None if rule == "num" else REFUTED)
        c[f"{short(op)}_self"] = (), whole("f32", f"%1:_(f32) = {op} %0, %0", result="%1"), whole(
            "f32", result="%0"), REFUTED if rule == "ieee" else PROVED
        for new in EXTREMA:
            if new != op:
                want = replaced(op, new)
                case = "29B12.refinement" if want == PROVED else "29B12.pairs"
                c[f"{short(op)}_to_{short(new)}"] = (case,), *(pair(f"%4:_(f32) = {x} %0, %1") for x in (op, new)), want
    # One pair of each kind in the other formats.
    for ty in ("f16", "bf16", "f64"):
        x, top = one(ty), (1 << WIDTH[ty] - 1) - (1 << FRACTION[ty])
        # tests/data/float-forms.json: no code of the pin makes the IEEE operations in bf16.
        fold("29B12.equal", "equal_" + ty, "G_FMINNUM" if ty == "bf16" else "G_FMINNUM_IEEE", (x, x), x, PROVED, ty=ty)
        fold("29B12.one_nan", "signaling_" + ty, "G_FMINIMUMNUM", (top | 1, x), x, PROVED, ty=ty)
        fold("29B12.zeros", "zeros_" + ty, "G_FMAXIMUM", (1 << WIDTH[ty] - 1, 0), 0, PROVED, ty=ty)
        a, b = (triple(ty, f"%4:_({ty}) = {op} %0, %1") for op in ("G_FMAXNUM", "G_FMAXIMUMNUM"))
        c["refinement_" + ty] = ("29B12.refinement",), a, b, PROVED
        c["propagated_" + ty] = ("29B12.pairs",), a, triple(ty, f"%4:_({ty}) = G_FMAXIMUM %0, %1"), REFUTED


def uses(c):
    """29B13. The product is the first result, so the sum is not its only use."""
    both = ("%3", "%4")
    separate = triple("f32", product(), total(), results=both)
    c["both"] = ("29B13.both",), triple("f32", product(), three("G_FMAD"), results=both), separate, PROVED
    c["both_f16"] = ("29B13.both",), *(triple("f16", product("f16"), x, results=both) for x in (three("G_FMAD", "f16"), total("f16"))), PROVED
    # The product and the sum come from one execution. With two products, one can be quiet and the other signaling.
    c["both_opposite"] = ("29B13.second_use",), separate, triple("f32", product(), three("G_FMAD"), results=both), REFUTED
    c["second_use"] = ("29B13.second_use",), separate, triple("f32", product(), three("G_FMA"), results=both), REFUTED
    # The sum is correct, and the product is lost.
    c["second_use_lost"] = ("29B13.second_use",), separate, triple("f32", three("G_FMAD"), results=("%4", "%4")), REFUTED
    c["second_use_wrong"] = ("29B13.second_use",), separate, triple("f32", three("G_FMAD"), results=("%0", "%4")), REFUTED


def functions(c):
    """The operations in larger functions: equal operations, chains and dead operations."""
    for op, count in (("G_FMA", 3), ("G_FMINNUM", 2), ("G_FMAXIMUM", 2)):
        args = ", ".join(f"%{k}" for k in range(count))
        first, second = (f"%{k}:_(f32) = {op} {args}" for k in (4, 5))
        twice, once = triple("f32", first, second, results=("%4", "%5")), triple("f32", first, results=("%4", "%4"))
        c[short(op) + "_merge"], c[short(op) + "_split"] = ((), twice, once, PROVED), ((), once, twice, REFUTED)
        c[short(op) + "_removed"] = (), triple("f32", first, results=("%2",)), triple("f32", results=("%2",)), PROVED
        c[short(op) + "_added"] = (), triple("f32", results=("%2",)), triple("f32", first, results=("%2",)), PROVED
        negated = ["%6:_(f32) = G_FNEG %1", "%7:_(f32) = G_FNEG %6"]
        c[short(op) + "_operands"] = (), triple("f32", *negated, first.replace("%1", "%7")), triple("f32", first), PROVED
    clamp = ["%5:_(f32) = G_FMAXNUM %0, %1", "%4:_(f32) = G_FMINNUM %5, %2"]
    c["clamp_relaxed"] = (), triple("f32", *clamp), triple("f32", *(s.replace("NUM", "IMUMNUM") for s in clamp)), PROVED
    c["clamp_exchanged"] = (), triple("f32", *clamp), triple("f32", "%5:_(f32) = G_FMINNUM %0, %2", "%4:_(f32) = G_FMAXNUM %5, %1"), REFUTED
    c["sum_of_minimum"] = (), *(triple("f32", f"%5:_(f32) = {op} %0, %1", total(of="%5")) for op in ("G_FMINNUM", "G_FMINIMUMNUM")), PROVED
    c["minimum_exchanged"] = (), *(pair(f"%4:_(f32) = G_FMINIMUM {x}") for x in ("%0, %1", "%1, %0")), None
    # Forms without a meaning. tests/fastmath_cases.py has the flags with one.
    for op, args in (("G_FMA", "%0, %1, %1"), ("G_FMAD", "%0, %1, %1"), ("G_FMINNUM", "%0, %1"), ("G_FMAXIMUMNUM", "%0, %1")):
        plain = pair(f"%4:_(f32) = {op} {args}")
        c["flag_" + short(op)] = (), pair(f"%4:_(f32) = nofpexcept {op} {args}"), plain, "fp-flags"
        c["undef_" + short(op)] = (), pair(f"%4:_(f32) = {op} {args[:-2]}undef %7:vgpr_32(f32)"), plain, "fp-undef-operand"
        same = ", ".join(["%1"] * args.count("%"))
        c["untyped_" + short(op)] = (), narrow("s16", f"%2:_(s16) = {op} {same}", result="%2"), narrow("s16", result="%1"), "fp-format-unknown"


def build():
    c = {}
    for part in (fused, extrema, uses, functions):
        part(c)
    return {name: (ids, *live(old, new), want) for name, (ids, old, new, want) in c.items()}


# The expected verdict None: the pin does not decide it for each target and each reading. The value names the field of
# `float_model.Target` that changes the answer.
OPEN = {
    # The open point `bf16-fused`.
    "bf16_once": "doubled", "bf16_twice": "doubled",
    # The set of extra payloads can depend on the opcode and on the order of the operands.
    "fma_one_to_add": "ordered", "fma_exchanged": "ordered", "minimum_exchanged": "ordered",
    # The open points `minnum-snan` and `minnum-zero`.
    **{f"{op}_{x}": point for op in ("fminnum", "fmaxnum") for x, point in (
        *((f"signaling_{side}_{value}", "signaling") for side in ("left", "right") for value in ("quieted", "unchanged")),
        ("zeros_minus_plus_wrong", "zeros"), ("zeros_plus_minus_wrong", "zeros"), (f"to_{op}_ieee", "signaling"))},
    "fminimumnum_to_fminnum": "zeros", "fmaximumnum_to_fmaxnum": "zeros",
}

# Functions with an operation that needs an environment with a meaning.
NEEDS_ENVIRONMENT = "fmad_split", "fma_keep_f32", "fminnum_self", "fminimumnum_equal_two", "refinement_f64"
