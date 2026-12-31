"""MIR pairs for 29B01 to 29B09. The expected verdicts come from tests/data/float-ledger.json and LangRef.md, before any run.

`build` has the form of `float_cases.CASES`: a name maps to (IDs of the ledger, old body, new body, expected). `expected` is
PROVED, REFUTED, the start of the reason for "no verdict", or None for a name in OPEN. Constants are bit patterns, so no case
depends on the text form of a number.
"""
from float_cases import FRACTION, KEYWORD, PROVED, REFUTED, WIDTH, keep, live, narrow, whole

PREDICATES = ("false", "oeq", "ogt", "oge", "olt", "ole", "one", "ord", "uno", "ueq", "ugt", "uge", "ult", "ule",
              "une", "true")
# The ten classes of llvm.is.fpclass, from bit 0: one f32 pattern for each.
CLASSES = dict(snan=0x7F800001, qnan=0x7FC00000, neg_inf=0xFF800000, neg_normal=0xBF800000, neg_subnormal=0x80000001,
               neg_zero=0x80000000, zero=0, subnormal=1, normal=0x3F800000, inf=0x7F800000)
ONE, HALF, MINUS_ONE = 0x3F800000, 0x3F000000, 0xBF800000
ZERO, MINUS_ZERO, INF, NEG_INF = 0, 0x80000000, 0x7F800000, 0xFF800000
NAN, SNAN = 0x7FC00000, 0x7F800005      # The preferred NaN, and a signaling NaN with a payload.
QUIET = 1 << 22
TRUE = "%9:_(i1) = G_CONSTANT i1 true"


def arithmetic_cases(ty):
    """Binary results in round-to-nearest-even. None denotes an invalid operation."""
    m = FRACTION[ty]
    sign = 1 << (WIDTH[ty] - 1)
    inf = sign - (1 << m)
    one, two = (inf - (1 << m)) // 2, (inf + (1 << m)) // 2
    half, three = one - (1 << m), two + (1 << (m - 1))
    # 1/3 = 1.010101... * 2^-2. The remainder of 2^(m+2) / 3 is never a tie.
    third = ((one >> m) - 3 << m) + ((1 << (m + 2)) + 1) // 3
    return {
        "add_cancel": ("add", one, sign | one, 0),
        "add_negative_zeros": ("add", sign, sign, sign),
        "add_tie_even": ("add", one, one - ((m + 1) << m), one),
        "add_overflow": ("add", inf - 1, inf - 1, inf),
        "add_opposite_infinities": ("add", inf, sign | inf, None),
        "sub_least_spacing": ("sub", 1 << m, (1 << m) - 1, 1),
        "sub_infinite": ("sub", one, inf, sign | inf),
        "sub_equal_infinities": ("sub", inf, inf, None),
        "mul_last_finite": ("mul", inf - 1, one, inf - 1),
        "mul_overflow": ("mul", inf - 1, two, inf),
        "mul_underflow_tie": ("mul", 1, half, 0),
        "mul_zero_inf": ("mul", 0, inf, None),
        "div_exact": ("div", one, two, half),
        "div_rounded": ("div", one, three, third),
        "div_negative_zero": ("div", one, sign, sign | inf),
        "div_zero_zero": ("div", 0, 0, None),
        "div_infinities": ("div", inf, inf, None),
    }


def roots(ty):
    m, sign = FRACTION[ty], 1 << (WIDTH[ty] - 1)
    inf = sign - (1 << m)
    two = (inf + (1 << m)) // 2
    return {"negative_zero": (sign, sign), "negative": (sign | two, None), "infinity": (inf, inf),
            "perfect_square": (two + (1 << m), two),
            "irrational": (two, dict(f16=0x3da8, bf16=0x3fb5, f32=0x3fb504f3, f64=0x3ff6a09e667f3bcd)[ty])}


def comparison_cases(ty):
    sign = 1 << (WIDTH[ty] - 1)
    inf = sign - (1 << FRACTION[ty])
    return {"equal_zeros": (sign, 0, 1), "greater": (inf, 1, 2), "less": (sign | 1, 0, 4),
            "unordered": (inf | 1, 0, 8)}


def swapped(p):
    """The predicate for exchanged operands: GT (2) and LT (4) change places."""
    k = PREDICATES.index(p)
    return PREDICATES[k & 9 | (k & 2) << 1 | (k & 4) >> 1]


def inverse(p):
    return PREDICATES[15 - PREDICATES.index(p)]


def const(reg, bits, ty="f32"):
    return f"{reg}:_({ty}) = G_FCONSTANT {KEYWORD[ty]} f0x{bits:0{WIDTH[ty] // 4}X}"


def one(ty):
    return ((1 << WIDTH[ty] - 2 - FRACTION[ty]) - 1) << FRACTION[ty]


# Comparisons and classes


def test(ty, *code, result="%9", out="i1"):
    """A function of two values `%2` and `%3` of type `ty`. It returns the truth value `result` in $vgpr0."""
    if WIDTH[ty] == 16:
        head = ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", f"%2:_({ty}) = G_TRUNC %0(i32)", f"%3:_({ty}) = G_TRUNC %1(i32)"]
    elif ty == "f64":
        # The result has the register of the first operand, because two overlapping registers are a gap.
        return ["%2:_(f64) = COPY $vgpr0_vgpr1", "%3:_(f64) = COPY $vgpr2_vgpr3", *code,
                f"%10:_(i64) = G_ZEXT {result}(i1)", "$vgpr0_vgpr1 = COPY %10(i64)"]
    else:
        head = [f"%2:_({ty}) = COPY $vgpr0", f"%3:_({ty}) = COPY $vgpr1"]
    if out == "i32":
        return [*head, *code, f"$vgpr0 = COPY {result}(i32)"]
    return [*head, *code, f"%10:_(i32) = G_ZEXT {result}(i1)", "$vgpr0 = COPY %10(i32)"]


def fcmp(ty, p, a="%2", b="%3", to="%9", out="i1"):
    return f"{to}:_({out}) = G_FCMP floatpred({p}), {a}({ty}), {b}"


def fpclass(ty, mask, a="%2", to="%9"):
    return f"{to}:_(i1) = G_IS_FPCLASS {a}({ty}), {mask}"


def invert(ty, p):
    return test(ty, fcmp(ty, p, to="%5"), "%6:_(i1) = G_CONSTANT i1 true", "%9:_(i1) = G_XOR %5, %6")


def compared(p, *bits):
    """One comparison. A pattern takes the place of its operand, and None keeps the operand."""
    regs = [f"%{k + 5}" if x is not None else f"%{k + 2}" for k, x in enumerate(bits)]
    return test("f32", *(const(r, x) for r, x in zip(regs, bits) if x is not None), fcmp("f32", p, *regs))


def signed(ty, *code, result, other=None):
    """A function of a magnitude `%2` of type `ty` and a sign operand `%3` of type `other`."""
    if WIDTH[ty] == 16:
        return ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", f"%2:_({ty}) = G_TRUNC %0(i32)", f"%3:_({ty}) = G_TRUNC %1(i32)",
                *code, f"%10:_(i32) = G_ZEXT {result}({ty})", "$vgpr0 = COPY %10(i32)"]
    regs, second = {"f32": "$vgpr0", "f64": "$vgpr0_vgpr1"}, {"f32": "$vgpr2", "f64": "$vgpr2_vgpr3"}
    return [f"%2:_({ty}) = COPY {regs[ty]}", f"%3:_({other or ty}) = COPY {second[other or ty]}", *code, f"{regs[ty]} = COPY {result}({ty})"]


# LegalizerHelper::lowerFCopySign: the masks, and a shift if the widths are different.
MAGNITUDE = ["%20:_(i32) = G_BITCAST %2(f32)", "%21:_(i32) = G_CONSTANT i32 2147483647", "%22:_(i32) = G_AND %20, %21",
             "%23:_(i32) = G_CONSTANT i32 -2147483648"]
JOIN = ["%25:_(i32) = G_AND %24, %23", "%26:_(i32) = G_OR %22, %25", "%9:_(f32) = G_BITCAST %26(i32)"]
GUARDED = """bb.0:
successors: %bb.1, %bb.2
%2:_(f32) = COPY $vgpr0
%5:_(i1) = G_FCMP floatpred({guard}), %2(f32), %2
%6:_(i32) = G_CONSTANT i32 7
G_BRCOND %5(i1), %bb.2
G_BR %bb.1
bb.1:
successors: %bb.3
%7:_(i32) = G_CONSTANT i32 0
G_BR %bb.3
bb.2:
successors: %bb.3
{code}
%8:_(i32) = G_ZEXT %9(i1)
G_BR %bb.3
bb.3:
%10:_(i32) = G_PHI %7(i32), %bb.1, %8(i32), %bb.2
$vgpr0 = COPY %10(i32)
S_ENDPGM 0, implicit $vgpr0"""


def signs(c):
    ids = ("29B01.neg",)
    for ty in ("f32", "f64"):
        c[f"neg_neg_{ty}"] = ids, whole(ty, f"%1:_({ty}) = G_FNEG %0", f"%2:_({ty}) = G_FNEG %1", result="%2"), whole(ty, result="%0"), PROVED
        c[f"neg_dropped_{ty}"] = ids, whole(ty, f"%1:_({ty}) = G_FNEG %0", result="%1"), whole(ty, result="%0"), REFUTED
        c[f"abs_neg_{ty}"] = ("29B01.abs",), whole(ty, f"%1:_({ty}) = G_FNEG %0", f"%2:_({ty}) = G_FABS %1", result="%2"), whole(
            ty, f"%2:_({ty}) = G_FABS %0", result="%2"), PROVED
        c[f"abs_dropped_{ty}"] = ("29B01.abs",), whole(ty, f"%1:_({ty}) = G_FABS %0", result="%1"), whole(ty, result="%0"), REFUTED
    for name, bits in CLASSES.items():
        c["neg_dropped_" + name] = ids, whole("f32", const("%1", bits), "%2:_(f32) = G_FNEG %1", result="%2")[1:], whole(
            "f32", const("%1", bits), result="%1")[1:], REFUTED
    ids, copy = ("29B01.copysign",), "%9:_({0}) = G_FCOPYSIGN %2, %3({1})"
    single = signed("f32", copy.format("f32", "f32"), result="%9")
    wide = signed("f32", copy.format("f32", "f64"), result="%9", other="f64")
    c["copysign_lower"] = ids, single, signed("f32", *MAGNITUDE, "%24:_(i32) = G_BITCAST %3(f32)", *JOIN, result="%9"), PROVED
    c["copysign_from_f64"] = ids, wide, signed(
        "f32", *MAGNITUDE, "%27:_(i64) = G_BITCAST %3(f64)", "%28:_(i64) = G_CONSTANT i64 32", "%29:_(i64) = G_LSHR %27, %28(i64)",
        "%24:_(i32) = G_TRUNC %29(i64)", *JOIN, result="%9", other="f64"), PROVED
    c["copysign_low_half"] = ids, wide, signed(
        "f32", *MAGNITUDE, "%27:_(i64) = G_BITCAST %3(f64)", "%24:_(i32) = G_TRUNC %27(i64)", *JOIN, result="%9", other="f64"), REFUTED
    c["copysign_to_f64"] = ids, signed("f64", copy.format("f64", "f32"), result="%9", other="f32"), signed(
        "f64", "%5:_(f64) = G_FABS %2", "%9:_(f64) = G_FCOPYSIGN %5, %3(f32)", result="%9", other="f32"), PROVED
    c["copysign_dropped"] = ids, single, signed("f32", result="%2"), REFUTED
    c["copysign_self"] = ids, signed("f32", "%9:_(f32) = G_FCOPYSIGN %2, %2(f32)", result="%9"), signed("f32", result="%2"), PROVED
    c["copysign_exchanged"] = ids, single, signed("f32", "%9:_(f32) = G_FCOPYSIGN %3, %2(f32)", result="%9"), REFUTED
    c["copysign_negated"] = ids, signed("f32", "%5:_(f32) = G_FNEG %3", "%9:_(f32) = G_FCOPYSIGN %2, %5(f32)", result="%9"), single, REFUTED
    for ty in ("f16", "bf16"):
        c["copysign_" + ty] = ids, signed(ty, f"%5:_({ty}) = G_FNEG %2", f"%9:_({ty}) = G_FCOPYSIGN %5, %3({ty})", result="%9"), signed(
            ty, copy.format(ty, ty), result="%9"), PROVED


def relations(c):
    ids = ("29B02.all",)
    for p in PREDICATES:
        c["swap_" + p] = ids, test("f32", fcmp("f32", p)), test("f32", fcmp("f32", swapped(p), "%3", "%2")), PROVED
        c["not_" + p] = ids, invert("f32", p), test("f32", fcmp("f32", inverse(p))), PROVED
    for ty in ("f16", "bf16", "f64"):
        c["swap_" + ty] = ids, test(ty, fcmp(ty, "olt")), test(ty, fcmp(ty, "ogt", "%3", "%2")), PROVED
    ids = ("29B02.ordered",)
    for p in PREDICATES[:8]:
        q = PREDICATES[PREDICATES.index(p) + 8]
        for place, bits in dict(left=(NAN, None), right=(None, SNAN), both=(NAN, SNAN)).items():
            c[f"unordered_{p}_{place}"] = ids, compared(p, *bits), compared(q, *bits), REFUTED
    for ty in ("f16", "bf16", "f64"):
        c["unordered_" + ty] = ids, test(ty, fcmp(ty, "oeq")), test(ty, fcmp(ty, "ueq")), REFUTED
    ids = ("29B02.relation",)
    c["equal_is_different"] = ids, test("f32", fcmp("f32", "ogt")), test("f32", fcmp("f32", "oge")), REFUTED
    c["less_is_different"] = ids, test("f32", fcmp("f32", "ord")), test("f32", fcmp("f32", "oge")), REFUTED
    c["greater_is_different"] = ids, test("f32", fcmp("f32", "ord")), test("f32", fcmp("f32", "ole")), REFUTED
    # The two zeros are equal, and an infinity is equal to itself and larger than each number.
    for name, p, q, x, y in (("zeros", "oeq", "une", ZERO, MINUS_ZERO), ("zeros_order", "olt", "ole", MINUS_ZERO, ZERO),
                             ("infinities", "oeq", "one", INF, INF), ("largest", "olt", "oge", 0x7F7FFFFF, INF),
                             ("signs", "olt", "ogt", NEG_INF, INF)):
        c["relation_" + name] = ids, compared(p, x, y), compared(q, x, y), REFUTED
    c["negated_operands"] = ids, test("f32", "%5:_(f32) = G_FNEG %2", "%6:_(f32) = G_FNEG %3", fcmp("f32", "ult", "%5", "%6")), test(
        "f32", fcmp("f32", "ugt")), PROVED
    # The sign of a zero operand has no effect. An integer test has one.
    c["zero_operand"] = ids, compared("olt", None, ZERO), compared("olt", None, MINUS_ZERO), PROVED
    c["integer_test"] = ids, compared("oeq", None, ZERO), test(
        "f32", "%5:_(i32) = G_BITCAST %2(f32)", "%6:_(i32) = G_CONSTANT i32 0", "%9:_(i1) = G_ICMP intpred(eq), %5(i32), %6"), REFUTED
    # AMDGPULegalizerInfo.cpp: subtargets with scalar floating-point instructions have an i32 result. True is 1.
    for ty in ("f16", "f32"):
        c["wide_" + ty] = ("29B02.i32",), test(ty, fcmp(ty, "ult")), test(ty, fcmp(ty, "ult", out="i32"), out="i32"), PROVED
        c["wide_trunc_" + ty] = ("29B02.i32",), test(ty, fcmp(ty, "ogt")), test(
            ty, fcmp(ty, "ogt", to="%5", out="i32"), "%9:_(i1) = G_TRUNC %5(i32)"), PROVED
        c["wide_all_ones_" + ty] = ("29B02.i32",), test(ty, fcmp(ty, "ult", out="i32"), out="i32"), test(
            ty, fcmp(ty, "ult", to="%5"), "%9:_(i32) = G_SEXT %5(i1)", out="i32"), REFUTED
    # 29B03
    itself = fcmp("f32", "oeq", "%2", "%2")
    c["self_equal"] = ("29B03.self",), test("f32", itself), test("f32", TRUE), REFUTED
    c["self_ordered"] = ("29B03.self",), test("f32", itself), test("f32", fcmp("f32", "ord", "%2", "%2")), PROVED
    c["self_guarded"] = ("29B03.guarded",), GUARDED.format(guard="ord", code=itself), GUARDED.format(guard="ord", code=TRUE), PROVED
    c["self_wrong_guard"] = ("29B03.guarded",), GUARDED.format(guard="uno", code=itself), GUARDED.format(guard="uno", code=TRUE), REFUTED
    guard = ["%5:_(i1) = G_FCMP floatpred(ord), %2(f32), %2", "%6:_(i1) = G_CONSTANT i1 true"]
    c["self_select"] = ("29B03.select",), test("f32", *guard, fcmp("f32", "oeq", "%2", "%2", to="%7"), "%9:_(i1) = G_SELECT %5(i1), %7, %6"), test(
        "f32", TRUE), PROVED


def classes(c):
    for k, (name, bits) in enumerate(CLASSES.items()):
        c["class_without_" + name] = ("29B04.single",), test("f32", fpclass("f32", 1023)), test("f32", fpclass("f32", 1023 ^ 1 << k)), REFUTED
        for want, value in ((PROVED, "true"), (REFUTED, "false")):
            c[f"class_{name}_{value}"] = ("29B04.single",), test("f32", const("%5", bits), fpclass("f32", 1 << k, "%5")), test(
                "f32", f"%9:_(i1) = G_CONSTANT i1 {value}"), want
    for ty in WIDTH:
        c["class_quiet_" + ty] = ("29B04.single",), test(ty, fpclass(ty, 3)), test(ty, fpclass(ty, 1)), REFUTED
        c["class_nan_" + ty] = ("29B04.union",), test(ty, fpclass(ty, 3)), test(ty, fcmp(ty, "uno", "%2", "%2")), PROVED
    c["class_union"] = ("29B04.union",), test("f32", fpclass("f32", 264, to="%5"), fpclass("f32", 144, to="%6"), "%9:_(i1) = G_OR %5, %6"), test(
        "f32", fpclass("f32", 408)), PROVED
    c["class_inverse"] = ("29B04.union",), test(
        "f32", fpclass("f32", 504, to="%5"), "%6:_(i1) = G_CONSTANT i1 true", "%9:_(i1) = G_XOR %5, %6"), test("f32", fpclass("f32", 519)), PROVED
    c["class_zero"] = ("29B04.union",), test("f32", fpclass("f32", 96)), compared("oeq", None, ZERO), PROVED
    c["class_negated"] = ("29B04.negated",), test("f32", "%5:_(f32) = G_FNEG %2", fpclass("f32", 4 + 16 + 256 + 1, "%5")), test(
        "f32", fpclass("f32", 512 + 128 + 8 + 1)), PROVED
    c["class_abs"] = ("29B04.negated",), test("f32", "%5:_(f32) = G_FABS %2", fpclass("f32", 512, "%5")), test("f32", fpclass("f32", 516)), PROVED


# Arithmetic


def folded(op, *bits, ty="f32"):
    """A function without an operand: `op` on constants, or one constant."""
    code = [const(f"%{k + 1}", v, ty) for k, v in enumerate(bits)]
    if op:
        code.append(f"%5:_({ty}) = {op} {', '.join(f'%{k + 1}' for k in range(len(bits)))}")
    if WIDTH[ty] == 16:
        return [*code, f"%6:_(i32) = G_ZEXT {'%5' if op else '%1'}({ty})", "$vgpr0 = COPY %6(i32)"]
    return whole(ty, *code, result="%5" if op else "%1")[1:]


def binary(ty, op, bits, back=False):
    """`op` on the operand and one constant."""
    x, code = ("%1", narrow) if WIDTH[ty] == 16 else ("%0", whole)
    return code(ty, const("%2", bits, ty), f"%3:_({ty}) = {op} {'%2, ' + x if back else x + ', %2'}", result="%3")


def same(ty):
    return keep(ty) if WIDTH[ty] == 16 else whole(ty, result="%0")


def pair(*code, results=("%4",), ty="f32"):
    """A function of two f32 values `%0` and `%1`."""
    return [f"%0:_({ty}) = COPY $vgpr0", f"%1:_({ty}) = COPY $vgpr1", *code, *(f"$vgpr{k} = COPY {r}({ty})" for k, r in enumerate(results))]


def unary(*ops):
    return whole("f32", *(f"%{k + 1}:_(f32) = {op} %{k}" for k, op in enumerate(ops)), result=f"%{len(ops)}")


def arithmetic(c):
    def fold(case, name, op, bits, result, want=PROVED, ty="f32"):
        assert (key := f"{op[3:].lower()}_{name}") not in c, key
        c[key] = (case,) if case else (), folded(op, *bits, ty=ty), folded("", result, ty=ty), want
    add, sub, mul, div, root = "G_FADD", "G_FSUB", "G_FMUL", "G_FDIV", "G_FSQRT"
    # 29B05
    fold("29B05.exact", "exact", add, (0x3FC00000, 0x40100000), 0x40700000)
    fold("29B05.exact", "exact", sub, (0x40700000, 0x40100000), 0x3FC00000)
    for ty in WIDTH:
        zero = 1 << WIDTH[ty] - 1
        c["add_minus_zero_" + ty] = ("29B05.minus_zero",), binary(ty, add, zero), same(ty), PROVED
        c["sub_plus_zero_" + ty] = ("29B05.minus_zero",), binary(ty, sub, 0), same(ty), PROVED
        c["mul_one_" + ty] = ("29B06.one",), binary(ty, mul, one(ty)), same(ty), PROVED
        c["div_one_" + ty] = (), binary(ty, div, one(ty)), same(ty), PROVED
        c["add_plus_zero_" + ty] = ("29B05.plus_zero",), binary(ty, add, 0), same(ty), REFUTED
    c["add_minus_zero_left"] = ("29B05.minus_zero",), binary("f32", add, MINUS_ZERO, True), same("f32"), PROVED
    c["mul_one_left"] = ("29B06.one",), binary("f32", mul, ONE, True), same("f32"), PROVED
    c["sub_from_zero"] = ("29B05.plus_zero",), binary("f32", sub, ZERO, True), same("f32"), REFUTED
    c["one_div_x"] = (), binary("f32", div, ONE, True), same("f32"), REFUTED
    fold("29B05.plus_zero", "zeros", add, (MINUS_ZERO, ZERO), ZERO)
    fold("29B05.plus_zero", "zeros_sign", add, (MINUS_ZERO, ZERO), MINUS_ZERO, REFUTED)
    c["cancel"] = ("29B05.cancel",), whole("f32", "%1:_(f32) = G_FSUB %0, %0", result="%1"), folded("", ZERO), REFUTED
    fold("29B05.cancel", "infinity", sub, (INF, INF), ZERO, REFUTED)
    fold("29B05.finite_cancel", "cancel", sub, (0x3FC00000, 0x3FC00000), ZERO)
    fold("29B05.finite_cancel", "cancel_sign", sub, (0x3FC00000, 0x3FC00000), MINUS_ZERO, REFUTED)
    fold("29B05.finite_cancel", "small", sub, (0x3F800001, ONE), 0x34000000)
    fold("29B05.finite_cancel", "small_neighbor", sub, (0x3F800001, ONE), 0x34000001, REFUTED)
    # 29B06
    fold("29B06.exact", "exact", mul, (0x3FC00000, 0x3FC00000), 0x40100000)
    fold("29B06.rounded", "rounded", mul, (0x3F800001, 0x3F800001), 0x3F800002)
    fold("29B06.rounded", "rounded_above", mul, (0x3F800001, 0x3F800001), 0x3F800003, REFUTED)
    fold("29B06.rounded", "rounded_high", mul, (0x3FFFFFFF, 0x3FFFFFFF), 0x407FFFFE)
    fold("29B06.rounded", "rounded_high_above", mul, (0x3FFFFFFF, 0x3FFFFFFF), 0x407FFFFF, REFUTED)
    c["mul_zero"] = ("29B06.zero",), binary("f32", mul, ZERO), folded("", ZERO), REFUTED
    fold("29B06.zero", "zero_infinity", mul, (INF, ZERO), ZERO, REFUTED)
    fold("29B06.zero", "zero_negative", mul, (MINUS_ONE, ZERO), ZERO, REFUTED)
    for name, bits in dict(preferred=NAN, preferred_negative=NAN | MINUS_ZERO).items():
        fold("29B06.nan_set", "invalid_" + name, mul, (ZERO, INF), bits)
    fold("29B06.nan_set", "invalid_signaling", mul, (ZERO, INF), SNAN, REFUTED)
    for name, bits, want in (("preferred", NAN, PROVED), ("unchanged", SNAN, PROVED), ("quieted", SNAN | QUIET, PROVED),
                             ("negative", SNAN | QUIET | MINUS_ZERO, PROVED), ("other_signaling", SNAN + 1, REFUTED), ("number", ONE, REFUTED)):
        fold("29B06.nan_set", "nan_" + name, mul, (SNAN, ONE), bits, want)
    # Each of two NaN operands can give the result.
    fold("29B06.nan_set", "nan_right", mul, (NAN | 1, SNAN), SNAN)
    fold("29B06.limits", "overflow", mul, (0x7F7FFFFF, 0x40000000), INF)
    fold("29B06.limits", "overflow_negative", mul, (0xFF7FFFFF, 0x40000000), NEG_INF)
    fold("29B06.limits", "underflow", mul, (1, HALF), ZERO)
    fold("29B06.limits", "underflow_negative", mul, (0x80000001, HALF), MINUS_ZERO)
    fold("29B06.limits", "subnormal", mul, (0x00800000, HALF), 0x00400000)
    # 29B07. A division by zero is defined.
    for name, x, y, z in (("zero", ONE, ZERO, INF), ("minus_zero", ONE, MINUS_ZERO, NEG_INF), ("zeros", ZERO, ZERO, NAN),
                          ("infinities", INF, INF, NAN), ("by_infinity", ONE, INF, ZERO)):
        fold("29B07.special", name, div, (x, y), z)
    fold("29B07.exact", "exact", div, (0x40C00000, 0x40400000), 0x40000000)
    fold("29B07.exact", "quarter", div, (ONE, 0x40800000), 0x3E800000)
    c["div_self"] = ("29B07.self",), whole("f32", "%1:_(f32) = G_FDIV %0, %0", result="%1"), folded("", ONE), REFUTED
    fold("29B07.self", "self_zero", div, (ZERO, ZERO), ONE, REFUTED)
    by_zero = folded(div, ONE, ZERO)
    c["div_new_trap"] = ("29B07.defined",), by_zero, [
        "%7:_(i32) = G_CONSTANT i32 1", "%8:_(i32) = G_CONSTANT i32 0", "%9:_(i32) = G_UDIV %7, %8", *by_zero], REFUTED
    fold("29B07.third", "third", div, (ONE, 0x40400000), 0x3EAAAAAB)
    fold("29B07.third", "third_truncated", div, (ONE, 0x40400000), 0x3EAAAAAA, REFUTED)
    c["div_by_reciprocal"] = ("29B07.third",), binary("f32", div, 0x40400000), binary("f32", mul, 0x3EAAAAAB), REFUTED
    # 29B08
    for name, x, y in (("zero", ZERO, ZERO), ("minus_zero", MINUS_ZERO, MINUS_ZERO), ("four", 0x40800000, 0x40000000),
                       ("two", 0x40000000, 0x3FB504F3), ("infinity", INF, INF), ("least_subnormal", 1, 0x1A3504F3)):
        fold("29B08.values", name, root, (x,), y)
    fold("29B08.values", "minus_zero_sign", root, (MINUS_ZERO,), ZERO, REFUTED)
    fold("29B08.normal", "least_normal", root, (0x00800000,), 0x20000000)
    fold("29B08.normal", "largest_subnormal", root, (0x007FFFFF,), 0x1FFFFFFF)
    for name, x, y, want in (("quiet", NAN | 3, NAN | 3, PROVED), ("signaling", SNAN, SNAN | QUIET, PROVED), ("unchanged", SNAN, SNAN, PROVED),
                             ("negative", MINUS_ONE, NAN, PROVED), ("number", NAN, ONE, REFUTED), ("signaling_number", SNAN, ONE, REFUTED)):
        fold("29B08.nan", "nan_" + name, root, (x,), y, want)
    c["sqrt_of_abs"] = ("29B08.negative",), unary(root), unary("G_FABS", root), REFUTED
    fold("29B08.negative", "abs_of_minus_four", root, (0xC0800000,), 0x40000000, REFUTED)
    # 29B09: one exact and one rounded result in each format.
    for ty, exact, rounded in (("f16", (0x3E00, 0x3E00, 0x4080), (0x3C00, 0x4200, 0x3555)), ("bf16", (0x3FC0, 0x3FC0, 0x4010), (0x3F80, 0x4040, 0x3EAB)),
                               ("f64", (0x3FF8 << 48, 0x3FF8 << 48, 0x4002 << 48), (0x3FF0 << 48, 0x4008 << 48, 0x3FD5555555555555))):
        fold("29B09.reference", "exact_" + ty, mul, exact[:2], exact[2], ty=ty)
        fold("29B09.reference", "third_" + ty, div, rounded[:2], rounded[2], ty=ty)
        fold("29B09.reference", "third_below_" + ty, div, rounded[:2], rounded[2] - 1, REFUTED, ty=ty)
    for ty, two, value in (("f16", 0x4000, 0x3DA8), ("bf16", 0x4000, 0x3FB5), ("f64", 0x4000 << 48, 0x3FF6A09E667F3BCD)):
        fold("29B09.reference", "two_" + ty, root, (two,), value, ty=ty)


def functions(c):
    """Arithmetic in larger functions: an operation with a partner, equal operations and other code that also changes."""
    add = "%4:_(f32) = G_FADD %0, %1"
    c["sum_operands"] = (), pair("%2:_(f32) = G_FNEG %1", "%3:_(f32) = G_FNEG %2", add.replace("%1", "%3")), pair(add), PROVED
    c["sum_changed"] = (), pair(add), pair("%3:_(f32) = G_FNEG %1", add.replace("%1", "%3")), REFUTED
    c["sum_is_difference"] = (), pair(add), pair(add.replace("ADD", "SUB")), REFUTED
    # One execution of one operation has one NaN. Two operations can have two.
    twice = pair(add, "%5:_(f32) = G_FADD %0, %1", results=("%4", "%5"))
    c["sum_merge"], c["sum_split"] = ((), twice, pair(add, results=("%4", "%4")), PROVED), ((), pair(add, results=("%4", "%4")), twice, REFUTED)
    roots = [whole("f32", "%1:_(f32) = G_FSQRT %0", *second, "$vgpr1 = COPY %1(f32)", result=r) for second, r in (
        (["%2:_(f32) = G_FSQRT %0"], "%2"), ([], "%1"))]
    c["root_merge"], c["root_split"] = ((), *roots, PROVED), ((), *roots[::-1], REFUTED)
    # A chain, with a neutral operation in the middle.
    chain = ["%2:_(f32) = G_FMUL %0, %1", const("%3", MINUS_ZERO), "%5:_(f32) = G_FADD %2, %3", "%4:_(f32) = G_FSQRT %5"]
    c["chain"] = (), pair(*chain), pair(chain[0], "%4:_(f32) = G_FSQRT %2"), PROVED
    c["chain_wrong"] = (), pair(*chain), pair(chain[0], "%4:_(f32) = G_FSQRT %0"), REFUTED
    c["dead_removed_arith"] = (), pair(add, results=("%0",)), pair(results=("%0",)), PROVED
    c["dead_added_arith"] = (), pair(results=("%0",)), pair(add, "%5:_(f32) = G_FSQRT %1", results=("%0",)), PROVED
    c["other_format_arith"] = (), *(narrow(ty, f"%2:_({ty}) = G_FMUL %1, %1", result="%2") for ty in ("f16", "bf16")), REFUTED
    c["compare_of_sum"] = (), *(pair(add, fcmp("f32", *x, to="%9"), "%10:_(i32) = G_ZEXT %9(i1)", results=())
                                + ["$vgpr0 = COPY %10(i32)"] for x in (("olt", "%4", "%0"), ("ogt", "%0", "%4"))), PROVED
    # Forms without a meaning. tests/fastmath_cases.py has the flags with one.
    c["flag_add"] = (), pair(add.replace("G_", "nofpexcept G_")), pair(add), "fp-flags"
    c["flag_compare"] = (), test("f32", fcmp("f32", "oeq").replace("G_", "reassoc G_")), test("f32", TRUE), "fp-flags"
    c["undef_add"] = (), pair("%4:_(f32) = G_FADD %0, undef %7:_(f32)"), pair(add), "fp-undef-operand"
    c["untyped_add"] = (), narrow("s16", "%2:_(s16) = G_FADD %1, %1", result="%2"), keep("s16"), "fp-format-unknown"
    c["untyped_compare"] = (), *([s.replace("(f16)", "(s16)") for s in test("f16", x)] for x in (fcmp("f16", "oeq"), TRUE)), "fp-format-unknown"
    c["wide_bf16"] = (), test("bf16", fcmp("bf16", "olt", out="i32"), out="i32"), test("bf16", "%9:_(i32) = G_CONSTANT i32 1", out="i32"), \
        "fp-comparison-result"
    # The order of the operands.
    c["sum_exchanged"] = (), pair(add), pair("%4:_(f32) = G_FADD %1, %0"), None
    fold = [folded("G_FMUL", ZERO, INF), folded("", NAN | 1)]
    c["invalid_extra_payload"] = (), *fold, None


def build():
    c = {}
    for part in (signs, relations, classes, arithmetic, functions):
        part(c)
    return {name: (ids, *live(old, new), want) for name, (ids, old, new, want) in c.items()}


# The expected verdict None: LangRef does not decide it for each target.
OPEN = {
    # The set of extra payloads of a target can depend on the order of the operands.
    "sum_exchanged",
    # A target can have the extra payload 1, and another one does not have it.
    "invalid_extra_payload",
}

# The environment is a condition for a comparison and for arithmetic. The operations on bits do not need it.
NEEDS_ENVIRONMENT = {"swap_olt": True, "add_minus_zero_f32": True, "sqrt_two": True, "class_union": False, "copysign_lower": False}
