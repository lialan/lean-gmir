"""MIR pairs for 29B01 to 29B09. The expected results come from the pinned LangRef.md, before any run.

COMPARE has functions without a choice: name -> (old body, new body, expected). ARITH has functions with an arithmetic operation: name -> (old, new, expected, witness), as CASES in
float_site_cases.py. The production path decides both. tests/RegionArithSites.lean has one theorem with the name of each case of ARITH.
"""
from float_site_cases import F32, F64, keep, narrow, wide

PREDICATES = ("false", "oeq", "ogt", "oge", "olt", "ole", "one", "ord", "uno", "ueq", "ugt", "uge", "ult", "ule",
              "une", "true")


def swapped(p):
    """The predicate for exchanged operands: GT (2) and LT (4) change places."""
    k = PREDICATES.index(p)
    return PREDICATES[k & 9 | (k & 2) << 1 | (k & 4) >> 1]


def inverse(p):
    return PREDICATES[15 - PREDICATES.index(p)]


def test(ty, *code, result="%9"):
    """A function of two values `%2` and `%3` of type `ty`. It returns the i1 value `result` in $vgpr0."""
    if ty in ("f16", "bf16"):
        head = ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", f"%2:_({ty}) = G_TRUNC %0(i32)",
                f"%3:_({ty}) = G_TRUNC %1(i32)"]
    elif ty == "f64":
        # The result has the register of the first operand, because two overlapping registers are a gap.
        return ["%2:_(f64) = COPY $vgpr0_vgpr1", "%3:_(f64) = COPY $vgpr2_vgpr3", *code,
                f"%10:_(i64) = G_ZEXT {result}(i1)", "$vgpr0_vgpr1 = COPY %10(i64)"]
    else:
        head = [f"%2:_({ty}) = COPY $vgpr0", f"%3:_({ty}) = COPY $vgpr1"]
    return [*head, *code, f"%10:_(i32) = G_ZEXT {result}(i1)", "$vgpr0 = COPY %10(i32)"]


def fcmp(ty, p, a="%2", b="%3", to="%9"):
    return f"{to}:_(i1) = G_FCMP floatpred({p}), {a}({ty}), {b}"


def fpclass(ty, mask, a="%2", to="%9"):
    return f"{to}:_(i1) = G_IS_FPCLASS {a}({ty}), {mask}"


def invert(ty, p):
    return test(ty, fcmp(ty, p, to="%5"), "%6:_(i1) = G_CONSTANT i1 true", "%9:_(i1) = G_XOR %5, %6")


def sign(ty, *code, result, other=None):
    """A function of a magnitude `%2` of type `ty` and a sign operand `%3` of type `other`, both f32 or f64."""
    regs = {"f32": "$vgpr0", "f64": "$vgpr0_vgpr1"}
    second = {"f32": "$vgpr2", "f64": "$vgpr2_vgpr3"}
    return [f"%2:_({ty}) = COPY {regs[ty]}", f"%3:_({other or ty}) = COPY {second[other or ty]}", *code,
            f"{regs[ty]} = COPY {result}({ty})"]


def half_sign(ty, *code, result):
    """The same for two 16-bit values."""
    return ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1", f"%2:_({ty}) = G_TRUNC %0(i32)",
            f"%3:_({ty}) = G_TRUNC %1(i32)", *code, f"%10:_(i32) = G_ZEXT {result}({ty})", "$vgpr0 = COPY %10(i32)"]


# LegalizerHelper::lowerFCopySign: the masks, and a shift if the widths are different.
MAGNITUDE32 = ["%20:_(i32) = G_BITCAST %2(f32)", "%21:_(i32) = G_CONSTANT i32 2147483647", "%22:_(i32) = G_AND %20, %21",
               "%23:_(i32) = G_CONSTANT i32 -2147483648"]
JOIN32 = ["%25:_(i32) = G_AND %24, %23", "%26:_(i32) = G_OR %22, %25", "%9:_(f32) = G_BITCAST %26(i32)"]
COPYSIGN = "%9:_({0}) = G_FCOPYSIGN %2, %3({1})"

SIGNS = {
    "copysign_lower": (sign("f32", COPYSIGN.format("f32", "f32"), result="%9"),
                       sign("f32", *MAGNITUDE32, "%24:_(i32) = G_BITCAST %3(f32)", *JOIN32, result="%9"), True),
    "copysign_from_f64": (sign("f32", COPYSIGN.format("f32", "f64"), result="%9", other="f64"),
                          sign("f32", *MAGNITUDE32, "%27:_(i64) = G_BITCAST %3(f64)", "%28:_(i64) = G_CONSTANT i64 32",
                               "%29:_(i64) = G_LSHR %27, %28(i64)", "%24:_(i32) = G_TRUNC %29(i64)", *JOIN32,
                               result="%9", other="f64"), True),
    "copysign_low_half": (sign("f32", COPYSIGN.format("f32", "f64"), result="%9", other="f64"),
                          sign("f32", *MAGNITUDE32, "%27:_(i64) = G_BITCAST %3(f64)", "%24:_(i32) = G_TRUNC %27(i64)",
                               *JOIN32, result="%9", other="f64"), False),
    "copysign_to_f64": (sign("f64", COPYSIGN.format("f64", "f32"), result="%9", other="f32"),
                        sign("f64", "%5:_(f64) = G_FABS %2", "%9:_(f64) = G_FCOPYSIGN %5, %3(f32)", result="%9",
                             other="f32"), True),
    "copysign_dropped": (sign("f32", COPYSIGN.format("f32", "f32"), result="%9"), sign("f32", result="%2"), False),
    "copysign_self": (sign("f32", "%9:_(f32) = G_FCOPYSIGN %2, %2(f32)", result="%9"), sign("f32", result="%2"), True),
    "copysign_negated": (sign("f32", "%5:_(f32) = G_FNEG %3", "%9:_(f32) = G_FCOPYSIGN %2, %5(f32)", result="%9"),
                         sign("f32", COPYSIGN.format("f32", "f32"), result="%9"), False),
    **{f"copysign_{ty}": (half_sign(ty, "%5:_({0}) = G_FNEG %2".format(ty), "%9:_({0}) = G_FCOPYSIGN %5, %3({0})".format(ty),
                                    result="%9"), half_sign(ty, COPYSIGN.format(ty, ty), result="%9"), True)
       for ty in ("f16", "bf16")},
}

NAN_GUARD = ["%5:_(i1) = G_FCMP floatpred(ord), %2(f32), %2", "%6:_(i1) = G_CONSTANT i1 true"]
TRUE = test("f32", "%9:_(i1) = G_CONSTANT i1 true")
PLUS, MINUS = (f"%4:_(f32) = G_FCONSTANT float {x}0.000000e+00" for x in ("", "-"))
RELATIONS = {
    # 29B02: each predicate with exchanged operands, and its inverse.
    **{f"swap_{p}": (test("f32", fcmp("f32", p)), test("f32", fcmp("f32", swapped(p), "%3", "%2")), True)
       for p in PREDICATES[1:15]},
    **{f"not_{p}": (invert("f32", p), test("f32", fcmp("f32", inverse(p))), True) for p in PREDICATES},
    # One relation is different: UNORDERED, then EQ, GT or LT.
    **{f"unordered_{p}": (test("f32", fcmp("f32", p)), test("f32", fcmp("f32", PREDICATES[PREDICATES.index(p) + 8])), False)
       for p in PREDICATES[:8]},
    "equal_is_different": (test("f32", fcmp("f32", "ogt")), test("f32", fcmp("f32", "oge")), False),
    "less_is_different": (test("f32", fcmp("f32", "ord")), test("f32", fcmp("f32", "oge")), False),
    "greater_is_different": (test("f32", fcmp("f32", "ord")), test("f32", fcmp("f32", "ole")), False),
    **{f"swap_{ty}": (test(ty, fcmp(ty, "olt")), test(ty, fcmp(ty, "ogt", "%3", "%2")), True)
       for ty in ("f16", "bf16", "f64")},
    **{f"unordered_{ty}": (test(ty, fcmp(ty, "oeq")), test(ty, fcmp(ty, "ueq")), False) for ty in ("f16", "bf16", "f64")},
    "negated_operands": (test("f32", "%5:_(f32) = G_FNEG %2", "%6:_(f32) = G_FNEG %3", fcmp("f32", "ult", "%5", "%6")),
                         test("f32", fcmp("f32", "ugt")), True),
    # The zeros compare equal, so the sign of a zero operand has no effect. An integer test has one.
    "zero_operand": (test("f32", PLUS, fcmp("f32", "olt", "%2", "%4")), test("f32", MINUS, fcmp("f32", "olt", "%2", "%4")), True),
    "integer_test": (test("f32", PLUS, fcmp("f32", "oeq", "%2", "%4")),
                     test("f32", "%5:_(i32) = G_BITCAST %2(f32)", "%6:_(i32) = G_CONSTANT i32 0",
                          "%9:_(i1) = G_ICMP intpred(eq), %5(i32), %6"), False),
    # 29B03.
    "self_equal": (test("f32", fcmp("f32", "oeq", "%2", "%2")), TRUE, False),
    "self_ordered": (test("f32", fcmp("f32", "oeq", "%2", "%2")), test("f32", fcmp("f32", "ord", "%2", "%2")), True),
    "self_not_nan": (test("f32", *NAN_GUARD, fcmp("f32", "oeq", "%2", "%2", to="%7"),
                          "%9:_(i1) = G_SELECT %5(i1), %7, %6"), TRUE, True),
}

CLASSES = {
    # 29B04: a mask without one class. Bit 0 is a signaling NaN, and bit 9 is positive infinity.
    **{f"class_{k}": (test("f32", fpclass("f32", 1023)), test("f32", fpclass("f32", 1023 ^ 1 << k)), False)
       for k in range(10)},
    **{f"class_{ty}": (test(ty, fpclass(ty, 3)), test(ty, fpclass(ty, 1)), False) for ty in ("f16", "bf16", "f64")},
    **{f"class_nan_{ty}": (test(ty, fpclass(ty, 3)), test(ty, fcmp(ty, "uno", "%2", "%2")), True)
       for ty in ("f16", "bf16", "f32", "f64")},
    "class_zero": (test("f32", fpclass("f32", 96)), test("f32", PLUS, fcmp("f32", "oeq", "%2", "%4")), True),
    "class_negated": (test("f32", "%5:_(f32) = G_FNEG %2", fpclass("f32", 4 + 16 + 256 + 1, "%5")),
                      test("f32", fpclass("f32", 512 + 128 + 8 + 1)), True),
    "class_abs": (test("f32", "%5:_(f32) = G_FABS %2", fpclass("f32", 512, "%5")), test("f32", fpclass("f32", 516)), True),
    "class_union": (test("f32", fpclass("f32", 264, to="%5"), fpclass("f32", 144, to="%6"), "%9:_(i1) = G_OR %5, %6"),
                    test("f32", fpclass("f32", 408)), True),
    "class_inverse": (test("f32", fpclass("f32", 504, to="%5"), "%6:_(i1) = G_CONSTANT i1 true", "%9:_(i1) = G_XOR %5, %6"),
                      test("f32", fpclass("f32", 519)), True),
}
COMPARE = {**SIGNS, **RELATIONS, **CLASSES}

KEYWORD = {"f16": "half", "bf16": "bfloat", "f32": "float", "f64": "double"}


def binary(ty, op, value, back=False):
    """`op` with the operand and the constant `value`."""
    operands = ("%2", "%1") if back else ("%1", "%2")
    if ty in ("f16", "bf16"):
        return narrow(ty, f"%2:_({ty}) = G_FCONSTANT {KEYWORD[ty]} {value}", f"%3:_({ty}) = {op} {', '.join(operands)}",
                      result="%3")
    return wide(*(F32 if ty == "f32" else F64), f"%2:_({ty}) = G_FCONSTANT {KEYWORD[ty]} {value}",
                f"%3:_({ty}) = {op} {', '.join(x.replace('1', '0') for x in operands)}", result="%3")


def same(ty):
    return keep(ty) if ty in ("f16", "bf16") else wide(*(F32 if ty == "f32" else F64), result="%0")


def fold(op, *values):
    """An f16 function without an operand: `op` on constants, or one constant."""
    code = [f"%{2 + k}:_(f16) = G_FCONSTANT half {v}" for k, v in enumerate(values)]
    if op:
        code.append(f"%5:_(f16) = {op} {', '.join(f'%{2 + k}' for k in range(len(values)))}")
    return narrow("f16", *code, result="%5" if op else "%2")


def unary(*ops):
    code = [f"%{k + 2}:_(f16) = {op} %{k + 1}" for k, op in enumerate(ops)]
    return narrow("f16", *code, result=f"%{len(ops) + 1}")


MINUS_ZERO, ZERO, ONE = "-0.000000e+00", "0.000000e+00", "1.000000e+00"
ARITH = {
    # 29B05. "Unchanged NaN propagation" permits the operand, so a NaN operand is not a counterexample.
    **{f"add_neg_zero_{ty}": (binary(ty, "G_FADD", MINUS_ZERO), same(ty), True, None) for ty in ("f16", "bf16", "f32")},
    "sub_zero_f16": (binary("f16", "G_FSUB", ZERO), same("f16"), True, None),
    "add_zero_f16": (binary("f16", "G_FADD", ZERO), same("f16"), False, 0x8000),
    "add_zero_f32": (binary("f32", "G_FADD", ZERO), same("f32"), False, 0x80000000),
    "cancel_f16": (narrow("f16", "%2:_(f16) = G_FSUB %1, %1", result="%2"), fold("", ZERO), False, 0x7C00),
    # 29B06.
    "mul_one_f16": (binary("f16", "G_FMUL", ONE), same("f16"), True, None),
    "mul_one_bf16": (binary("bf16", "G_FMUL", ONE), same("bf16"), True, None),
    "mul_zero_f16": (binary("f16", "G_FMUL", ZERO), fold("", ZERO), False, 0x7C00),
    "mul_zero_sign_f16": (binary("f16", "G_FMUL", ZERO), fold("", ZERO), False, 0xBC00),
    "fold_mul_overflow": (fold("G_FMUL", "0xH7BFF", "2.0"), fold("", "+inf"), True, None),
    "fold_mul_underflow": (fold("G_FMUL", "0xH8001", "0.5"), fold("", MINUS_ZERO), True, None),
    # 29B07. A division by zero is defined.
    "div_one_f16": (binary("f16", "G_FDIV", ONE), same("f16"), True, None),
    "div_one_f32": (binary("f32", "G_FDIV", ONE), same("f32"), True, None),
    "div_self_f16": (narrow("f16", "%2:_(f16) = G_FDIV %1, %1", result="%2"), fold("", ONE), False, 0),
    "fold_div_neg_zero": (fold("G_FDIV", ONE, MINUS_ZERO), fold("", "-inf"), True, None),
    "div_zero_is_not_ub": (fold("G_FDIV", ONE, ZERO), fold("", ZERO), False, 0),
    "fold_third": (fold("G_FDIV", ONE, "3.0"), fold("", "0xH3555"), True, None),
    "truncated_two_thirds": (fold("G_FDIV", "2.0", "3.0"), fold("", "0xH3955"), True, None),
    "reciprocal_f16": (binary("f16", "G_FDIV", "3.0"), binary("f16", "G_FMUL", "0xH3555"), False, 0x3C01),
    # 29B08.
    "sqrt_of_abs": (unary("G_FSQRT"), unary("G_FABS", "G_FSQRT"), False, 0xC400),
    "fold_sqrt_two": (fold("G_FSQRT", "2.0"), fold("", "0xH3DA8"), True, None),
    "fold_sqrt_neg_zero": (fold("G_FSQRT", MINUS_ZERO), fold("", MINUS_ZERO), True, None),
}
