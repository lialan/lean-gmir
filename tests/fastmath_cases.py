"""MIR pairs for 29C08 to 29C15 (Phase 2.9, C2). The expected results come from the pinned LangRef.md,
"Fast-Math Flags" and "Rewrite-based flags", before any run.

PAIRS    name -> (old, new, expected). No side has a choice, so the production path gives the function verdict.
         None means that both sides are one program: a flag has no effect there.
CHOICES  name -> (old, new, expected, witness). A side has arithmetic or `nsz`. The claim is `FPProgram.Refines`
         or `FPProgram.Refuted`. The production verdict WAITS FOR 2.6 C2.
LICENCES name -> (old, new, expected). A side has a rewrite flag. The claim is `Licence.Permitted` or
         `Licence.Forbidden` of GMIR/FPLicence.lean. None means that the text of the pin does not decide it.
GAPS     name -> (lines, reason). The import stops, so no path can give a verdict.

tests/RegionFastMath.lean has one theorem for each name of CHOICES and for each decided name of LICENCES.
"""
from float_arith_cases import TRUE, fcmp, fpclass, half_sign, sign, test
from float_site_cases import F32, narrow, wide

FALSE = test("f32", "%9:_(i1) = G_CONSTANT i1 false")
INF = "%4:_(f32) = G_FCONSTANT float 0x7FF0000000000000"
ONE_INPUT = ("f32", "$vgpr0")
FAST_WORDS = "nnan ninf nsz arcp contract afn reassoc "


def cmp(p, flags="", a="%2", b="%3", to="%9", ty="f32"):
    return fcmp(ty, p, a, b, to).replace("= G_FCMP", f"= {flags} G_FCMP" if flags else "= G_FCMP")


def unary(op, ty="f32"):
    return sign(ty, f"%9:_({ty}) = {op} %2", result="%9")


def convert(op, code=(), result="%2", ty="f32", v=32):
    """An i32 argument, one conversion `%2`, and more code."""
    leave = [f"$vgpr0 = COPY {result}({ty})"] if ty == "f32" else [f"%8:_(i32) = G_ZEXT {result}({ty})", "$vgpr0 = COPY %8(i32)"]
    return ["%1:_(i32) = COPY $vgpr0", f"%2:_({ty}) = {op} %1(i32)", *code, *leave]


def overflow(flags):
    """Is the f16 value of an i32 number +infinity? The operand is always finite."""
    return ["%1:_(i32) = COPY $vgpr0", f"%2:_(f16) = {flags}G_UITOFP %1(i32)", "%3:_(i1) = G_IS_FPCLASS %2(f16), 512",
            "%4:_(i32) = G_ZEXT %3(i1)", "$vgpr0 = COPY %4(i32)"]


NEVER = ["%1:_(i32) = COPY $vgpr0", "%4:_(i32) = G_CONSTANT i32 0", "$vgpr0 = COPY %4(i32)"]


def select(flags, second="%3"):
    return ["%2:_(f32) = COPY $vgpr0", "%3:_(f32) = COPY $vgpr1", "%0:_(i32) = COPY $vgpr2", "%1:_(i1) = G_TRUNC %0(i32)",
            "%5:_(f32) = G_FCONSTANT float f0x7FC00000", f"%9:_(f32) = {flags}G_SELECT %1(i1), %2, {second}", "$vgpr0 = COPY %9(f32)"]


FIRST = ["%2:_(f32) = COPY $vgpr0", "$vgpr0 = COPY %2(f32)"]


def two(first, second):
    """Two i1 results of two values."""
    return ["%2:_(f32) = COPY $vgpr0", "%3:_(f32) = COPY $vgpr1", first, "%11:_(i32) = G_ZEXT %5(i1)", second,
            "%12:_(i32) = G_ZEXT %6(i1)", "$vgpr0 = COPY %11(i32)", "$vgpr1 = COPY %12(i32)"]


T5, T6 = "%5:_(i1) = G_CONSTANT i1 true", "%6:_(i1) = G_CONSTANT i1 true"

PAIRS = {
    # 29C08. The operands of a comparison with `nnan` are not NaNs, or the result is poison.
    "nnan_self": (test("f32", cmp("oeq", "nnan", b="%2")), TRUE, True),
    "nnan_self_without": (test("f32", cmp("oeq", b="%2")), TRUE, False),
    "nnan_drop": (test("f32", cmp("olt", "nnan")), test("f32", cmp("olt")), True),
    # The new side adds the assumption. The old one permits a NaN.
    "nnan_add": (test("f32", cmp("olt")), test("f32", cmp("olt", "nnan")), False),
    "nnan_ordered": (test("f32", cmp("oeq", "nnan")), test("f32", cmp("ueq")), True),
    "nnan_ordered_without": (test("f32", cmp("oeq")), test("f32", cmp("ueq")), False),
    # `nnan` says nothing about an infinity.
    "nnan_is_not_ninf": (test("f32", INF, cmp("oeq", "nnan", b="%4")), FALSE, False),
    # The flag is a promise of one instruction, and not of the value %2.
    "nnan_other_use": (two(cmp("oeq", "nnan", b="%2", to="%5"), cmp("oeq", b="%2", to="%6")), two(T5, T6), False),
    "nnan_both_uses": (two(cmp("oeq", "nnan", b="%2", to="%5"), cmp("oeq", "nnan", b="%2", to="%6")), two(T5, T6), True),
    "nnan_neg_drop": (unary("nnan G_FNEG"), unary("G_FNEG"), True),
    "nnan_neg_add": (unary("G_FNEG"), unary("nnan G_FNEG"), False),
    "nnan_abs_add_f64": (unary("G_FABS", "f64"), unary("nnan G_FABS", "f64"), False),
    # Each operand counts, also the one that gives only a sign.
    "nnan_copysign_add": (sign("f32", "%5:_(f32) = nnan G_FABS %2", "%9:_(f32) = G_FCOPYSIGN %5, %3(f32)", result="%9"),
                          sign("f32", "%5:_(f32) = nnan G_FABS %2", "%9:_(f32) = nnan G_FCOPYSIGN %5, %3(f32)", result="%9"),
                          False),
    # The result of a select counts, and the other arm does not.
    "nnan_select_arm": (select("nnan ", "%5"), FIRST, True),
    "nnan_select_arm_without": (select("", "%5"), FIRST, False),
    "nnan_select_add": (select(""), select("nnan "), False),
    # bf16 has classes of its own.
    "nnan_bf16": (narrow("bf16", "%2:_(bf16) = nnan G_FNEG %1", result="%2"),
                  narrow("bf16", "%2:_(bf16) = G_FNEG %1", result="%2"), True),
    "nnan_bf16_add": (half_sign("bf16", "%9:_(bf16) = G_FNEG %2", result="%9"),
                      half_sign("bf16", "%9:_(bf16) = nnan G_FNEG %2", result="%9"), False),
    # 29C09.
    "ninf_test": (test("f32", INF, cmp("oeq", "ninf", b="%4")), FALSE, True),
    "ninf_test_without": (test("f32", INF, cmp("oeq", b="%4")), FALSE, False),
    "ninf_is_not_nnan": (test("f32", cmp("ord", "ninf", b="%2")), TRUE, False),
    "ninf_add": (unary("G_FABS"), unary("ninf G_FABS"), False),
    # A finite operand gives an infinity: 65520 or more in f16. The flag makes that result poison.
    "ninf_overflow": (overflow("ninf "), NEVER, True),
    "ninf_overflow_without": (overflow(""), NEVER, False),
    "ninf_overflow_nnan": (overflow("nnan "), NEVER, False),
    "ninf_overflow_add": (overflow(""), overflow("ninf "), False),
    # `nneg` on G_UITOFP.
    "nneg_to_signed": (convert("nneg G_UITOFP"), convert("G_SITOFP"), True),
    "nneg_to_signed_without": (convert("G_UITOFP"), convert("G_SITOFP"), False),
    "nneg_add": (convert("G_UITOFP"), convert("nneg G_UITOFP"), False),
    # 29C15. Two flags are two conditions. One of them does not give the other one.
    "both_drop": (unary("nnan ninf G_FNEG"), unary("ninf G_FNEG"), True),
    "both_replaced": (unary("nnan G_FNEG"), unary("ninf G_FNEG"), False),
    "both_finite": (test("f32", "%5:_(f32) = nnan ninf G_FABS %2", fpclass("f32", 504, "%5")), TRUE, True),
    "one_finite": (test("f32", "%5:_(f32) = nnan G_FABS %2", fpclass("f32", 504, "%5")), TRUE, False),
    # LangRef.md, `fcmp`: these flags have no effect on a comparison.
    "compare_without_effect": (test("f32", cmp("olt")), test("f32", cmp("olt", "nsz arcp contract afn")), None),
    # `nsz` does not change a comparison, so the zeros stay equal and a NaN stays unordered.
    "compare_nsz_self": (test("f32", cmp("oeq", "nsz", b="%2")), TRUE, False),
}


def binary(op, x, y, *more, result="%3", second=None):
    """An operation on `%0` and `%1`. `x` and `y` define them, or read an argument."""
    out = [f"$vgpr0 = COPY {result}(f32)"] + ([f"$vgpr1 = COPY {second}(f32)"] if second else [])
    return [f"%0:_(f32) = {x}", f"%1:_(f32) = {y}", f"%3:_(f32) = {op} %0, %1", *more, *out]


def literal(bits):
    return f"G_FCONSTANT float f0x{bits:08X}"


ARG0, ARG1 = "COPY $vgpr0", "COPY $vgpr1"
ZERO, HUGE, PINF, MINF = 0, 0x7F7FFFFF, 0x7F800000, 0xFF800000
SAME = ["%0:_(f32) = COPY $vgpr0", "$vgpr0 = COPY %0(f32)"]


def value(bits):
    return [f"%0:_(f32) = {literal(bits)}", "$vgpr0 = COPY %0(f32)"]


ONE = "%5:_(f32) = G_FCONSTANT float 1.0"


def inverse(flags, **out):
    """1 / (x + +0)."""
    return binary(flags + "G_FADD", ARG0, literal(ZERO), ONE, "%4:_(f32) = G_FDIV %5, %3", **out)


def negated(old):
    """The pair (y, -y) for y = x + +0. The new side has the sign of `nsz` in one of its two values only."""
    if old:
        return binary("nsz G_FADD", ARG0, literal(ZERO), "%4:_(f32) = G_FNEG %3", second="%4")
    return binary("G_FADD", ARG0, literal(ZERO), "%4:_(f32) = G_FNEG %3", result="%0", second="%4")


INVERSE = ["%0:_(f32) = COPY $vgpr0", ONE, "%4:_(f32) = G_FDIV %5, %0", "$vgpr0 = COPY %4(f32)"]
CHOICES = {
    # 29C08: the result counts too. No operand is a NaN.
    "nnan_result": (binary("nnan G_FADD", literal(PINF), literal(MINF)), value(ZERO), True, None),
    "nnan_result_without": (binary("G_FADD", literal(PINF), literal(MINF)), value(ZERO), False, 0),
    "nnan_drop_add": (binary("nnan G_FADD", ARG0, ARG1), binary("G_FADD", ARG0, ARG1), True, None),
    "nnan_add_add": (binary("G_FADD", ARG0, ARG1), binary("nnan G_FADD", ARG0, ARG1), False, 0x7FC00000),
    # 29C09: finite operands, and an infinity as the result.
    "ninf_result": (binary("ninf G_FADD", literal(HUGE), literal(HUGE)), value(ZERO), True, None),
    "ninf_result_without": (binary("G_FADD", literal(HUGE), literal(HUGE)), value(ZERO), False, 0),
    "ninf_result_nnan": (binary("nnan G_FADD", literal(HUGE), literal(HUGE)), value(ZERO), False, 0),
    # 29C10. The control without the flag is `add_zero_f32` of float_arith_cases.py.
    "nsz_add_zero": (binary("nsz G_FADD", ARG0, literal(ZERO)), SAME, True, None),
    "nsz_add_zero_without": (binary("G_FADD", ARG0, literal(ZERO)), SAME, False, 0x80000000),
    "nsz_drop": (binary("nsz G_FADD", ARG0, ARG1), binary("G_FADD", ARG0, ARG1), True, None),
    "nsz_added": (binary("G_FADD", ARG0, literal(0x80000000)), binary("nsz G_FADD", ARG0, literal(0x80000000)), False,
                  0x80000000),
    # `nsz` does not exclude a NaN: infinity * 0.
    "nsz_mul_zero": (binary("nsz G_FMUL", ARG0, literal(ZERO)), value(ZERO), False, PINF),
    # One execution has one sign, and each user of the result sees it.
    "nsz_scope": (negated(True), negated(False), False, 0x80000000),
    # A division sees the sign: 1 / -0 is -infinity. The sign of the sum is free, so the sign of the infinity is free too.
    "nsz_divide": (inverse("nsz ", result="%4"), INVERSE, True, None),
    "nsz_divide_without": (inverse("", result="%4"), INVERSE, False, 0x80000000),
    # The division has no flag. The new side returns x, and the inverse of a sum with the other sign.
    "nsz_divide_scope": (inverse("nsz ", second="%4"), inverse("", result="%0", second="%4"), False, 0x80000000),
    # 29C15: the two flags together permit the fold that neither one permits.
    "nnan_nsz_mul_zero": (binary("nnan nsz G_FMUL", ARG0, literal(ZERO)), value(ZERO), True, None),
    "nnan_mul_zero": (binary("nnan G_FMUL", ARG0, literal(ZERO)), value(ZERO), False, 0xBF800000),
}


def three(*code, result="%4"):
    return ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", "%2:_(f32) = COPY $vgpr2", *code,
            f"$vgpr0 = COPY {result}(f32)"]


def separate(mul="", add=""):
    return three(f"%3:_(f32) = {mul}G_FMUL %0, %1", f"%4:_(f32) = {add}G_FADD %3, %2")


def fused(flags=""):
    return three(f"%4:_(f32) = {flags}G_FMA %0, %1, %2")


def left(inner="", outer=""):
    return three(f"%3:_(f32) = {inner}G_FADD %0, %1", f"%4:_(f32) = {outer}G_FADD %3, %2")


def right(inner="", outer=""):
    return three(f"%3:_(f32) = {inner}G_FADD %1, %2", f"%4:_(f32) = {outer}G_FADD %0, %3")


def twice(first="", second="", third=""):
    """((x + y) + y) + x."""
    return ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", f"%2:_(f32) = {first}G_FADD %0, %1",
            f"%3:_(f32) = {second}G_FADD %2, %1", f"%4:_(f32) = {third}G_FADD %3, %0", "$vgpr0 = COPY %4(f32)"]


def nested():
    """x + (y + (y + x))."""
    return ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", "%2:_(f32) = G_FADD %1, %0", "%3:_(f32) = G_FADD %1, %2",
            "%4:_(f32) = G_FADD %0, %3", "$vgpr0 = COPY %4(f32)"]


def twice_moved():
    """(x + (y + y)) + x, with `ninf` on the last sum. Its operand is a rewritten value."""
    return ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", "%2:_(f32) = G_FADD %1, %1", "%3:_(f32) = G_FADD %0, %2",
            "%4:_(f32) = ninf G_FADD %3, %0", "$vgpr0 = COPY %4(f32)"]


def divide(flags=""):
    return binary(f"{flags}G_FDIV", ARG0, ARG1)


def reciprocal(first="", last=""):
    return ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", "%2:_(f32) = G_FCONSTANT float 1.0",
            f"%4:_(f32) = {first}G_FDIV %2, %1", f"%5:_(f32) = {last}G_FMUL %0, %4", "$vgpr0 = COPY %5(f32)"]


def root(flags=""):
    return ["%0:_(f32) = COPY $vgpr0", f"%1:_(f32) = {flags}G_FSQRT %0", "$vgpr0 = COPY %1(f32)"]


C, R, A, N = "contract ", "reassoc ", "arcp ", "afn "
LICENCES = {
    # 29C11, with the operands of 29B10.
    "fuse": (separate(C, C), fused(), True),
    "fuse_keeps_flag": (separate(C, C), fused(C), True),
    "fuse_without": (separate(), fused(), False),
    "fuse_only_mul": (separate(C, ""), fused(), False),
    "fuse_only_add": (separate("", C), fused(), False),
    # The permission is not an obligation.
    "fuse_not_required": (separate(C, C), separate(), True),
    # The new side permits a fusion that the old one does not.
    "contract_added": (separate(), separate(C, C), False),
    "contract_is_not_reassoc": (left(C, C), right(C, C), False),
    # 29C12: (2^24 + 1) - 2^24 is 0 and 2^24 + (1 - 2^24) is 1.
    "reassociate": (left(R, R), right(), True),
    "reassociate_without": (left(), right(), False),
    "reassoc_not_required": (left(R, R), left(), True),
    # One instruction has the flag. The text has no list of the expressions of one instruction.
    "reassociate_one_flag": (left("", R), right(), None),
    # 29C13.
    "reciprocal": (divide(A), reciprocal(), True),
    "reciprocal_without": (divide(), reciprocal(), False),
    "arcp_not_required": (divide(A), divide(), True),
    # `arcp` names two equivalences and no error limit. The wrong product has no permission that this model states.
    "arcp_other_value": (binary("arcp G_FDIV", ARG0, literal(0x40400000)), binary("G_FMUL", ARG0, literal(0x3EAAAAAA)), None),
    # 29C14: no text of the pin gives an accuracy. The flag can only be ignored.
    "afn_not_used": (root(N), root(), True),
    "afn_other_value": (binary("afn G_FDIV", ARG0, ARG1), reciprocal(), None),
    "afn_added": (root(), root(N), None),
    # 29C15: flags of two instructions do not add up.
    "no_union": (separate(C, A), fused(), False),
    "intersection": (separate(C + A, C + R), fused(C), True),
    # 29C15: a value flag and a rewrite flag on one instruction. The value flag is a condition of the ORIGINAL value.
    "fuse_fast": (separate(FAST_WORDS, FAST_WORDS), fused(), True),
    # With the largest number M, (-M + M) + M is M, and -M + (M + M) is an infinity. The new sum has no `ninf`.
    "reassociate_ninf": (left(R, R + "ninf "), right(), True),
    "reassociate_ninf_moved": (left(R, R + "ninf "), right("", "ninf "), None),
    # Three rewrites, one after the other. With x = -M and y = M each original value is finite, and x + (y + y) is an infinity.
    "reassociate_three": (twice(R, R, R + "ninf "), nested(), True),
    "reassociate_three_moved": (twice(R, R, R + "ninf "), twice_moved(), None),
    # +0 / 2^-149 is +0, and +0 * (1 / 2^-149) is a NaN. The new product has no `nnan`.
    "reciprocal_nnan": (divide(A + "nnan "), reciprocal(), True),
    "reciprocal_nnan_moved": (divide(A + "nnan "), reciprocal("", "nnan "), None),
}


# name -> the arguments for which the original value is a number, and the rewritten value is not.
LOST = {"reassociate_ninf": (0xFF7FFFFF, HUGE, HUGE), "reassociate_three": (0xFF7FFFFF, HUGE, ZERO), "reciprocal_nnan": (ZERO, 1, ZERO)}


def undefined(flags):
    """One register without a value at the two operands. Both operands have one value."""
    return ["%0:_(f32) = IMPLICIT_DEF", f"%1:_(f32) = {flags}G_FSUB %0, %0", "$vgpr0 = COPY %1(f32)"]


def estimate(op):
    return ["%0:_(f32) = COPY $vgpr0", f"%1:_(f32) = {op}", "$vgpr0 = COPY %1(f32)"]


GAPS = {
    "reassoc_compare": (test("f32", cmp("oeq", "reassoc")), "fp-flags: reassoc on G_FCMP"),
    "nofpexcept": (binary("nofpexcept G_FADD", ARG0, ARG1), "fp-flags: nofpexcept on G_FADD"),
    "nsz_minnum": (binary("nsz G_FMINNUM", ARG0, ARG1), "fp-flags: nsz on G_FMINNUM"),
    "nsz_select": (select("nsz "), "fp-flags: nsz on G_SELECT"),
    "nnan_fmad": (three("%4:_(f32) = nnan G_FMAD %0, %1, %2"), "fp-flags: nnan on G_FMAD"),
    "nsz_undefined": (undefined("nsz "), "fp-flags: undefined operand of G_FSUB"),
    "nnan_undefined": (undefined("nnan "), "fp-flags: undefined operand of G_FSUB"),
    "nneg_signed": (convert("nneg G_SITOFP"), "fp-flags: nneg on G_SITOFP"),
    "nnan_s16": (half_sign("s16", "%9:_(s16) = nnan G_FNEG %2", result="%9"), "fp-format-unknown"),
    # Section E: an approximation has no meaning here, with or without a flag.
    "sine": (estimate("G_FSIN %0"), "fp-boundary: G_FSIN"),
    "sine_afn": (estimate("afn G_FSIN %0"), "fp-boundary: G_FSIN"),
    "reciprocal_estimate": (estimate("G_INTRINSIC intrinsic(@llvm.amdgcn.rcp), %0(f32)"), "llvm.amdgcn.rcp"),
}

__all__ = ["CHOICES", "F32", "FAST_WORDS", "GAPS", "LICENCES", "LOST", "PAIRS", "wide"]
