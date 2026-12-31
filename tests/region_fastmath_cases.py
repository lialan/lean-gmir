"""More MIR pairs for 29C08 to 29C15 (Phase 2.9, C2), for test_region_fastmath.py. fastmath_cases.py has the acceptance cases of the
ledger, and no pair is in both files. The expected results come from the pinned LangRef.md, "Fast-Math Flags" and "Rewrite-based
flags", before any run.

PAIRS    name -> (old, new, expected). No side has a choice. None means that both sides are one program: a flag has no effect there.
CHOICES  name -> (old, new, expected, witness). A side has arithmetic or `nsz`.
LICENCES name -> (old, new, expected). A side has a rewrite flag. The value flag of a pair `_moved` is on a rewritten instruction.
         None means that the text of the pin gives no permission for it, and that no verdict is expected.
GAPS     name -> (lines, reason). The import stops, so no path can give a verdict.
"""
from arith_site_cases import TRUE, fcmp, fpclass, half_sign, sign, test
from float_site_cases import narrow

FALSE = test("f32", "%9:_(i1) = G_CONSTANT i1 false")
INF = "%4:_(f32) = G_FCONSTANT float 0x7FF0000000000000"


def cmp(p, flags="", a="%2", b="%3", to="%9", ty="f32"):
    return fcmp(ty, p, a, b, to).replace("= G_FCMP", f"= {flags} G_FCMP" if flags else "= G_FCMP")


def unary(op, ty="f32"):
    return sign(ty, f"%9:_({ty}) = {op} %2", result="%9")


def convert(op):
    """An i32 argument and one conversion."""
    return ["%1:_(i32) = COPY $vgpr0", f"%2:_(f32) = {op} %1(i32)", "$vgpr0 = COPY %2(f32)"]


def overflow(flags):
    """Is the f16 value of an i32 number +infinity? The operand is always finite."""
    return ["%1:_(i32) = COPY $vgpr0", f"%2:_(f16) = {flags}G_UITOFP %1(i32)", "%3:_(i1) = G_IS_FPCLASS %2(f16), 512",
            "%4:_(i32) = G_ZEXT %3(i1)", "$vgpr0 = COPY %4(i32)"]


NEVER = ["%1:_(i32) = COPY $vgpr0", "%4:_(i32) = G_CONSTANT i32 0", "$vgpr0 = COPY %4(i32)"]


def select(flags):
    return ["%2:_(f32) = COPY $vgpr0", "%3:_(f32) = COPY $vgpr1", "%0:_(i32) = COPY $vgpr2", "%1:_(i1) = G_TRUNC %0(i32)",
            f"%9:_(f32) = {flags}G_SELECT %1(i1), %2, %3", "$vgpr0 = COPY %9(f32)"]


def two(first, second):
    """Two i1 results of two values."""
    return ["%2:_(f32) = COPY $vgpr0", "%3:_(f32) = COPY $vgpr1", first, "%11:_(i32) = G_ZEXT %5(i1)", second,
            "%12:_(i32) = G_ZEXT %6(i1)", "$vgpr0 = COPY %11(i32)", "$vgpr1 = COPY %12(i32)"]


T5, T6 = "%5:_(i1) = G_CONSTANT i1 true", "%6:_(i1) = G_CONSTANT i1 true"

PAIRS = {
    # 29C08.
    "nnan_ordered": (test("f32", cmp("oeq", "nnan")), test("f32", cmp("ueq")), True),
    "nnan_ordered_without": (test("f32", cmp("oeq")), test("f32", cmp("ueq")), False),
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
    "nnan_select_add": (select(""), select("nnan "), False),
    # bf16 has classes of its own.
    "nnan_bf16": (narrow("bf16", "%2:_(bf16) = nnan G_FNEG %1", result="%2"),
                  narrow("bf16", "%2:_(bf16) = G_FNEG %1", result="%2"), True),
    "nnan_bf16_add": (half_sign("bf16", "%9:_(bf16) = G_FNEG %2", result="%9"),
                      half_sign("bf16", "%9:_(bf16) = nnan G_FNEG %2", result="%9"), False),
    # 29C09.
    "ninf_test_without": (test("f32", INF, cmp("oeq", b="%4")), FALSE, False),
    "ninf_is_not_nnan": (test("f32", cmp("ord", "ninf", b="%2")), TRUE, False),
    "ninf_add": (unary("G_FABS"), unary("ninf G_FABS"), False),
    # A finite operand gives an infinity: 65520 or more in f16. The flag makes that result poison.
    "ninf_convert": (overflow("ninf "), NEVER, True),
    "ninf_convert_without": (overflow(""), NEVER, False),
    "ninf_convert_nnan": (overflow("nnan "), NEVER, False),
    "ninf_convert_add": (overflow(""), overflow("ninf "), False),
    # The control for `nneg_signed` of fastmath_cases.py.
    "nneg_signed_without": (convert("G_UITOFP"), convert("G_SITOFP"), False),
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
ZERO, HUGE = 0, 0x7F7FFFFF


def value(bits):
    return [f"%0:_(f32) = {literal(bits)}", "$vgpr0 = COPY %0(f32)"]


def inverse(flags, **out):
    """1 / (x + +0)."""
    return binary(flags + "G_FADD", ARG0, literal(ZERO), "%5:_(f32) = G_FCONSTANT float 1.0", "%4:_(f32) = G_FDIV %5, %3", second="%4", **out)


CHOICES = {
    # 29C09: finite operands, and an infinity as the result. `nnan` says nothing about it.
    "ninf_result_nnan": (binary("nnan G_FADD", literal(HUGE), literal(HUGE)), value(ZERO), False, 0),
    # 29C10: the division has no flag. The new side returns x, and the inverse of a sum with the other sign.
    "nsz_divide_scope": (inverse("nsz "), inverse("", result="%0"), False, 0x80000000),
    # 29C15: `nnan_nsz_times_zero` of fastmath_cases.py needs the two flags together.
    "nnan_mul_zero": (binary("nnan G_FMUL", ARG0, literal(ZERO)), value(ZERO), False, 0xBF800000),
}


def three(*code):
    return ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", "%2:_(f32) = COPY $vgpr2", *code, "$vgpr0 = COPY %4(f32)"]


def separate(mul="", add=""):
    return three(f"%3:_(f32) = {mul}G_FMUL %0, %1", f"%4:_(f32) = {add}G_FADD %3, %2")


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


def reciprocal(last=""):
    return ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", "%2:_(f32) = G_FCONSTANT float 1.0",
            "%4:_(f32) = G_FDIV %2, %1", f"%5:_(f32) = {last}G_FMUL %0, %4", "$vgpr0 = COPY %5(f32)"]


# 29C15: a value flag and a rewrite flag on one instruction. The value flag is a condition of the ORIGINAL value.
LICENCES = {
    # With the largest number M, (-M + M) + M is M, and -M + (M + M) is an infinity. The new sum has no `ninf`.
    "reassociate_ninf": (left("reassoc ", "reassoc ninf "), right(), True),
    "reassociate_ninf_moved": (left("reassoc ", "reassoc ninf "), right("", "ninf "), None),
    # Three rewrites, one after the other. With x = -M and y = M each original value is finite, and x + (y + y) is an infinity.
    # `nnan` on the second sum: without it, its second calculation has a choice, and the import refuses the last sum (THREE_LOOSE).
    "reassociate_three": (twice("reassoc ", "reassoc nnan ", "reassoc ninf "), nested(), True),
    "reassociate_three_moved": (twice("reassoc ", "reassoc nnan ", "reassoc ninf "), twice_moved(), None),
    # +0 / 2^-149 is +0, and +0 * (1 / 2^-149) is a NaN. The new product has no `nnan`.
    "reciprocal_nnan": (binary("arcp nnan G_FDIV", ARG0, ARG1), reciprocal(), True),
    # With `nnan` on the new product this NaN is poison, and the old value is +0. The other flags are no part of a rewrite permission.
    "reciprocal_nnan_moved": (binary("arcp nnan G_FDIV", ARG0, ARG1), reciprocal("nnan "), False),
}
# The old side of `reassociate_three` without `nnan` (`Flags.loose` in integration/float_flags.py).
THREE_LOOSE = twice("reassoc ", "reassoc ", "reassoc ninf ")
# name -> the arguments for which the original value is a number, and the rewritten value is not.
LOST = {"reassociate_ninf": (0xFF7FFFFF, HUGE, HUGE), "reassociate_three": (0xFF7FFFFF, HUGE, ZERO), "reciprocal_nnan": (ZERO, 1, ZERO)}


def undefined(flags):
    """One register without a value at the two operands. Both operands have one value."""
    return ["%0:_(f32) = IMPLICIT_DEF", f"%1:_(f32) = {flags}G_FSUB %0, %0", "$vgpr0 = COPY %1(f32)"]


def estimate(op):
    return ["%0:_(f32) = COPY $vgpr0", f"%1:_(f32) = {op}", "$vgpr0 = COPY %1(f32)"]


GAPS = {
    "nsz_undefined": (undefined("nsz "), "fp-flags: undefined operand of G_FSUB"),
    "nnan_undefined": (undefined("nnan "), "fp-flags: undefined operand of G_FSUB"),
    "nneg_on_signed": (convert("nneg G_SITOFP"), "fp-flags: nneg on G_SITOFP"),
    "nnan_s16": (half_sign("s16", "%9:_(s16) = nnan G_FNEG %2", result="%9"), "fp-format-unknown"),
    # Section E: an approximation has no meaning here, with or without a flag. The report names its class (float_boundary.py).
    "sine": (estimate("G_FSIN %0"), "fp-approximate: G_FSIN"),
    "sine_afn": (estimate("afn G_FSIN %0"), "fp-approximate: G_FSIN"),
    "reciprocal_estimate": (estimate("G_INTRINSIC intrinsic(@llvm.amdgcn.rcp), %0(f32)"), "fp-approximate: llvm.amdgcn.rcp"),
}
