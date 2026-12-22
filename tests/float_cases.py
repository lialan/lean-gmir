"""MIR pairs for 29A01 to 29A08. The expected results come from LangRef.md, before any run.

Each case is (old body, new body, expected, witness). `expected` is True if the new side refines the
old side. `witness` is an input that separates a wrong pair. tests/RegionFloat.lean has one theorem
with the name of each case, about the same two programs.
"""


def narrow(ty, *code, result, wide=None):
    """A function of the low 16 bits of $vgpr0. `result` is a 16-bit register, or `wide` an i32 one."""
    tail = [f"%9:_(i32) = G_ZEXT {result}({ty})", "$vgpr0 = COPY %9(i32)"] if wide is None else [
        f"$vgpr0 = COPY {wide}(i32)"]
    return ["%0:_(i32) = COPY $vgpr0", f"%1:_({ty}) = G_TRUNC %0(i32)", *code, *tail]


def trip(ty):
    """The source of the historical fold: extend to f32, then truncate."""
    return narrow(ty, f"%2:_(f32) = G_FPEXT %1({ty})", f"%3:_({ty}) = G_FPTRUNC %2(f32)", result="%3")


def keep(ty):
    return narrow(ty, result="%1")


def extended(second):
    """The XOR of the bits of two reads of a conversion result. `second` makes a second conversion."""
    other = ["%3:_(f32) = G_FPEXT %1(f16)"] if second else []
    return narrow("f16", "%2:_(f32) = G_FPEXT %1(f16)", *other, "%4:_(i32) = G_BITCAST %2(f32)",
                  f"%5:_(i32) = G_BITCAST {'%3' if second else '%2'}(f32)", "%6:_(i32) = G_XOR %4, %5",
                  result=None, wide="%6")


def zero(text):
    return [f"%0:_(f32) = G_FCONSTANT float {text}", "%1:_(i32) = G_BITCAST %0(f32)", "$vgpr0 = COPY %1(i32)"]


CASES = {
    # 29A05 and 29A08: "Unchanged NaN propagation" permits the operand itself, so the fold is a restriction.
    "trip_f16": (trip("f16"), keep("f16"), True, None),
    "trip_bf16": (trip("bf16"), keep("bf16"), True, None),
    # The other direction can return the preferred NaN, and the source cannot.
    "reverse_f16": (keep("f16"), trip("f16"), False, 0x7C01),
    "reverse_f16_quiet": (keep("f16"), trip("f16"), False, 0x7E01),
    "reverse_bf16": (keep("bf16"), trip("bf16"), False, 0x7F81),
    # 29A06: one execution has one NaN, and two conversions can have two.
    "split_choice": (extended(False), extended(True), False, 0x7C01),
    "merge_choice": (extended(True), extended(False), True, None),
    # 29A07: a sign operation keeps a signaling NaN, and canonicalize does not.
    "double_neg": (narrow("f16", "%2:_(f16) = G_FNEG %1", "%3:_(f16) = G_FNEG %2", result="%3"), keep("f16"), True, None),
    "drop_canonicalize": (narrow("f16", "%2:_(f16) = G_FCANONICALIZE %1", result="%2"), keep("f16"), False, 0x7C01),
    "add_canonicalize": (keep("f16"), narrow("f16", "%2:_(f16) = G_FCANONICALIZE %1", result="%2"), False, 0x7C01),
    "drop_abs": (narrow("f16", "%2:_(f16) = G_FABS %1", result="%2"), keep("f16"), False, 0xFC01),
    # 29A03: the zeros compare equal, and their bits do not.
    "bitcasts": (narrow("f16", "%2:_(i16) = G_BITCAST %1(f16)", "%3:_(f16) = G_BITCAST %2(i16)", result="%3"),
                 keep("f16"), True, None),
    "zero_sign": (zero("0.000000e+00"), zero("-0.000000e+00"), False, 0),
}

# 29A07: the bits of two executions of G_FCANONICALIZE. With one canonical NaN they are equal. Without one,
# each execution has its own sign. No verdict holds for all targets, so this is not a pair of CASES.
CANON_TWICE = narrow("f16", "%2:_(f16) = G_FCANONICALIZE %1", "%3:_(f16) = G_FCANONICALIZE %1",
                     "%4:_(i16) = G_BITCAST %2(f16)", "%5:_(i16) = G_BITCAST %3(f16)", "%6:_(i16) = G_XOR %4, %5",
                     "%7:_(i32) = G_ZEXT %6(i16)", result=None, wide="%7")


def wide(ty, reg, *code, result, out=None):
    """A function from `reg` to `reg`. `%0` is the operand of type `ty`, and `result` has type `out` or `ty`."""
    return [f"%0:_({ty}) = COPY {reg}", *code, f"{reg} = COPY {result}({out or ty})"]


def constant(ty, text):
    return [f"%0:_({ty}) = G_FCONSTANT {text}", f"%1:_(i16) = G_BITCAST %0({ty})", "%2:_(i32) = G_ZEXT %1(i16)",
            "$vgpr0 = COPY %2(i32)"]


def chosen(first, second, last):
    """A select between two f32 values. `first` and `second` change the arms, and `last` the result."""
    lines, arms = ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", "%2:_(i32) = COPY $vgpr2",
                   "%3:_(i1) = G_TRUNC %2(i32)"], ["%0", "%1"]
    for k, op in enumerate((first, second)):
        if op:
            lines.append(f"%{4 + k}:_(f32) = {op} %{k}")
            arms[k] = f"%{4 + k}"
    lines.append(f"%6:_(f32) = G_SELECT %3(i1), {arms[0]}, {arms[1]}")
    if last:
        lines.append(f"%7:_(f32) = {last} %6")
    return [*lines, f"$vgpr0 = COPY {'%7' if last else '%6'}(f32)"]


F32, F64 = ("f32", "$vgpr0"), ("f64", "$vgpr0_vgpr1")
# Functions with bit operations only. They have no choice, so the production path gives a function verdict.
BITS = {
    # LegalizerHelper::lowerFNeg and lowerFAbs.
    "lower_neg_f32": (wide(*F32, "%1:_(f32) = G_FNEG %0", result="%1"),
                      wide(*F32, "%1:_(i32) = G_BITCAST %0(f32)", "%2:_(i32) = G_CONSTANT i32 -2147483648",
                           "%3:_(i32) = G_XOR %1, %2", "%4:_(f32) = G_BITCAST %3(i32)", result="%4"), True),
    "lower_abs_f64": (wide(*F64, "%1:_(f64) = G_FABS %0", result="%1"),
                      wide(*F64, "%1:_(i64) = G_BITCAST %0(f64)", "%2:_(i64) = G_CONSTANT i64 9223372036854775807",
                           "%3:_(i64) = G_AND %1, %2", "%4:_(f64) = G_BITCAST %3(i64)", result="%4"), True),
    "wrong_mask_f64": (wide(*F64, "%1:_(f64) = G_FNEG %0", result="%1"),
                       wide(*F64, "%1:_(i64) = G_BITCAST %0(f64)", "%2:_(i64) = G_CONSTANT i64 2147483648",
                            "%3:_(i64) = G_XOR %1, %2", "%4:_(f64) = G_BITCAST %3(i64)", result="%4"), False),
    "abs_of_neg": (wide(*F32, "%1:_(f32) = G_FNEG %0", "%2:_(f32) = G_FABS %1", result="%2"),
                   wide(*F32, "%1:_(f32) = G_FABS %0", result="%1"), True),
    "neg_of_abs": (wide(*F32, "%1:_(f32) = G_FABS %0", "%2:_(f32) = G_FNEG %1", result="%2"),
                   wide(*F32, "%1:_(f32) = G_FABS %0", result="%1"), False),
    "neg_through_select": (chosen("", "", "G_FNEG"), chosen("G_FNEG", "G_FNEG", ""), True),
    "neg_one_arm": (chosen("", "", "G_FNEG"), chosen("G_FNEG", "", ""), False),
    # 29A02: one constant, two formats, two patterns.
    "one_in_two_formats": (constant("f16", "half 1.0"), constant("bf16", "bfloat 1.0"), False),
    "one_pattern": (constant("f16", "half 1.0"), constant("bf16", "bfloat 7.812500e-03"), None),
    # The quiet bit of a constant is a bit of the function.
    "quiet_constant": (constant("f16", "half +snan(0x1)"), constant("f16", "half +nan(0x1)"), False),
}
# No format, a flag, or an operation of a later stage. Each one must block the function verdict.
GAPS = {
    "neg_s16": (narrow("s16", "%2:_(s16) = G_FNEG %1", "%3:_(s16) = G_FNEG %2", result="%3"), keep("s16")),
    "neg_nofpexcept": (wide(*F32, "%1:_(f32) = nofpexcept G_FNEG %0", "%2:_(f32) = nofpexcept G_FNEG %1", result="%2"),
                       wide(*F32, result="%0")),
    "double_add": (wide(*F32, "%1:_(f32) = G_FNEG %0", "%2:_(f32) = G_FNEG %1", "%3:_(f32) = G_FADD %2, %2", result="%3"),
                   wide(*F32, "%1:_(f32) = G_FADD %0, %0", result="%1")),
}

# 29A08. The bodies of the pair from corpus5/prelegalizer-combiner-fptrunc_fpext, function
# fptrunc_fpext_v2s16_to_v2s32_to_v2s16. `s16` names no format, so the pair has no meaning here.
HISTORY = (["%src:_(<2 x s16>) = COPY $vgpr0", "%fpext:_(<2 x s32>) = G_FPEXT %src(<2 x s16>)",
            "%fptrunc:_(<2 x s16>) = G_FPTRUNC %fpext(<2 x s32>)", "$vgpr0 = COPY %fptrunc(<2 x s16>)"],
           ["%src:_(<2 x s16>) = COPY $vgpr0", "$vgpr0 = COPY %src(<2 x s16>)"])
