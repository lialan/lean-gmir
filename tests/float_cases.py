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

# 29A08. The pair from corpus5/prelegalizer-combiner-fptrunc_fpext, function
# fptrunc_fpext_v2s16_to_v2s32_to_v2s16, without a change. `s16` names no format, so it has no meaning.
HISTORY = (["%src:_(<2 x s16>) = COPY $vgpr0", "%fpext:_(<2 x s32>) = G_FPEXT %src:_(<2 x s16>)",
            "%fptrunc:_(<2 x s16>) = G_FPTRUNC %fpext:_(<2 x s32>)", "$vgpr0 = COPY %fptrunc:_(<2 x s16>)"],
           ["%src:_(<2 x s16>) = COPY $vgpr0", "$vgpr0 = COPY %src:_(<2 x s16>)"])
