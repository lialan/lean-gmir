"""MIR pairs for 29D01 to 29D04: fixed-length vectors with floating-point lanes.

The expected results come from LangRef.md and GenericOpcode.md at the model pin, before any run. Each case is
(old body, new body, expected). `expected` is True if the new side refines the old side.

`BITS` has functions without a choice. `gmir diff` decides them, and strict replay accepts the evidence. `CHOICES` has
functions with a NaN choice or a rounding. tests/RegionFloatVector.lean has a theorem with the name of each one, for each
`FPEnv`. They also have a function verdict and strict replay. `WITNESS` has an input that separates each wrong pair of
`CHOICES`: location -> value.
"""
V2H, V2B, V2F = ("<2 x f16>", "$vgpr0"), ("<2 x bf16>", "$vgpr0"), ("<2 x f32>", "$vgpr0_vgpr1")
V4H, V4F = ("<4 x f16>", "$vgpr0_vgpr1"), ("<4 x f32>", "$vgpr0_vgpr1_vgpr2_vgpr3")


def unary(shape, *code, result="%1", out=None):
    """A function of the vector `%0`. The result goes to the same register, with the type `out` or the same type."""
    ty, reg = shape
    return [f"%0:_({ty}) = COPY {reg}", *code, f"{reg} = COPY {result}({out or ty})"]


def pair(*code, result):
    """A function of the `<2 x f16>` vectors `%0` and `%1`."""
    return ["%0:_(<2 x f16>) = COPY $vgpr0", "%1:_(<2 x f16>) = COPY $vgpr1", *code, f"$vgpr0 = COPY {result}(<2 x f16>)"]


def chosen(predicate, a, b):
    """`select (fcmp predicate a, b), %0, %1` on `<2 x f16>`."""
    return pair(f"%2:_(<2 x i1>) = G_FCMP floatpred({predicate}), {a}(<2 x f16>), {b}",
                "%3:_(<2 x f16>) = G_SELECT %2(<2 x i1>), %0, %1", result="%3")


def masked(low, high, op="G_XOR"):
    """The bit operation of `LegalizerHelper::lowerFNeg` or `lowerFAbs`: a vector operation with a mask for each lane."""
    return unary(V2H, "%1:_(<2 x i16>) = G_BITCAST %0(<2 x f16>)", f"%2:_(i16) = G_CONSTANT i16 {low}", f"%3:_(i16) = G_CONSTANT i16 {high}",
                 "%4:_(<2 x i16>) = G_BUILD_VECTOR %2(i16), %3(i16)", f"%5:_(<2 x i16>) = {op} %1, %4",
                 "%6:_(<2 x f16>) = G_BITCAST %5(<2 x i16>)", result="%6")


def register_masked(mask, op="G_XOR"):
    """The same bits, through one integer of 32 bits. A poison lane makes the complete integer poison."""
    return unary(V2H, "%1:_(i32) = G_BITCAST %0(<2 x f16>)", f"%2:_(i32) = G_CONSTANT i32 {mask}", f"%3:_(i32) = {op} %1, %2",
                 "%4:_(<2 x f16>) = G_BITCAST %3(i32)", result="%4")


def lanes(*ops):
    """Extract each lane of a `<2 x f32>`, apply `ops[k]` to the lane `k`, and build the vector again."""
    code, last = [], []
    for k, op in enumerate(ops):
        code += [f"%{3 * k + 1}:_(i32) = G_CONSTANT i32 {k}",
                 f"%{3 * k + 2}:_(f32) = G_EXTRACT_VECTOR_ELT %0(<2 x f32>), %{3 * k + 1}(i32)"]
        last.append(f"%{3 * k + 2}")
        if op:
            code.append(f"%{3 * k + 3}:_(f32) = {op} {last[-1]}")
            last[-1] = f"%{3 * k + 3}"
    return unary(V2F, *code, f"%9:_(<2 x f32>) = G_BUILD_VECTOR {last[0]}(f32), {last[1]}(f32)", result="%9")


def shuffled(mask, twice=None):
    code = [f"%1:_(<2 x f16>) = G_SHUFFLE_VECTOR %0(<2 x f16>), %0, shufflemask({mask})"]
    if twice:
        code.append(f"%2:_(<2 x f16>) = G_SHUFFLE_VECTOR %1(<2 x f16>), %1, shufflemask({twice})")
    return unary(V2H, *code, result="%2" if twice else "%1")


def tested(code):
    """The lanes of a test as `<2 x i16>`, in one register."""
    return unary(V2H, code, "%2:_(<2 x i16>) = G_ZEXT %1(<2 x i1>)", result="%2", out="<2 x i16>")


def second(flags, *more, result="%3"):
    """The lane 1 of `flags G_FNEG`. `more` can use the operand `%0`."""
    return ["%0:_(<2 x f32>) = COPY $vgpr0_vgpr1", f"%1:_(<2 x f32>) = {flags}G_FNEG %0", "%2:_(i32) = G_CONSTANT i32 1",
            "%3:_(f32) = G_EXTRACT_VECTOR_ELT %1(<2 x f32>), %2(i32)", *more, f"$vgpr2 = COPY {result}(f32)"]


def blended(code, low, high):
    """`select <low, high>, %8, %9`. `code` makes the two vectors from `%0` and `%1`."""
    return pair(*code, f"%10:_(i1) = G_CONSTANT i1 {low}", f"%11:_(i1) = G_CONSTANT i1 {high}",
                "%12:_(<2 x i1>) = G_BUILD_VECTOR %10(i1), %11(i1)", "%13:_(<2 x f16>) = G_SELECT %12(<2 x i1>), %8, %9", result="%13")


# The lane 0 of `%0` and the lane 1 of `%1`.
BLEND = pair("%2:_(<2 x f16>) = G_SHUFFLE_VECTOR %0(<2 x f16>), %1, shufflemask(0, 3)", result="%2")
POISON = ["%8:_(<2 x f16>) = G_SHUFFLE_VECTOR %0(<2 x f16>), %0, shufflemask(0, undef)",
          "%9:_(<2 x f16>) = G_SHUFFLE_VECTOR %1(<2 x f16>), %1, shufflemask(undef, 1)"]
NAN = ["%5:_(i16) = G_CONSTANT i16 32257", "%6:_(<2 x i16>) = G_BUILD_VECTOR %5(i16), %5(i16)", "%7:_(<2 x f16>) = G_BITCAST %6(<2 x i16>)",
       "%8:_(<2 x f16>) = G_SHUFFLE_VECTOR %0(<2 x f16>), %7, shufflemask(0, 2)",
       "%9:_(<2 x f16>) = G_SHUFFLE_VECTOR %1(<2 x f16>), %7, shufflemask(2, 1)"]
SAME = unary(V2H, result="%0")
BITS = {
    # 29D01, the sign operations and the bits of a vector: LegalizerHelper::lowerFNeg and lowerFAbs.
    # gmir-entry-v2 defines both halves of the physical input. XOR flips both sign bits.
    "neg_by_register": (unary(V2H, "%1:_(<2 x f16>) = G_FNEG %0"), register_masked(-2147450880), True),
    "neg_v2f16": (unary(V2H, "%1:_(<2 x f16>) = G_FNEG %0"), masked(-32768, -32768), True),
    "neg_v2f16_one_lane": (unary(V2H, "%1:_(<2 x f16>) = G_FNEG %0"), masked(0, -32768), False),
    "abs_v2f16": (unary(V2H, "%1:_(<2 x f16>) = G_FABS %0"), masked(32767, 32767, "G_AND"), True),
    "abs_of_neg_v4f32": (unary(V4F, "%1:_(<4 x f32>) = G_FNEG %0", "%2:_(<4 x f32>) = G_FABS %1", result="%2"),
                         unary(V4F, "%1:_(<4 x f32>) = G_FABS %0"), True),
    "neg_of_abs_v4f16": (unary(V4H, "%1:_(<4 x f16>) = G_FABS %0", "%2:_(<4 x f16>) = G_FNEG %1", result="%2"),
                         unary(V4H, "%1:_(<4 x f16>) = G_FABS %0"), False),
    "abs_by_lanes_v2f32": (unary(V2F, "%1:_(<2 x f32>) = G_FABS %0"), lanes("G_FABS", "G_FABS"), True),
    "abs_by_lanes_one_lane": (unary(V2F, "%1:_(<2 x f32>) = G_FABS %0"), lanes("G_FABS", ""), False),
    # 29D01, comparison and selection. The zeros compare equal, and their bits do not.
    "less_is_greater": (chosen("olt", "%0", "%1"), chosen("ogt", "%1", "%0"), True),
    "less_or_equal": (chosen("olt", "%0", "%1"), chosen("ole", "%0", "%1"), False),
    "nan_test_v2f16": (tested("%1:_(<2 x i1>) = G_FCMP floatpred(uno), %0(<2 x f16>), %0"),
                       tested("%1:_(<2 x i1>) = G_IS_FPCLASS %0(<2 x f16>), 3"), True),
    "quiet_test_v2f16": (tested("%1:_(<2 x i1>) = G_FCMP floatpred(uno), %0(<2 x f16>), %0"),
                         tested("%1:_(<2 x i1>) = G_IS_FPCLASS %0(<2 x f16>), 2"), False),
    "copysign_neg_v2f16": (pair("%2:_(<2 x f16>) = G_FNEG %0", "%3:_(<2 x f16>) = G_FCOPYSIGN %2, %1(<2 x f16>)", result="%3"),
                           pair("%2:_(<2 x f16>) = G_FCOPYSIGN %0, %1(<2 x f16>)", result="%2"), True),
    # 29D02: masks, poison and NaN.
    "swap_twice": (shuffled("1, 0", "1, 0"), SAME, True),
    "swap_once": (shuffled("1, 0"), SAME, False),
    "undef_lane_chosen": (shuffled("0, undef"), SAME, True),
    "undef_lane_added": (SAME, shuffled("0, undef"), False),
    "nan_is_a_value": (SAME, unary(V2H, "%1:_(<2 x i1>) = G_FCMP floatpred(uno), %0(<2 x f16>), %0",
                                   "%2:_(f16) = G_FCONSTANT half 0.000000e+00",
                                   "%3:_(<2 x f16>) = G_BUILD_VECTOR %2(f16), %2(f16)",
                                   "%4:_(<2 x f16>) = G_SELECT %1(<2 x i1>), %3, %0", result="%4"), False),
    "drop_nnan_v2f32": (second("nnan "), second(""), True),
    "add_nnan_v2f32": (second(""), second("nnan "), False),
    # The mask <true, false> selects the lane 0 of one vector and the lane 1 of the other one. The two lanes that it does not
    # select are poison or NaN, and have no effect. With the mask <true, true> the lane 1 of the first vector is the result.
    "unselected_poison": (BLEND, blended(POISON, "true", "false"), True),
    "unselected_nan": (BLEND, blended(NAN, "true", "false"), True),
    "unselected_poison_mask": (BLEND, blended(POISON, "true", "true"), False),
    "unselected_nan_mask": (BLEND, blended(NAN, "true", "true"), False),
    # The lane 0 is a NaN and has no reader. With a flag for the complete vector the new side would be correct.
    "nnan_is_for_one_lane": (second("nnan "), second(
        "", "%4:_(i32) = G_CONSTANT i32 0", "%5:_(f32) = G_EXTRACT_VECTOR_ELT %0(<2 x f32>), %4(i32)",
        "%6:_(i1) = G_FCMP floatpred(uno), %5(f32), %5", "%7:_(f32) = G_FCONSTANT float 0.000000e+00",
        "%8:_(f32) = G_SELECT %6(i1), %7, %3", result="%8"), False),
}


def trip(shape, wide):
    """29D04: the source of the historical fold, with a stated format."""
    ty = shape[0]
    return unary(shape, f"%1:_({wide}) = G_FPEXT %0({ty})", f"%2:_({ty}) = G_FPTRUNC %1({wide})", result="%2")


def with_constant(shape, op, *texts):
    """`op %0, c` with one constant for each lane."""
    ty, element = shape[0], shape[0].split()[-1][:-1]
    word = {"f16": "half", "f32": "float"}[element]
    rows = [f"%{k + 1}:_({element}) = G_FCONSTANT {word} {t}" for k, t in enumerate(texts)]
    args = ", ".join(f"%{k + 1}({element})" for k in range(len(texts)))
    return unary(shape, *rows, f"%8:_({ty}) = G_BUILD_VECTOR {args}", f"%9:_({ty}) = {op} %0, %8", result="%9")


def splat(count, fold=False, turned=False):
    """29D03: `$vgpr0` as f16 is extended and copied to two lanes. `count` 2 gives each lane its own conversion.

    `fold` puts the extension and the truncation of 29A08 before it, and `turned` two sign changes behind it. So a function
    with both has a changed region that makes the NaN, and another one that reads it in both lanes.
    """
    before = ["%2:_(f32) = G_FPEXT %1(f16)", "%3:_(f16) = G_FPTRUNC %2(f32)"] if fold else []
    x = "%3" if fold else "%1"
    more = [f"%5:_(f32) = G_FPEXT {x}(f16)"] if count == 2 else []
    return ["%0:_(i32) = COPY $vgpr0", "%1:_(f16) = G_TRUNC %0(i32)", *before, f"%4:_(f32) = G_FPEXT {x}(f16)", *more,
            f"%6:_(<2 x f32>) = G_BUILD_VECTOR %4(f32), {'%5' if count == 2 else '%4'}(f32)",
            *(["%7:_(<2 x f32>) = G_FNEG %6", "%8:_(<2 x f32>) = G_FNEG %7"] if turned else []),
            f"$vgpr0_vgpr1 = COPY {'%8' if turned else '%6'}(<2 x f32>)"]


SAME_B, SAME4 = unary(V2B, result="%0"), unary(V4F, result="%0")
CHOICES = {
    # 29D01: conversion, multiplication and addition on two and four lanes.
    "mul_one_v2f16": (with_constant(V2H, "G_FMUL", "1.000000e+00", "1.000000e+00"), SAME, True),
    "mul_one_lane_two": (with_constant(V2H, "G_FMUL", "1.000000e+00", "2.000000e+00"), SAME, False),
    "add_zero_v4f32": (with_constant(V4F, "G_FADD", *["-0.000000e+00"] * 4), SAME4, True),
    # +0 is not the neutral element: -0 + +0 = +0. Only the lane 2 is wrong.
    "add_zero_lane_two": (with_constant(V4F, "G_FADD", "-0.000000e+00", "-0.000000e+00", "0.000000e+00", "-0.000000e+00"),
                          SAME4, False),
    # 29D03: one choice for two lanes, and a choice for each lane.
    "splat_split": (splat(1), splat(2), False),
    "splat_merge": (splat(2), splat(1), True),
    "splat_after_trip": (splat(1, fold=True), splat(1), True),
    "splat_split_after_trip": (splat(1, fold=True), splat(2), False),
    # Two regions change: the one that makes the value, and the one that copies it. The proof has a part for each region.
    "splat_two_regions": (splat(1, fold=True, turned=True), splat(1), True),
    "splat_two_regions_split": (splat(1, fold=True, turned=True), splat(2), False),
    # 29D04: the historical fold, in both directions and in both 16-bit formats.
    "history_f16": (trip(V2H, "<2 x f32>"), SAME, True),
    "history_f16_reverse": (SAME, trip(V2H, "<2 x f32>"), False),
    "history_bf16": (trip(V2B, "<2 x f32>"), SAME_B, True),
    "history_bf16_reverse": (SAME_B, trip(V2B, "<2 x f32>"), False),
}
WITNESS = {
    "mul_one_lane_two": {"$vgpr0": [0x3C00, 0x3C00]},
    "add_zero_lane_two": {"$vgpr0_vgpr1_vgpr2_vgpr3": [0x80000000] * 4},
    "splat_split": {"$vgpr0": 0x7C01},
    "splat_split_after_trip": {"$vgpr0": 0x7C01},
    "splat_two_regions_split": {"$vgpr0": 0x7C01},
    "history_f16_reverse": {"$vgpr0": [0x3C00, 0x7C01]},
    "history_bf16_reverse": {"$vgpr0": [0x3F80, 0x7F81]},
}
# 29D04: the counterexample of an earlier tool for the historical pair, in corpus5/prelegalizer-combiner-fptrunc_fpext:
# the lane 0 of the operand, the result that the tool gave to the source, and the result of the target.
OLD_VERDICT = 0x7C01, 0x7E01, 0x7C01
# The first lane in which the results differ, for each wrong pair with a vector result. The other lanes agree.
WRONG_LANE = {"neg_v2f16_one_lane": 0, "abs_by_lanes_one_lane": 1, "mul_one_lane_two": 1, "add_zero_lane_two": 2}

# The AND form is also valid at defined entry but still lacks a function proof.
OPEN = {
    "abs_by_register": (unary(V2H, "%1:_(<2 x f16>) = G_FABS %0"), register_masked(2147450879, "G_AND")),
}
REGISTER_FORMS = {"neg_by_register": BITS["neg_by_register"][:2], **OPEN}

# Forms without a meaning. Each one must prevent a verdict, and the reason is a part of the message of the reader.
GAPS = {
    "no_format": (trip(("<2 x s16>", "$vgpr0"), "<2 x s32>"), "fp-format-unknown"),
    "two_formats": (["%0:_(<2 x f16>) = COPY $vgpr0", "%1:_(<2 x bf16>) = COPY $vgpr1",
                     "%2:_(<4 x f16>) = G_CONCAT_VECTORS %0(<2 x f16>), %1(<2 x bf16>)", "$vgpr0_vgpr1 = COPY %2(<4 x f16>)"],
                    "fp-operand"),
    "build_other_format": (["%0:_(i32) = COPY $vgpr0", "%1:_(bf16) = G_TRUNC %0(i32)",
                            "%2:_(<2 x f16>) = G_BUILD_VECTOR %1(bf16), %1(bf16)", "$vgpr0 = COPY %2(<2 x f16>)"], "fp-operand"),
    "integer_add": (unary(V2H, "%1:_(<2 x f16>) = G_ADD %0, %0"), "fp-operand"),
    "reduction": (["%0:_(<2 x f32>) = COPY $vgpr0_vgpr1", "%1:_(f32) = G_VECREDUCE_FADD %0(<2 x f32>)", "$vgpr0 = COPY %1(f32)"],
                  "fp-boundary"),
    "undefined_operand": (unary(V2H, "%1:_(<2 x f16>) = G_FNEG undef %0(<2 x f16>)"), "unmodeled-opcode"),
}
