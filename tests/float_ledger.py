"""The evidence for 29B01 to 29B13. Evidence about functions and evidence about mathematics are separate.

    production   pairs of MIR functions with a verdict of `gmir diff` that strict replay accepts
    functions    pairs of MIR functions with a theorem about the imported programs, for each `FPEnv`. They have no
                 production verdict (WAITS FOR 2.6 C2)
    mathematics  theorems about formats, values and result sets. They are not about a function
    references   tests against a reference that shares no code with the executor
    open         the missing part, with the stage that supplies it

A name in `production` or `functions` is a name of tests/float_site_cases.py, tests/float_arith_cases.py or
tests/fused_cases.py. `Ledger` in tests/test_region_fused.py tests that each name exists, that each pair has one row,
and that each theorem has an audit of its axioms.
"""
from float_arith_cases import ARITH, CLASSES, RELATIONS, SIGNS
from fused_cases import EXTREME_CASES, FUSION_CASES

AXIOM_LISTS = ("tests/RegionFloatSites.lean", "tests/RegionArith.lean", "tests/RegionFused.lean")
C2 = "2.6 C2: production verdict and strict replay for a function with a choice"
SELF = ("self_equal", "self_ordered", "self_not_nan")


def names(table, *prefixes):
    return [n for n in table if n.startswith(prefixes)]


def row(production=(), functions=(), mathematics=(), references=(), missing=()):
    return {"production": list(production), "functions": list(functions), "mathematics": list(mathematics),
            "references": list(references), "open": list(missing)}


def host(kind, *formats):
    return [f"test_region_arith.{kind}.test_{f}" for f in formats]


ARITHMETIC = host("HostArithmetic", "f16", "bf16", "f32", "f64")
ROOTS = host("HostRoot", "f16", "bf16", "f32_and_f64")
FUSED = [f"test_region_fused.HostFused.test_{f}" for f in ("f16", "f32", "f64")]
SHARED = names(FUSION_CASES, "shared_")

LEDGER = {
    "29B01": row([*SIGNS, "lower_neg_f32", "lower_abs_f64", "wrong_mask_f64", "abs_of_neg", "neg_of_abs", "neg_through_select",
                  "neg_one_arm", "double_neg", "drop_abs", "zero_sign"],
                 mathematics=["neg_xor", "abs_and", "FPBits.copy_same", "FPBits.copy_narrow", "FPBits.copy_wide"],
                 references=host("HostCompare", "copysign")),
    "29B02": row([n for n in RELATIONS if n not in SELF],
                 mathematics=["FPBits.order_key", "FPBits.order_units", "FPBits.order_zero", "FPBits.order_neg"],
                 references=host("HostCompare", "predicates", "bfloat_uses_the_upper_half")),
    "29B03": row(SELF, mathematics=["FPFormat.nan_not_equal"], references=host("HostCompare", "predicates"),
                 missing=["2.7: a NaN test in a branch as a fact for another block"]),
    "29B04": row(CLASSES, mathematics=["FPBits.class_neg", "FPBits.class_abs", "FPBits.class_bfloat", "FPFormat.boundary_classes"],
                 references=host("HostCompare", "classes")),
    "29B05": row(functions=names(ARITH, "add_", "sub_", "cancel_"), mathematics=["arithRun_nan_iff", "add_zero_valid", "sub_zero_valid"],
                 references=ARITHMETIC, missing=[C2]),
    "29B06": row(functions=names(ARITH, "mul_", "fold_mul_"), mathematics=["arithRun_nan_iff", "mul_one_valid"],
                 references=ARITHMETIC, missing=[C2]),
    "29B07": row(functions=names(ARITH, "div_", "fold_div_", "fold_third", "truncated_", "reciprocal_"),
                 mathematics=["arithRun_nan_iff", "div_one_valid", "roundQuotient_nearest"], references=ARITHMETIC, missing=[C2]),
    "29B08": row(functions=names(ARITH, "sqrt_", "fold_sqrt_"), mathematics=["rootRun_nan_iff", "rootProxy_order"],
                 references=ROOTS, missing=[C2]),
    # The functions are the folds of the exact and of the rounded results, in the rows above.
    "29B09": row(functions=[], mathematics=["add_values", "mul_values", "div_values", "root_values", "FPFormat.round_units",
                                            "round_pack_half", "round_pack_single", "round_pack_double"],
                 references=[*ARITHMETIC, *ROOTS]),
    "29B10": row(functions=["fuse_to_fma", "fuse_to_fma_f64", "split_fma"], mathematics=["FPFormat.fused_values"],
                 references=FUSED, missing=[C2]),
    "29B11": row(functions=[n for n in FUSION_CASES if n not in (*SHARED, "fuse_to_fma", "fuse_to_fma_f64", "split_fma")],
                 mathematics=["fmaRun_nan_iff", "fmadRun_iff", "FPFormat.equal_values", "FPFormat.overflow_values",
                              "FPFormat.fused_mul", "FPFormat.fused_add"],
                 references=[*FUSED, "test_region_fused.HostFused.test_nan_results"],
                 missing=[C2, "29G: a source for the rounding of G_FMA and G_FMAD in bf16"]),
    "29B12": row(functions=EXTREME_CASES,
                 mathematics=["extremeRun_numbers", "extremeRun_one", "extremeRun_nan_iff", "extremeRun_ieee_quiet",
                              "FPFormat.pick_units", "FPFormat.pick_zeros"],
                 references=[f"test_region_fused.Extrema.test_{t}" for t in ("numbers_f16", "numbers_bf16", "numbers_f32", "numbers_f64",
                                                                             "nans", "extra_payloads")], missing=[C2]),
    "29B13": row(functions=SHARED, mathematics=["fmad_shared_valid", "fmad_fuse_valid"], references=FUSED, missing=[C2]),
}
