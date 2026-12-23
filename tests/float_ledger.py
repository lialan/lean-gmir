"""The evidence for 29B01 to 29B13. Evidence about functions and evidence about mathematics are separate.

    production   pairs of MIR functions with a verdict of `gmir diff` that strict replay accepts
    functions    pairs of MIR functions with a theorem about the imported programs, for each `FPEnv`, and no production
                 verdict. The pairs of ARITH have a verdict and such a theorem
    undecided    pairs of MIR functions without a verdict, because the pin does not decide them
    mathematics  theorems about formats, values and result sets. They are not about a function
    references   tests against a reference that shares no code with the executor
    open         the missing part, with the stage that supplies it

A name in `production` or `functions` is a name of tests/float_site_cases.py, tests/arith_site_cases.py or
tests/float_wide_cases.py. `Ledger` in tests/test_region_fused.py tests that each name exists, that each pair has one row,
and that each theorem has an audit of its axioms.
"""
from arith_site_cases import ARITH, CLASSES, RELATIONS, SIGNS
from float_verdicts import PROVED, REFUTED
import float_wide_cases

AXIOM_LISTS = ("tests/RegionFloatSites.lean", "tests/RegionArithSites.lean", "tests/RegionFused.lean")
WIDE = float_wide_cases.build()
SELF = ("self_equal", "self_ordered", "self_not_nan")


def names(table, *prefixes):
    return [n for n in table if n.startswith(prefixes)]


def wide(item):
    """The pairs of a ledger item in float_wide_cases.py: those with a verdict, and those without one."""
    found = {n: c[3] for n, c in WIDE.items() if any(x.startswith(item + ".") for x in c[0])}
    return dict(production=[n for n, want in found.items() if want in (PROVED, REFUTED)],
                undecided=[n for n, want in found.items() if want is None])


def row(production=(), functions=(), undecided=(), mathematics=(), references=(), missing=()):
    return {"production": list(production), "functions": list(functions), "undecided": list(undecided),
            "mathematics": list(mathematics), "references": list(references), "open": list(missing)}


def host(kind, *formats):
    return [f"test_arith_sites.{kind}.test_{f}" for f in formats]


ARITHMETIC = host("HostArithmetic", "f16", "bf16", "f32", "f64")
ROOTS = host("HostRoot", "f16", "bf16", "f32_and_f64")
FUSED = [f"test_region_fused.HostFused.test_{f}" for f in ("f16", "f32", "f64")]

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
    "29B05": row(names(ARITH, "add_", "sub_", "cancel_"), mathematics=["arithRun_nan_iff", "add_zero_valid", "sub_zero_valid"],
                 references=ARITHMETIC),
    "29B06": row(names(ARITH, "mul_", "fold_mul_"), mathematics=["arithRun_nan_iff", "mul_one_valid"],
                 references=ARITHMETIC),
    "29B07": row(names(ARITH, "div_", "fold_div_", "fold_third", "truncated_", "reciprocal_"),
                 mathematics=["arithRun_nan_iff", "div_one_valid", "roundQuotient_nearest"], references=ARITHMETIC),
    "29B08": row(names(ARITH, "sqrt_", "fold_sqrt_"), mathematics=["rootRun_nan_iff", "rootProxy_order"],
                 references=ROOTS),
    # The functions are the folds of the exact and of the rounded results, in the rows above.
    "29B09": row(functions=[], mathematics=["add_values", "mul_values", "div_values", "root_values", "FPFormat.round_units",
                                            "round_pack_half", "round_pack_single", "round_pack_double"],
                 references=[*ARITHMETIC, *ROOTS]),
    "29B10": row(**wide("29B10"), mathematics=["FPFormat.fused_values"], references=FUSED),
    "29B11": row(**wide("29B11"),
                 mathematics=["fmaRun_nan_iff", "fmadRun_iff", "fmad_steps", "FPFormat.equal_values", "FPFormat.overflow_values",
                              "FPFormat.bfloat_values", "FPFormat.fused_mul", "FPFormat.fused_add"],
                 references=[*FUSED, "test_region_fused.HostFused.test_nan_results"],
                 missing=["29G: a source for the rounding of G_FMA in bf16. A claim holds for the two readings"]),
    "29B12": row(**wide("29B12"),
                 mathematics=["extremeRun_numbers", "extremeRun_one", "extremeRun_nan_iff", "extremeRun_ieee_quiet",
                              "extremeRun_both_iff", "extremeRun_self", "relax_results", "FPFormat.pick_units", "FPFormat.pick_zeros"],
                 references=[f"test_region_fused.Extrema.test_{t}" for t in ("numbers_f16", "numbers_bf16", "numbers_f32", "numbers_f64",
                                                                             "nans", "extra_payloads")]),
    "29B13": row(**wide("29B13"), mathematics=["fmad_steps"], references=FUSED),
}
