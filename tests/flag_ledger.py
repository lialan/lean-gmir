"""The evidence for 29C01 to 29C15. The rows for 29B01 to 29B13 are in float_ledger.py.

    production   pairs of MIR functions with a verdict of `gmir diff`. convert_cases.py, CASES of fastmath_cases.py, and PAIRS of
                 region_fastmath_cases.py
    functions    pairs without an exact production verdict: CHOICES of region_fastmath_cases.py with an execution for each
                 environment of the tests, and `guarded_phi` with a theorem
    licences     pairs of LICENCES of region_fastmath_cases.py that the flags permit
    undecided    the other pairs of LICENCES, OPEN of fastmath_cases.py, forms of GAPS that the import refuses, and pairs of
                 convert_cases.py without a verdict
    mathematics  theorems about values. They are not about a function
    tests        tests against the text of the pin or against a reference
    open         the missing part, with the stage that supplies it

`Ledger` in tests/test_region_fastmath.py tests that each name exists, that each pair has one row, that each flag has a
permitted case, a refused case and a case outside its permission, and that each theorem has an audit of its axioms.
"""
import convert_cases
import fastmath_cases
from region_fastmath_cases import PAIRS

AXIOM_LISTS = ("tests/RegionConvert.lean", "tests/RegionFastMath.lean", "tests/RegionTripFact.lean")
FORMAL_GAPS = tuple(fastmath_cases.GAPS)


ALL = convert_cases.build()
CONVERSIONS = {n: c for n, c in ALL.items() if c[3] in (convert_cases.PROVED, convert_cases.REFUTED)}
UNDECIDED = {n: c for n, c in ALL.items() if n not in CONVERSIONS}


def names(table, *prefixes):
    return [n for n in table if n.startswith(prefixes)]


def row(production=(), functions=(), licences=(), undecided=(), mathematics=(), tests=(), missing=()):
    return dict(production=list(production), functions=list(functions), licences=list(licences), undecided=list(undecided),
                mathematics=list(mathematics), tests=list(tests), open=list(missing))


def flag(item, prefixes=(), functions=(), production=(), undecided=(), **kw):
    """The cases of fastmath_cases.py with a case of the item, the pairs of PAIRS with one of the prefixes, and more."""
    decided, without = ([n for n, c in table.items() if c[0][0].startswith(item + ".")] for table in (fastmath_cases.CASES, fastmath_cases.OPEN))
    return row([*decided, *names(PAIRS, *prefixes), *production], functions, undecided=[*without, *undecided], **kw)


def of(item, *more):
    """The pairs of convert_cases.py with a case of the item, and `more`."""
    return [*(n for n, c in CONVERSIONS.items() if any(x.startswith(item + ".") for x in c[0])), *more]


TABLE = "test_region_convert.Table."
MEANING = "test_region_fastmath.Meaning."

LEDGER = {
    "29C01": row(of("29C01"), mathematics=["trip_region", "FPRound.trip_16_32"]),
    "29C02": row(of("29C02")),
    "29C03": row(of("29C03", "narrow_then_integer"), tests=["test_region_convert.Execution.test_two_roundings"]),
    "29C04": row(of("29C04", "bf16_or_f16"), undecided=["si_through_f64"], mathematics=["truncate_eq", "bfloatTo_eq"],
                 tests=[TABLE + "test_rows", TABLE + "test_f16_overflow", TABLE + "test_bf16_overflow"],
                 missing=["a rule for a conversion that only the new side has"]),
    "29C05": row(of("29C05", "half_i64_value"), mathematics=["saturate"], tests=[TABLE + "test_the_saturating_result_refines_the_ordinary_one"]),
    "29C06": row(of("29C06", "site_and_masks", "site_of_other_value", "mixed_neutral_f32", "mixed_sub_f32", "mixed_neutral_bf16",
                    "mixed_sub_bf16"), undecided=["type_s16", "unused_s16"],
                 mathematics=["fromInteger_eq", "bfloatFrom_eq"], tests=[TABLE + "test_exact_and_rounded_integers"]),
    "29C07": row(of("29C07"), functions=["guarded_phi", "guarded_phi_wide"], undecided=["fact_zext_i32_bf16"],
                 mathematics=["trip_bounded", "trip_width", "trip_masked", "trip_rule", "needs_the_fact"],
                 missing=["an alignment of the two blocks of `guarded_phi`"]),
    "29C08": flag("29C08", ["nnan_"], undecided=["nnan_s16", "nnan_undefined"], mathematics=["guard_select"],
                  tests=[MEANING + "test_arithmetic", MEANING + "test_extrema"]),
    "29C09": flag("29C09", ["ninf_"], ["ninf_result_nnan"], mathematics=["guard_select"], tests=[MEANING + "test_arithmetic"]),
    "29C10": flag("29C10", ["compare_"], ["nsz_divide_scope"], undecided=["nsz_undefined"], mathematics=["flipRun_other", "FPSim.constantMark"],
                  tests=[MEANING + "test_arithmetic", MEANING + "test_fused"]),
    "29C11": flag("29C11", mathematics=["holeRun_idle"],
                  tests=["test_region_fastmath.Import.test_a_licence_of_fmad_is_on_the_product_and_on_the_sum"]),
    "29C12": flag("29C12"),
    "29C13": flag("29C13"),
    # No text of the pin gives an accuracy, so no pair is refused by a theorem.
    "29C14": flag("29C14", undecided=["sine", "sine_afn", "reciprocal_estimate"], missing=["section E: a source for an accuracy limit"]),
    # `ui_nneg` and `nneg_*` are the flag of G_UITOFP. No ID names it, and the import must not drop it.
    "29C15": flag("29C15", ["both_", "one_", "nneg_"], ["nnan_mul_zero"], production=["ui_nneg"],
                  licences=["reassociate_ninf", "reassociate_three", "reciprocal_nnan"],
                  undecided=["ui_flag", "nneg_on_signed", "reassociate_ninf_moved", "reassociate_three_moved", "reciprocal_nnan_moved", *FORMAL_GAPS],
                  mathematics=["holeRun_covers", "FPMark.covers_run", "FPProgram.choose_refines", "FPGuard.convert_signed"],
                  tests=["test_region_fastmath.Execution.test_a_rewrite_does_not_move_a_value_flag",
                         "test_region_fastmath.Import.test_fast_is_the_seven_flags", "test_region_fastmath.Import.test_the_environment",
                         "test_region_fastmath.Import.test_each_flag_is_modeled_or_a_gap"]),
}

# flag -> (a permitted case, the same without the flag or with a flag added, a case outside the permission).
MINIMUM = {
    "nnan": ("nnan_self", "nnan_self_without", "nnan_infinity"),
    "ninf": ("ninf_test", "ninf_test_without", "ninf_is_not_nnan"),
    "nsz": ("nsz_plus_zero", "nsz_plus_zero_without", "nsz_two_uses"),
    "contract": ("fuse", "fuse_without", "fuse_reassociate"),
    "reassoc": ("reassociate", "reassociate_without", "reassociate_outer"),
    "arcp": ("reciprocal", "reciprocal_without", "arcp_approximate"),
    "afn": ("afn_ignored", "afn_added", "afn_other_value"),
    "nneg": ("nneg_signed", "nneg_signed_without", "nneg_add"),
}
