"""The evidence for 29C01 to 29C15. The rows for 29B01 to 29B13 are in float_ledger.py.

    production   pairs of MIR functions with a verdict of `gmir diff`. PAIRS of convert_cases.py and fastmath_cases.py
    functions    pairs with a theorem about the imported programs, for each `FPEnv`: CASES of convert_cases.py, CHOICES
                 of fastmath_cases.py, and `guarded_trip`. They have no production verdict
    licences     pairs of LICENCES of fastmath_cases.py with `Licence.Permitted` or `Licence.Forbidden`
    undecided    pairs of LICENCES without a claim, and forms of GAPS that the import refuses
    mathematics  theorems about values. They are not about a function
    tests        tests against the text of the pin or against a reference
    open         the missing part, with the stage that supplies it

`Ledger` in tests/test_region_fastmath.py tests that each name exists, that each pair has one row, that each flag has a
permitted case, a refused case and a case outside its permission, and that each theorem has an audit of its axioms.
"""
from convert_cases import CASES as ROUNDINGS, PAIRS as CONVERSIONS
from fastmath_cases import CHOICES, PAIRS

AXIOM_LISTS = ("tests/RegionConvert.lean", "tests/RegionFastMath.lean", "tests/RegionLicence.lean", "tests/RegionTripFact.lean")
C2 = "2.6 C2: production verdict and strict replay for a function with a choice"
LICENCE = "2.6 C2: production verdict for a function with a rewrite flag"


def names(table, *prefixes):
    return [n for n in table if n.startswith(prefixes)]


def row(production=(), functions=(), licences=(), undecided=(), mathematics=(), tests=(), missing=()):
    return dict(production=list(production), functions=list(functions), licences=list(licences), undecided=list(undecided),
                mathematics=list(mathematics), tests=list(tests), open=list(missing))


def flag(prefix, **kw):
    return row(names(PAIRS, prefix), names(CHOICES, prefix), **kw)


SATURATED = [n for n in CONVERSIONS if "sat" in n and "trip" not in n]
TRIPS = [n for n in CONVERSIONS if "trip" in n]
FROM = [n for n in CONVERSIONS if n not in (*SATURATED, *TRIPS) and n.startswith((
    "si_2_", "si_negative", "si_or_ui", "ui_or_si", "zext_", "sext_", "bf16_257", "bf16_259", "bf16_negative", "bf16_si_or_ui",
    "bf16_zext_", "bf16_sext_"))]
TO = [n for n in CONVERSIONS if n not in (*SATURATED, *TRIPS, *FROM, "ui_nneg")]
TABLE = "test_region_convert.Table."
MEANING = "test_region_fastmath.Meaning."

LEDGER = {
    "29C01": row(functions=["trip_f16_f64", "trip_f32_f64", "narrow_f32_f16", "narrow_f32_bf16"],
                 mathematics=["trip_region", "FPRound.trip_16_32"], missing=[C2]),
    "29C02": row(functions=[n for n in ROUNDINGS if "tie" in n or "above" in n or "below" in n or "midpoint" in n], missing=[C2]),
    "29C03": row(functions=["round_twice", "round_once", "narrow_then_integer"],
                 tests=["test_region_convert.Execution.test_two_roundings"], missing=[C2]),
    "29C04": row(TO, mathematics=["truncate_eq", "bfloatTo_eq"],
                 tests=[TABLE + "test_rows", TABLE + "test_all_f16_operands", TABLE + "test_all_bf16_operands"]),
    "29C05": row(SATURATED, mathematics=["saturate"], tests=[TABLE + "test_the_saturating_result_refines_the_ordinary_one"]),
    "29C06": row(FROM, mathematics=["fromInteger_eq", "bfloatFrom_eq"], tests=[TABLE + "test_random_operands"],
                 missing=["2.9 A3: an integer of more than 24 bits to bf16"]),
    "29C07": row(TRIPS, functions=["guarded_trip", "guarded_trip_wide"],
                 mathematics=["trip_bounded", "trip_width", "trip_masked", "trip_rule", "needs_the_fact"],
                 missing=["2.7 A: the search for a fact of an edge in the production path"]),
    "29C08": flag("nnan_", undecided=["nnan_fmad", "nnan_s16", "nnan_undefined"], mathematics=["guard_select", "nan_mask"],
                  tests=[MEANING + "test_arithmetic", MEANING + "test_extrema"], missing=[C2]),
    "29C09": flag("ninf_", mathematics=["inf_mask", "isInf_class"], tests=[MEANING + "test_arithmetic"], missing=[C2]),
    "29C10": row(["compare_without_effect", "compare_nsz_self"], names(CHOICES, "nsz_"), undecided=["nsz_minnum", "nsz_select", "nsz_undefined"],
                 mathematics=["flipRun_other"], tests=[MEANING + "test_arithmetic", MEANING + "test_fused"], missing=[C2]),
    "29C11": row(licences=["fuse", "fuse_keeps_flag", "fuse_without", "fuse_only_mul", "fuse_only_add", "fuse_not_required",
                           "contract_added", "contract_is_not_reassoc"], mathematics=["Step.not_idle"], missing=[LICENCE]),
    "29C12": row(licences=["reassociate", "reassociate_without", "reassoc_not_required"],
                 undecided=["reassociate_one_flag", "reassoc_compare"], missing=[LICENCE]),
    "29C13": row(licences=["reciprocal", "reciprocal_without", "arcp_not_required"], undecided=["arcp_other_value"],
                 missing=[LICENCE]),
    # No text of the pin gives an accuracy, so no pair is refused by a theorem. The refusal is the missing claim.
    "29C14": row(licences=["afn_not_used"], undecided=["afn_other_value", "afn_added", "sine", "sine_afn", "reciprocal_estimate"],
                 missing=[LICENCE, "section E: a source for an accuracy limit"]),
    # `ui_nneg` and `nneg_*` are the flag of G_UITOFP. No ID names it, and the import must not drop it.
    "29C15": row([*names(PAIRS, "both_", "one_", "nneg_"), "ui_nneg"], ["nnan_nsz_mul_zero", "nnan_mul_zero"],
                 licences=["no_union", "intersection", "fuse_fast", "reassociate_ninf", "reassociate_three", "reciprocal_nnan"],
                 undecided=["nofpexcept", "nneg_signed", "reassociate_ninf_moved", "reassociate_three_moved", "reciprocal_nnan_moved"],
                 mathematics=["guarded_refines", "Permitted.not_forbidden", "Steps.apart", "Allowed.poison",
                              "Allowed.keeps_poison", "copy_allowed"],
                 tests=["test_region_fastmath.Execution.test_a_rewrite_does_not_move_a_value_flag",
                        "test_region_fastmath.Import.test_fast_is_the_seven_flags", "test_region_fastmath.Import.test_the_environment",
                        "test_region_fastmath.Import.test_each_flag_is_modeled_or_a_gap"], missing=[C2, LICENCE]),
}
# These two CHOICES show the two flags together, so they are in the row 29C15 only.
for name in ("nnan_nsz_mul_zero", "nnan_mul_zero"):
    LEDGER["29C08"]["functions"].remove(name)

# flag -> (a permitted case, the same without the flag or with a flag added, a case outside the permission).
MINIMUM = {
    "nnan": ("nnan_self", "nnan_self_without", "nnan_is_not_ninf"),
    "ninf": ("ninf_test", "ninf_test_without", "ninf_is_not_nnan"),
    "nsz": ("nsz_add_zero", "nsz_add_zero_without", "nsz_scope"),
    "contract": ("fuse", "fuse_without", "contract_is_not_reassoc"),
    "reassoc": ("reassociate", "reassociate_without", "reassociate_one_flag"),
    "arcp": ("reciprocal", "reciprocal_without", "arcp_other_value"),
    "afn": ("afn_not_used", "afn_added", "afn_other_value"),
    "nneg": ("nneg_to_signed", "nneg_to_signed_without", "nneg_add"),
}
