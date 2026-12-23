"""The evidence for 29D01 to 29D08: vectors and memory together with floating point.

    production   pairs of MIR functions with a verdict of `gmir diff` that strict replay accepts
    functions    pairs of MIR functions with a theorem about the imported programs, for each `FPEnv`. They have no
                 production verdict (WAITS FOR 2.6 C2)
    mathematics  theorems about one lane or about one access. They are not about a function
    refused      forms without a meaning, and pairs that the product leaves open. There is no verdict
    open         the missing part, with the stage that supplies it

A name in `production` or `functions` is a name of `CASES`. tests/float_text_model.py is the independent reference for each one.
`Ledger` in tests/test_float_vectors.py tests that each name exists, and that each case has one row.
"""
import float_memory_cases
import float_vector_cases

CASES = {**float_vector_cases.BITS, **float_vector_cases.CHOICES, **float_memory_cases.BITS, **float_memory_cases.CHOICES}
AXIOM_LISTS = ("tests/RegionFloatVector.lean", "tests/RegionFloatMemory.lean")
C2 = "2.6 C2: production verdict and strict replay for a function with a choice"


def row(production=(), functions=(), mathematics=(), refused=(), missing=()):
    return {"production": list(production), "functions": list(functions), "mathematics": list(mathematics),
            "refused": list(refused), "open": list(missing)}


LEDGER = {
    # Two and four lanes, f16 and f32: sign operations, comparison, selection, and arithmetic. A wrong lane has an index.
    "29D01": row(["neg_v2f16", "neg_v2f16_one_lane", "abs_v2f16", "abs_of_neg_v4f32", "neg_of_abs_v4f16", "abs_by_lanes_v2f32",
                  "abs_by_lanes_one_lane", "less_is_greater", "less_or_equal", "copysign_neg_v2f16", "nan_test_v2f16", "quiet_test_v2f16"],
                 ["mul_one_v2f16", "mul_one_lane_two", "add_zero_v4f32", "add_zero_lane_two"], ["keep_lane"],
                 ["two_formats", "build_other_format", "integer_add", "reduction", "neg_by_register", "abs_by_register"], [C2]),
    "29D02": row(["swap_twice", "swap_once", "undef_lane_chosen", "undef_lane_added", "nan_is_a_value", "drop_nnan_v2f32",
                  "add_nnan_v2f32", "nnan_is_for_one_lane"], refused=["undefined_operand"]),
    # `splat_after_trip` and `splat_split_after_trip` put another conversion before the copied one.
    "29D03": row(functions=["splat_split", "splat_merge", "splat_after_trip", "splat_split_after_trip"], missing=[C2]),
    "29D04": row(functions=["history_f16", "history_f16_reverse", "history_bf16", "history_bf16_reverse"], mathematics=["trip_lane"],
                 refused=["no_format"], missing=[C2, "29D: F01 stays open. The historical text names no format"]),
    "29D05": row(["copy_f16_as_i16", "copy_i16_as_f16", "copy_f32_as_i32", "copy_v2f16_as_v2i16", "copy_neg_f16", "copy_quiets",
                  "copy_drops_sign"], refused=["memory_two_formats", "volatile", "atomic"]),
    "29D06": row(["wide_load", "other_address"],
                 ["fuse_load", "split_load", "load_zero_extends", "load_other_format", "load_reads_more", "load_other_address",
                  "load_twice"], ["fpextLoad_run"], ["memory_no_format", "vector_extension", "extension_not_narrower"], [C2]),
    "29D07": row(functions=["fuse_store", "split_store", "store_rounds_twice", "store_writes_more"], mathematics=["fptruncStore_run"],
                 refused=["truncation_not_narrower"], missing=[C2]),
    "29D08": row(["joint_neg", "joint_memory_sign", "joint_register_sign"],
                 ["joint_forward", "joint_two_choices", "joint_one_choice", "joint_zero", "joint_zero_memory"],
                 refused=["joint_neg_twice"], missing=[C2, "2.8: a rule for two equal instructions of the old side"]),
}
REFUSED = {*float_vector_cases.GAPS, *float_vector_cases.OPEN, *float_memory_cases.OPEN, *float_memory_cases.INVALID,
           *("memory_" + n if n in ("no_format", "two_formats") else n for n in float_memory_cases.GAPS)}
