"""The evidence for 29D01 to 29D08: vectors and memory together with floating point.

    production   pairs of MIR functions with a verdict of `gmir diff` that strict replay accepts
    functions    pairs of MIR functions with a theorem about the imported programs, for each `FPEnv`. They have no
                 production verdict (WAITS FOR 2.6 C2)
    mathematics  theorems about one lane or about one access. They are not about a function
    refused      forms without a meaning, and pairs that the product leaves open. There is no verdict
    open         the missing part, with the stage that supplies it
    waits        pairs with an expected result and no meaning yet, with the stage that supplies it

A name in `production` or `functions` is a name of `CASES`. `FROZEN` maps each case of the frozen ledger (stage 29-G,
docs/phase29/ledger.json) to the pairs that are its evidence. tests/float_text_model.py is the independent reference for each one.
`Ledger` in tests/test_float_vectors.py tests that each name exists, and that each case has one row.
"""
import float_matrix_cases
import float_memory_cases
import float_vector_cases

MODULES = (float_vector_cases, float_matrix_cases, float_memory_cases)
BITS = {n: c for m in MODULES for n, c in m.BITS.items()}
CASES = {n: c for m in MODULES for n, c in (*m.BITS.items(), *m.CHOICES.items())}
WAITS = float_memory_cases.WAITS
AXIOM_LISTS = ("tests/RegionFloatVector.lean", "tests/RegionFloatMatrix.lean", "tests/RegionFloatMemory.lean")
C2 = "2.6 C2: production verdict and strict replay for a function with a choice"


A3 = "2.9 A3: a function verdict in another denormal mode"


def row(production=(), functions=(), mathematics=(), refused=(), missing=(), waits=()):
    return {"production": list(production), "functions": list(functions), "mathematics": list(mathematics),
            "refused": list(refused), "waits": list(waits), "open": list(missing)}


def matrix(*operations, ends="pr"):
    return [n for n, c in float_matrix_cases.MATRIX.items() if c[0] in operations and n[-1] in ends]


def forms(kind, prefix="", table=float_memory_cases.CHOICES):
    return [n for n in table if n.startswith((f"{prefix}fuse_{kind}_", f"{prefix}split_{kind}_"))]


LEDGER = {
    # Two, three and four lanes, f16 and f32: tests/float_matrix_cases.py. Then the sign operations. A wrong lane has an index.
    "29D01": row(["neg_v2f16", "neg_v2f16_one_lane", "abs_v2f16", "abs_of_neg_v4f32", "neg_of_abs_v4f16", "abs_by_lanes_v2f32",
                  "abs_by_lanes_one_lane", "less_is_greater", "less_or_equal", "copysign_neg_v2f16", "nan_test_v2f16", "quiet_test_v2f16",
                  *matrix("compare_select")],
                 ["mul_one_v2f16", "mul_one_lane_two", "add_zero_v4f32", "add_zero_lane_two", *matrix("add", "mul", "convert")],
                 ["keep_lane"],
                 ["two_formats", "build_other_format", "integer_add", "reduction", "neg_by_register", "abs_by_register"], [C2]),
    "29D02": row(["swap_twice", "swap_once", "undef_lane_chosen", "undef_lane_added", "nan_is_a_value", "drop_nnan_v2f32",
                  "add_nnan_v2f32", "nnan_is_for_one_lane", "unselected_poison", "unselected_nan", "unselected_poison_mask",
                  "unselected_nan_mask"], refused=["undefined_operand"]),
    # `splat_after_trip` and `splat_two_regions` have a proof for each of two regions, and the composition of the two proofs.
    "29D03": row(functions=["splat_split", "splat_merge", "splat_after_trip", "splat_split_after_trip", "splat_two_regions",
                            "splat_two_regions_split"], missing=[C2]),
    "29D04": row(functions=["history_f16", "history_f16_reverse", "history_bf16", "history_bf16_reverse"], mathematics=["trip_lane"],
                 refused=["no_format"], missing=[C2, "29D: F01 stays open. The historical text names no format"]),
    "29D05": row(["copy_f16_as_i16", "copy_i16_as_f16", "copy_f32_as_i32", "copy_v2f16_as_v2i16", "copy_neg_f16", "copy_quiets",
                  "copy_drops_sign", "store_neg_v2f16"], refused=["memory_two_formats", "volatile", "atomic"]),
    "29D06": row(["wide_load", "other_address", "align_raised"],
                 [*forms("load"), "load_zero_extends", "load_other_format", "load_reads_more", "load_other_address", "load_raises_align",
                  "load_twice"], ["fpextLoad_run"], ["memory_no_format", "vector_extension", "extension_not_narrower"], [C2, A3],
                 [*forms("load", "env_", WAITS), "env_load_two_steps"]),
    "29D07": row(functions=[*forms("store"), "store_rounds_twice", "store_truncates_f16", "store_truncates_bf16", "store_writes_more",
                            "store_raises_align"], mathematics=["fptruncStore_run"], refused=["truncation_not_narrower"],
                 missing=[C2, A3], waits=forms("store", "env_", WAITS)),
    "29D08": row(["joint_neg", "joint_memory_sign", "joint_register_sign"],
                 ["joint_forward", "joint_two_choices", "joint_one_choice", "joint_zero", "joint_zero_memory"],
                 refused=["joint_neg_twice"], missing=[C2, "2.8: a rule for two equal instructions of the old side"]),
}
# {(ID, case of the frozen ledger): {expected result: pairs}}. 29D04 has its evidence in `Historical` and in `LEDGER`.
FROZEN = {
    **{("29D01", op): {"P": matrix(op, ends="p"), "R": matrix(op, ends="r")} for op in float_matrix_cases.OPERATIONS},
    ("29D01", "values"): {"P": matrix(*float_matrix_cases.OPERATIONS, ends="p"), "R": matrix(*float_matrix_cases.OPERATIONS, ends="r")},
    ("29D01", "lane"): {"R": ["neg_v2f16_one_lane", "abs_by_lanes_one_lane", "mul_one_lane_two", "add_zero_lane_two"]},
    ("29D02", "unselected"): {"P": ["unselected_poison", "unselected_nan"]},
    ("29D02", "nan_not_poison"): {"R": ["nan_is_a_value"]},
    ("29D02", "flags"): {"P": ["drop_nnan_v2f32"], "R": ["add_nnan_v2f32", "nnan_is_for_one_lane"]},
    ("29D03", "shared"): {"P": ["splat_after_trip", "splat_two_regions"]},
    ("29D03", "independent"): {"R": ["splat_split", "splat_split_after_trip", "splat_two_regions_split"]},
    ("29D04", "typed"): {"P": ["history_f16", "history_bf16"], "R": ["history_f16_reverse", "history_bf16_reverse"]},
    ("29D05", "copy"): {"P": ["copy_f16_as_i16", "copy_i16_as_f16", "copy_f32_as_i32", "copy_v2f16_as_v2i16"]},
    ("29D06", "equal"): {"P": forms("load")},
    ("29D06", "wide"): {"R": ["wide_load", "load_reads_more"]},
    ("29D06", "zext"): {"R": ["load_zero_extends"]},
    ("29D06", "format"): {"R": ["load_other_format"]},
    ("29D06", "address"): {"R": ["other_address", "load_other_address", "align_raised", "load_raises_align"]},
    ("29D06", "environment"): {"P": forms("load", "env_", WAITS), "R": ["env_load_two_steps"]},
    ("29D07", "equal"): {"P": forms("store")},
    ("29D07", "rounding"): {"R": ["store_truncates_f16", "store_truncates_bf16", "store_rounds_twice"]},
    ("29D07", "wide"): {"R": ["store_writes_more"]},
    ("29D07", "masked"): {"R": ["store_truncates_f16", "store_rounds_twice", "store_writes_more"]},
    ("29D08", "joint"): {"P": ["joint_forward", "joint_one_choice"]},
    ("29D08", "independent"): {"R": ["joint_two_choices"]},
    ("29D08", "zero"): {"R": ["joint_zero_memory", "joint_memory_sign"]},
}
REFUSED = {*float_vector_cases.GAPS, *float_vector_cases.OPEN, *float_memory_cases.OPEN, *float_memory_cases.INVALID,
           *("memory_" + n if n in ("no_format", "two_formats") else n for n in float_memory_cases.GAPS)}
