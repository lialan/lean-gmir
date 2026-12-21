# Package B: index of B01 to B28

Each row names pairs that `gmir diff` and strict replay run, in the column of their
function verdict. The prefix of a name is its case file:

| Prefix | Case file | Pipeline test | Definitions |
| --- | --- | --- | --- |
| `flag` | [flag_cases.py](../../tests/flag_cases.py) | [test_flags.py](../../tests/test_flags.py) | [flags.md](flags.md) |
| `shift` | [shift_cases.py](../../tests/shift_cases.py) | [test_shifts.py](../../tests/test_shifts.py) | [shifts.md](shifts.md) |
| `division` | [division_cases.py](../../tests/division_cases.py) | [test_divisions.py](../../tests/test_divisions.py) | [divisions.md](divisions.md) |
| `control` | [control_cases.py](../../tests/control_cases.py) | [test_control.py](../../tests/test_control.py) | [control.md](control.md) |

`Ledger` in test_control.py checks that each named pair exists and that its case file
expects this verdict. The `Production` class of each test compares the expected
verdict with the pipeline, with strict replay and with a reference in Python that
uses nothing of the pipeline. The documents in the last column have the complete
lists, the theorems and the sources in LLVM.

| Case | `PROVED` | `REFUTED` | No function verdict |
| --- | --- | --- | --- |
| B01 | `flag:add_nuw_drop`, `flag:add_nsw_drop`, `flag:mul_both_drop` | None | None |
| B02 | None | `flag:add_nsw_add`, `flag:sub_nsw_add` | None |
| B03 | None | `flag:add_nuw_add`, `flag:sub_nuw_add` | None |
| B04 | None | `flag:add_nuw_to_nsw`, `flag:add_nsw_to_nuw`, `flag:add_nuw_to_both` | None |
| B05 | None | `flag:mul_nuw_add`, `flag:mul_nsw_add`, `flag:mul_nuw_to_nsw` | None |
| B06 | `flag:zext_nneg_is_sext`, `flag:or_disjoint_is_add` | `flag:trunc_nuw_to_nsw`, `flag:or_is_not_add` | None |
| B07 | None | None | `flag:illegal_xor_nuw_add`, `flag:illegal_or_mixed_drop`, `shift:illegal_shl_exact` |
| B08 | `flag:or_masked` | `flag:or_masks_meet`, `flag:or_other_operand`, `flag:add_mask_signed` | None |
| B09 | `shift:shl_by_0`, `shift:shl_by_31` | `shift:shl_by_32_wraps_back`, `shift:shl_by_33_wraps_back` | None |
| B10 | `shift:ashr_is_lshr_positive` | `shift:ashr_is_not_lshr`, `shift:ashr_is_not_lshr_negative` | None |
| B11 | `shift:round_trip_lshr` | `shift:lshr_exact_add`, `shift:round_trip_lshr_plain` | None |
| B12 | `shift:shl_nuw_drop`, `shift:lshr_exact_drop` | `shift:shl_nuw_add`, `shift:ashr_exact_add` | None |
| B13 | `shift:real_shl_i64_i32`, `shift:real_lshr_i64_i32`, `shift:real_ashr_to_lshr_i64_i32` | None | None |
| B14 | None | `shift:shl_masked_amount_back`, `shift:shl_large_is_zero_back` | None |
| B15 | `division:udiv_unused_minus_one`, `division:urem_unused_minus_one` | `division:udiv_unused_zero`, `division:srem_unused_zero`, `division:sdiv_unused_minus_one`, `division:srem_unused_minus_one`, `division:urem_poison_divisor`, `division:sdiv_poison_dividend_by_minus_one` | None |
| B16 | None | `division:udiv_unused_register`, `division:srem_unused_register`, `division:arm_moved_up` | None |
| B17 | `division:udiv_unused_register_back`, `division:srem_unused_register_back`, `division:sdiv_unused_seven` | `control:dead_division_back` | None |
| B18 | `division:udiv_exact_drop`, `division:sdiv_exact_drop` | `division:udiv_exact_add`, `division:sdiv_ordinary_trip` | `division:illegal_exact_urem` |
| B19 | `division:udiv_changed_divisor`, `division:srem_lowered_changed_divisor`, `division:sdiv_between_regions`, `division:arm_divisor_from_entry` | `division:udiv_wrong_divisor` | None |
| B20 | None | `division:sdiv_4_is_no_shift`, `division:srem_4_is_no_mask`, `division:srem_3_is_no_modulo` | None |
| B21 | `control:select_second_arm_poison`, `control:select_first_arm_poison`, `control:select_guards_shift` | None | None |
| B22 | `control:strict_and_poison`, `control:strict_or_poison` | `control:strict_and_poison_back`, `control:strict_or_poison_back` | None |
| B23 | `control:phi_other_arm_poison` | `control:phi_other_arm_wrong` | None |
| B24 | `control:invert_ult`, `control:invert_xor`, `control:invert_combine`, `control:invert_two_branches`, `control:loop_inverted` | None | None |
| B25 | None | `control:invert_condition_only`, `control:invert_successors_only`, `control:invert_at_equality` | None |
| B26 | `control:dead_poison`, `control:dead_poison_back`, `control:dead_poison_in_arm` | None | None |
| B27 | None | `control:observe_poison_back`, `control:observe_one_of_two_back`, `control:loop_sum_nuw_back` | None |
| B28 | `control:shared_diamond`, `control:loop_body`, `control:loop_phi_order` | `control:shared_diamond_wrong` | None |

An illegal flag has no function verdict (B07, B18). The classification of B15 is the
first table of [divisions.md](divisions.md). B28 also has the older examples in
[test_region_compose.py](../../tests/test_region_compose.py),
[test_cfg.py](../../tests/test_cfg.py) and
[test_region_loop_mutants.py](../../tests/test_region_loop_mutants.py).

## Poison and undefined behavior in each layer

| Layer | Poison | Immediate undefined behavior |
| --- | --- | --- |
| Lean model | `Value.poison` | `Step.undef`, from `Expr.traps` or a branch on poison |
| Executor (untrusted) | `POISON` | `Semantics.traps`, and a branch on `POISON` |
| Local statement | A value of each input and output | A condition, only with the line `undefined division` (`guardRule`) |
| Region step | `Refines` for each output | `InstsSim.traps`: each trap of the new side has a reason in the old side |
| Function composition | `Refines` for each related register | `BlockSim`: only the old side can stop |
| Refutation | An observed poison value | A target execution that ends in `undef` |
| Strict replay | Renders and checks the same theorem again | The same |

`test_poison_and_undefined_behavior_are_distinct` checks the difference in the
production path.
