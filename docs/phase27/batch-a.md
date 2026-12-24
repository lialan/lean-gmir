# Acceptance batch A of Phase 2.7

[batch_a.py](../../tests/batch_a.py) makes this file from [batch-a.json](batch-a.json). Nobody edits it.
The state column gives the reference for the named tests and Lean files. See [stage D](acceptance.md#post-p0-candidate) for the current run.
[facts.md](facts.md) and [joins.md](joins.md) explain the cases. Each result has the scope of the production function,
and strict replay accepted it. A case with no verdict is expected to have none.
MachineVerifier of LLVM accepts each input.

The state of each ID is for the scope of the production function. P is a function proof, R is a refutation, G is a refusal,
T is a general theorem and I is the captured run. `batch_a.py check` decides P, R and I. T needs
[RegionFacts.lean](../../tests/RegionFacts.lean) and [RegionJoins.lean](../../tests/RegionJoins.lean), and G needs the named tests.

| ID | State | Outcomes | Proved | Refuted | No verdict | Theorems | Refusals |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 27A01 | PASS | PRGTI | `zext_and_255`, `zext_and_255_in_arm` | `free_and_255`, `zext_and_127`, `zext_and_127_in_arm` | - | `GMIR.InstsSimUnder.context` | `test_facts.Production.test_lean_rejects_a_changed_fact` |
| 27A02 | PASS | PRGTI | `sext_again`, `sext_inreg_in_arm` | `free_sext`, `zext_then_sext`, `zext_inreg_in_arm` | - | `GMIR.InstsSimUnder.context` | `test_facts.Production.test_lean_rejects_a_changed_fact` |
| 27A03 | PASS | PRTI | `or_again`, `known_bits_and_248`, `known_bit_8_is_8`, `known_bit_4_is_0`, `two_masks_15` | `or_says_nothing_of_input`, `known_bits_and_240`, `known_bit_16_is_0`, `known_bit_16_is_16`, `two_masks_31` | - | `GMIR.InstsSimUnder.context` | - |
| 27A04 | PASS | PRTI | `extend_ult_128`, `extend_sgt_minus_1` | `extend_ult_129`, `extend_slt_0` | - | `GMIR.Context.given_holds` | - |
| 27A05 | PASS | PRTI | `wrap_250_255`, `wrap_one`, `wrap_empty`, `wrap_exact_value` | `wrap_245_255`, `wrap_full`, `wrap_ignored` | - | `GMIR.Context.given_holds` | - |
| 27A06 | PASS | PRGTI | `nuw_below_255`, `nsw_below_127` | `nuw_other_edge`, `nuw_no_bound`, `nsw_unsigned_bound` | - | `GMIR.Context.given_holds` | `test_facts.Production.test_lean_rejects_a_changed_fact` |
| 27A07 | PASS | PRTI | `self_division`, `self_division_free` | `self_division_free_back`, `early_division` | `late_division` | `GMIR.TrapValid.contextKeep` | - |
| 27A08 | PASS | PRGTI | `equal_edge` | `unequal_edge`, `freeze_exchanged` | - | `GMIR.Inst.edge_on` | `test_facts.Production.test_lean_rejects_a_changed_fact` |
| 27A09 | PASS | PRTI | `power_of_two`, `power_or_zero` | `power_of_two_back`, `three`, `three_back`, `power_or_zero_back` | - | `GMIR.TrapValid.contextKeep` | - |
| 27A10 | PASS | PRGTI | `shift_below_32`, `shift_up_to_31` | `shift_up_to_32`, `shift_other_edge`, `shift_other_amount` | - | `GMIR.Context.given_holds` | `test_facts.Production.test_lean_rejects_a_changed_fact` |
| 27A11 | PASS | PRGTI | `join_and_63`, `join_umin_63`, `join_masked_operands`, `join_edge_and_mask`, `join_known_one` | `join_and_15`, `join_umin_15`, `join_other_operand`, `join_edge_only`, `join_no_known_one` | - | `GMIR.FactFlow.deduce`, `GMIR.Context.Gives.of_rule`, `GMIR.FactFlow.append` | `test_joins.Production.test_lean_rejects_a_changed_reason` |
| 27A12 | PASS | PRGTI | `loop_mask`, `loop_induction` | `loop_wrong_latch`, `loop_wrong_entry`, `loop_no_induction` | - | `GMIR.FactFlow.deduce`, `RegionJoins.induction_step`, `RegionJoins.entry_case`, `RegionJoins.wrong_latch` | `test_joins.Production.test_the_kernel_decides_the_reasons` |
| 27A13 | PASS | PRGTI | `upstream_two`, `two_facts_mask_and_edge` | `upstream_first_changed`, `upstream_second_changed`, `two_facts_edge_only`, `two_facts_mask_only` | - | `GMIR.InstsSimUnder.context` | `test_joins.Production.test_old_support_does_not_prove_a_changed_program` |
| 27A14 | PASS | PRGTI | `assert_zext_used`, `assert_zext_used_back`, `assert_zext_dropped`, `assert_zext_with_reason`, `assert_zext_with_reason_back`, `assert_zext_itself_back`, `assert_sext_used`, `assert_sext_used_back`, `assert_sext_dropped`, `assert_sext_with_reason`, `assert_sext_with_reason_back`, `assert_sext_itself_back`, `assert_zext_of_sext_back`, `assert_in_arm`, `assert_align_used`, `assert_align_used_back`, `assert_align_dropped`, `assert_align_1`, `assert_align_1_back`, `assert_align_with_reason`, `assert_align_with_reason_back`, `assert_align_too_large_back`, `assert_align_itself_back`, `assert_align_i64`, `assert_align_in_arm`, `assert_align_join`, `assert_align_pointer` | `assert_zext_dropped_back`, `assert_zext_itself`, `assert_sext_dropped_back`, `assert_sext_itself`, `assert_zext_of_sext`, `assert_zext_width`, `assert_zext_width_back`, `assert_absent`, `assert_align_dropped_back`, `assert_align_too_large`, `assert_align_itself`, `assert_align_amount`, `assert_align_amount_back`, `assert_align_i64_amount`, `assert_align_too_small_in_arm`, `assert_align_absent`, `assert_align_join_one_edge`, `assert_align_pointer_back` | - | `GMIR.InstsSimUnder.context` | `test_joins.Alignments` |
| 27A15 | PASS | PRTI | `zero_of_poison`, `zero_of_value`, `branch_on_zero_of_poison` | `zero_of_poison_back`, `zero_of_value_back`, `branch_on_zero_of_poison_back` | - | `GMIR.Program.refines_of_factBlocks` | - |
| 27A16 | PASS | PRGTI | `freeze_repeated`, `freeze_after_join`, `freeze_pair_back` | `freeze_independent`, `freeze_exchanged`, `freeze_of_join_operand`, `freeze_pair` | - | `GMIR.Inst.On.site`, `GMIR.ChoiceProgram.refines_of_factBlocks`, `RegionJoins.repeated_refines`, `RegionJoins.independent_differs`, `RegionJoins.pair_differs`, `RegionJoins.second_is_free` | `test_joins.Choices.test_lean_rejects_a_fact_about_the_other_freeze` |
| 27A17 | PASS | PRGTI | `arm_unreachable` | `arm_reachable` | - | `RegionJoins.no_circle`, `GMIR.FactFlow.mk` | `test_facts.Production.test_lean_rejects_a_changed_fact`, `test_facts.Production.test_replay_binds_the_contextual_certificate`, `test_joins.Production.test_lean_rejects_a_changed_reason`, `test_joins.Production.test_the_kernel_decides_the_reasons` |
| 27A18 | PASS | PRGTI | `real_byte_in_arm`, `real_aligned_in_arm`, `real_masked_join`, `real_masked_loop` | `reachable_byte_in_arm`, `reachable_aligned_in_arm`, `reachable_masked_join`, `reachable_masked_loop`, `mutant_byte_in_arm`, `mutant_aligned_in_arm`, `mutant_masked_join`, `mutant_masked_loop` | - | `GMIR.Program.refines_of_factBlocks` | `test_joins.Combiner` |

147 cases: 71 PROVED, 75 REFUTED, 1 REGIONS_REFUTED. 51 function theorems use a contextual statement.
