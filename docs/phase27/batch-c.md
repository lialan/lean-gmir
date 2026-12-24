# Acceptance batch C of Phase 2.7

[batch_c.py](../../tests/batch_c.py) makes this file from [batch-c.json](batch-c.json). Nobody edits it.
The state column gives the reference for the named tests and Lean files. See [stage D](acceptance.md#post-p0-candidate) for the current run.
[vectors.md](vectors.md), [vector-operations.md](vector-operations.md) and [vector-flow.md](vector-flow.md) explain the
cases. Each result has the scope of the production function, and strict replay accepted it. The record has the names of
all cases. This table has their numbers.

P is a function proof, R is a refutation, G is a refusal, T is a general theorem and I is the captured run.
`batch_c.py check` decides P, R and I. T needs [RegionVectors.lean](../../tests/RegionVectors.lean), and G needs the
named tests. In 27C19 the control with unchanged floating-point lanes has a proof. The other cases have no claim.
MachineVerifier accepts every input except the 8 illegal pairs of 27C19. `batch_c.py inputs` checks each diagnostic.

| ID | State | Outcomes | Proved | Refuted | No verdict | Theorems | Refusals |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 27C01 | PASS | PRTI | 8 | 7 | 0 | `GMIR.VectorOp.lower_sound`, `GMIR.Lanes.extract_lane` | - |
| 27C02 | PASS | PRTI | 8 | 5 | 4 | `GMIR.VectorOp.lower_sound` | - |
| 27C03 | PASS | PRTI | 15 | 10 | 5 | `GMIR.Lanes.freeze_splat_to_splat_freeze`, `GMIR.Lanes.splat_freeze_to_freeze_splat` | - |
| 27C04 | PASS | PRTI | 7 | 5 | 0 | `GMIR.Lanes.subvector_concat` | - |
| 27C05 | PASS | PRTI | 18 | 7 | 0 | `GMIR.Lanes.extract_insert`, `GMIR.Lanes.extract_insert_other` | - |
| 27C06 | PASS | PRGTI | 20 | 14 | 0 | `GMIR.Lanes.extract_outside` | `test_vector.Import` |
| 27C07 | PASS | PRGTI | 6 | 2 | 0 | `GMIR.Lanes.subvector_insert`, `GMIR.Lanes.insertSubvector_outside` | `test_vector.Import` |
| 27C08 | PASS | PRTI | 16 | 4 | 2 | `GMIR.Lanes.shuffle_shuffle` | - |
| 27C09 | PASS | PRGTI | 2 | 3 | 2 | `GMIR.Lanes.shuffle_undef` | `test_vector.Import` |
| 27C10 | PASS | PRGTI | 63 | 67 | 3 | `GMIR.LaneOp.lower_sound`, `GMIR.LaneOp.lower_traps`, `GMIR.LanePair.lower_sound` | `test_vector_ops.Production.test_an_opcode_without_a_fixed_meaning_has_no_proof` |
| 27C11 | PASS | PRTI | 7 | 5 | 1 | `GMIR.LaneOp.lower_sound`, `GMIR.LaneOp.lower_traps` | - |
| 27C12 | PASS | PRGTI | 13 | 4 | 0 | `GMIR.LaneOp.lower_sound` | `test_vector_ops.Import` |
| 27C13 | PASS | PRTI | 44 | 25 | 0 | `GMIR.LaneOp.lower_sound`, `GMIR.Program.refines_of_factBlocks` | - |
| 27C14 | PASS | PRTI | 88 | 48 | 0 | `GMIR.Reduction.lower_sound`, `GMIR.Lanes.reduce_perm`, `GMIR.Lanes.reduce_poison` | - |
| 27C15 | PASS | PRTI | 12 | 3 | 4 | `GMIR.Cast.lower_sound`, `GMIR.Lanes.round_trip`, `GMIR.Lanes.round_trip_poison` | - |
| 27C16 | PASS | PRGTI | 13 | 4 | 1 | `GMIR.Cast.lower_sound` | `test_vector_ops.Production.test_a_big_endian_module_has_no_claim` |
| 27C17 | PASS | PRGTI | 8 | 10 | 0 | `GMIR.ChoiceProgram.refines_of_factBlocks`, `GMIR.ChoiceProgram.Refines.reorder`, `RegionVectors.splat_lanes_equal`, `RegionVectors.split_lanes_differ` | `test_vector_flow.Production` |
| 27C18 | PASS | PRGTI | 9 | 9 | 4 | `GMIR.Program.refines_of_factBlocks` | `test_vector_flow.Passes` |
| 27C19 | PASS | PGI | 1 | 0 | 27 | - | `test_vector.Import`, `test_vector_ops.Import` |
| 27C20 | PASS | PRGTI | 50 | 61 | 21 | `GMIR.LaneOp.lower_sound` | `test_vector_flow.Scalar` |

## The real passes (27C18)

The captures are from [vectors.mir](../../tests/codegen/vectors.mir) and from an untouched test of LLVM at the model pin,
[postlegalizer-combiner-buildvector-identities.mir](../../tests/codegen/postlegalizer-combiner-buildvector-identities.mir).
Each variant has one changed lane. A change of the new side leaves the captured source as it is. Each variant of the
LLVM test is such a change. The lanes are those of the interpreter of the tests for the input of the refutation.

| Variant | Changed side | Input | Lanes of the old side | Lanes of the new side | Wrong lane |
| --- | --- | --- | --- | --- | --- |
| `mutant_add_lanes` | new | `$vgpr0_vgpr1[0:2xi32]` = 0, `$vgpr0_vgpr1[1:2xi32]` = 0, `$vgpr2_vgpr3[0:2xi32]` = 1, `$vgpr2_vgpr3[1:2xi32]` = 0 | [1, 0] | [1, 1] | [1] |
| `mutant_masked_in_arm` | both | `$vgpr0_vgpr1[0:2xi32]` = 4294967295, `$vgpr0_vgpr1[1:2xi32]` = 8388609, `$vgpr2_vgpr3[0:2xi32]` = 4294966785, `$vgpr2_vgpr3[1:2xi32]` = 0, `$vgpr4` = 15 | [4294967040, 0] | [4294967040, 256] | [1] |
| `mutant_masked_join` | new | `$vgpr0_vgpr1[0:2xi32]` = 4294967232, `$vgpr0_vgpr1[1:2xi32]` = 1, `$vgpr2_vgpr3[0:2xi32]` = 4294967295, `$vgpr2_vgpr3[1:2xi32]` = 4294967295, `$vgpr4` = 62 | [4294967232, 0] | [4294967232, 1] | [1] |
| `mutant_reduce_add` | new | `$vgpr0_vgpr1_vgpr2_vgpr3[0:4xi32]` = 0, `$vgpr0_vgpr1_vgpr2_vgpr3[1:4xi32]` = 1, `$vgpr0_vgpr1_vgpr2_vgpr3[2:4xi32]` = 0, `$vgpr0_vgpr1_vgpr2_vgpr3[3:4xi32]` = 4294967295 | [0] | [1] | [0] |
| `mutant_select_lanes` | new | `$vgpr0_vgpr1[0:2xi32]` = 0, `$vgpr0_vgpr1[1:2xi32]` = 1, `$vgpr2_vgpr3[0:2xi32]` = 0, `$vgpr2_vgpr3[1:2xi32]` = 0 | [0, 0] | [0, 1] | [1] |
| `mutant_shuffle_lanes` | new | `$vgpr0_vgpr1[0:2xi32]` = 4294967295, `$vgpr0_vgpr1[1:2xi32]` = 4294967295, `$vgpr2_vgpr3[0:2xi32]` = 0, `$vgpr2_vgpr3[1:2xi32]` = 1 | [4294967295, 0] | [4294967295, 1] | [1] |
| `mutant_v2s16_same_bitcast_lshr16` | new | `$vgpr0[0:2xi16]` = 1, `$vgpr0[1:2xi16]` = 0 | [1, 0] | [1, 1] | [1] |
| `mutant_v2s16_trunc_different_bitcast_lshr16` | new | `$vgpr0[0:2xi16]` = 1, `$vgpr0[1:2xi16]` = 0 | [1, 0] | [1, 1] | [1] |
| `mutant_v2s16_trunc_same_bitcast_lshr16` | new | `$vgpr0[0:2xi16]` = 1, `$vgpr0[1:2xi16]` = 0 | [1, 0] | [1, 1] | [1] |

768 cases: 7 INVALID_INPUT, 13 NO_GMIR_CHANGE, 406 PROVED, 288 REFUTED, 7 REGIONS_REFUTED, 7 UNKNOWN, 40 UNSUPPORTED. 20 function theorems use a contextual statement.
