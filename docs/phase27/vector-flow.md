# Vectors across blocks and in real passes (C7)

This document says how vectors use the facts, the choices, the refutation and the strict
replay of the function theorem, and it has the index of the acceptance cases 27C01 to
27C20. [vectors.md](vectors.md) and [vector-operations.md](vector-operations.md) define
the operations.

A vector has no own path. The importer gives each lane a register, and each later step
sees scalar instructions. So the commands, the reasons, the evidence files and the replay
are the same as for a scalar function.

## Facts of lanes

A fact ([facts.md](facts.md)) is about one register, so it is about one lane. A mask of
lane 0 says nothing about lane 1 (`fact_other_lane`). A PHI of a vector is one PHI for
each lane, and each lane needs a reason on each edge ([joins.md](joins.md), `fact_phi`).

A branch condition can bound an index register. The access to the vector in the arm then
reads one of the lanes and is not poison (`index_bounded`). A limit above the number of
lanes is not sufficient (`index_too_large`).

A side can compute one value two times, for example the comparison of the branch and the
same comparison in the access. Only one of them has a partner on the other side. The
other one becomes a part of the changed region if no other code reads it (`absorb` in
[region_facts.py](../../integration/region_facts.py)). This is a step of the search. Lean
checks the result.

An instruction whose result nothing reads needs no partner either (`unread` in
[region_compose.py](../../integration/region_compose.py)), for example a lane of a vector that
later code splits.

## Two views of one register

An AMDGPU function often reads a vector in `$vgpr0_vgpr1` and returns a value in `$vgpr0`. The
entry registers of the two functions must have equal views, and so must the registers that
their exits observe. An entry register and an observed register can overlap. The order of the
accesses decides (`separate` in [region_graph.py](../../integration/region_graph.py)): each read
of a shared view must see the entry state, and the block of an exit must write each register
that the exit observes and that the function writes.

If a value depends on a write to another view, the function has the gap `register-alias`. A
graph has one value for each register name, so it does not show this dependency. Then neither
the function nor one of its regions has a verdict. A region of such a function had a wrong
`REGIONS_REFUTED` before stage 27-C (`test_no_region_of_an_aliased_function_has_a_verdict`).

The pairs are in [register_view_cases.py](../../tests/register_view_cases.py).

## Choices of lanes

`G_FREEZE` and `G_IMPLICIT_DEF` of a vector have one choice for each lane. A splat of one
frozen scalar has one choice for all lanes. The function model has the choice as one
instruction, so the lanes stay equal through branches and PHIs (`choice_shared`). If the
new function makes one choice for each lane, each lane alone still has the same set of
values, but the pair of lanes has new values. The refutation examines all choices of the
old function together (`choice_split`).

A fact stays valid after a choice site that does not write its registers
(`ChoiceProgram.refines_of_factBlocks` in [ChoiceFacts.lean](../../GMIR/ChoiceFacts.lean)).
`both_fact_and_choice` needs a fact of a lane and has a frozen splat in the other arm.
The regions of several lanes can be interleaved with choice sites.
`ChoiceProgram.Refines.reorder` in [ChoiceReorder.lean](../../GMIR/ChoiceReorder.lean) is
the order theorem for such programs.

## Real passes

[vectors.mir](../../tests/codegen/vectors.mir) is the input of the AMDGPU legalizer and
of the pre-legalizer combiner. The programs are written for this test. `gmir pass` runs
`llc` and captures both sides, and no snapshot is changed by hand.

| Function | Pass | Change |
| --- | --- | --- |
| `add_lanes`, `select_lanes`, `reduce_add` | Legalizer | The operation becomes scalar operations on the lanes |
| `shuffle_lanes` | Combiner | A shuffle becomes a vector of selected lanes |
| `masked_in_arm`, `masked_join` | Combiner | A mask of a vector is removed because of another block |

[postlegalizer-combiner-buildvector-identities.mir](../../tests/codegen/postlegalizer-combiner-buildvector-identities.mir)
is an untouched LLVM test of the post-legalizer combiner at the model pin. Batch C has its
seven functions: three proofs, two functions without a change, and two correct changes of an
undefined lane without a verdict.

[vector_passes.py](../../tests/vector_passes.py) makes a separate wrong variant with one
changed lane for nine of the proved functions. The result is `REFUTED`. The test gives the
witness to an independent interpreter, compares all observed lanes, and requires that
exactly the changed lane is wrong and defined.

The variants of the LLVM test change only the result of the pass: lane 1 gets the value of
lane 0. The old side is the capture of the untouched test. `differences` compares both sides
of each variant with the snapshots of the product, and also the module part with the data
layout. One variant (`masked_in_arm`) has the same
change on both sides, so that the fact of the combiner is wrong for lane 1. The other five
change only the new side.

## Index of the acceptance cases

The pairs are in [vector_cases.py](../../tests/vector_cases.py) (C1 to C3),
[vector_ops_cases.py](../../tests/vector_ops_cases.py) (C4 to C6) and
[vector_flow_cases.py](../../tests/vector_flow_cases.py) (C7). The scope of each row is a
production function: `gmir diff`, the function theorem or its refutation, and strict
replay. [batch_c.py](../../tests/batch_c.py) runs all of them together, and
[batch-c.md](batch-c.md) has the results with the observed lanes of 27C18.
`test_vector_flow.Index` checks that each name exists with this expectation.

The product and MachineVerifier get the same text (`legal_mir.declared`): each function and its
entry block declare the registers that the function reads. MachineVerifier accepts each
pair. The forms of 27C19 have two classes. The legal ones, for example a volatile load
and a scalable vector, must pass MachineVerifier. For the illegal ones, it must
give the error of the form. The same function with a form of the model has a proof, so the
form is the reason of the refusal. With the memory model of Phase 2.8, the ordinary load has a
proof too (`supported_load`). The `float_lanes` control keeps the same four-lane `G_FADD` on both sides.
Its function proof covers the scalar change from multiplication by two to a left shift by one.

| Case | `PROVED` | `REFUTED` | Test |
| --- | --- | --- | --- |
| 27C01 | `c01_*` | `c01_*` | `test_vector` |
| 27C02 | `c02_*` | `c02_*` | `test_vector` |
| 27C03 | `c03_*` | `c03_*` | `test_vector` |
| 27C04 | `c04_*` | `c04_*` | `test_vector` |
| 27C05 | `c05_*`, `index_bounded`, `index_smaller` | `c05_*`, `index_too_large` | `test_vector`, `test_vector_flow` |
| 27C06 | `c06_*` | `c06_*` | `test_vector` |
| 27C07 | `c07_*` | `c07_*` | `test_vector` |
| 27C08 | `c08_*` | `c08_*` | `test_vector` |
| 27C09 | `c09_*` | `c09_*` | `test_vector` |
| 27C10 | `c10_*`, `each_*`, `two_*` | `c10_*`, `each_*`, `two_*` | `test_vector_ops` |
| 27C11 | `c11_*` | `c11_*` | `test_vector_ops` |
| 27C12 | `c12_*` | `c12_*` | `test_vector_ops` |
| 27C13 | `c13_*`, `fact_arm` | `c13_*`, `fact_other_lane` | `test_vector_ops`, `test_vector_flow` |
| 27C14 | `c14_*` | `c14_*` | `test_vector_ops` |
| 27C15 | `c15_*` | `c15_*` | `test_vector_ops` |
| 27C16 | `c16_*` | `c16_*` | `test_vector_ops` |
| 27C17 | `fact_phi`, `choice_shared`, `both_fact_and_choice` | `choice_split`, `choice_joint_split`, `both_split_choice` | `test_vector_flow` |
| 27C18 | `test_the_passes_are_proved` | `test_one_wrong_lane_is_refuted` | `test_vector_flow.Passes` |
| 27C19 | Controls and refusals in `test_forms_outside_the_model` | No claim: `test_illegal_forms_are_rejected` | `test_vector_flow`, `test_vector`, `test_vector_ops` |
| 27C20 | `test_each_lane_instruction_is_the_scalar_instruction` | `test_a_scalar_change_reaches_the_vector` | `test_vector_flow.Scalar` |

For 27C20, the verdicts of the scalar suites (`test_flags`, `test_shifts`,
`test_divisions`, `test_control`) are the regression check.

## Limits

- `choice_joint_kept` and `choice_joint_zero` are correct and have no proof. They need the
  relation of two PHIs of one block: both lanes come from one choice. A choice plan covers
  one block. The result is a region status and never a verdict of the function.
- A vector load or store is not a part of this stage. The lane-wise value of an access belongs to Phase 2.8
  ([forms.md](../phase28/forms.md), [resize.md](../phase28/resize.md)).
- A choice plan covers one block. `choice_joint_kept` and `choice_joint_zero` have a proof, because the two PHIs of the join
  have equal values on each edge, and this is a fact ([joins.md](joins.md)). Another relation of two PHIs is not found.
- A volatile or atomic vector access has no verdict. Phase 2.8 gives the other vector loads and
  stores a meaning ([forms.md](../phase28/forms.md), [stores.md](../phase28/stores.md)).
- A refutation of a function with choices examines each choice of the old side. The pairs
  use frozen values of 2 bits, so that this is complete.
- A lane of an entry register can be poison. The AMDGPU legalizer often converts `<2 x s16>`
  to `s32`, and then one poison lane makes the complete `s32` poison
  ([vector-operations.md](vector-operations.md#bit-conversions)). So a legal lowering of a
  shuffle can be `REFUTED` or `REGIONS_REFUTED` with an input that has a poison lane: in
  `legalize-shuffle-vector.s16.mir` of LLVM, 18 of 96 functions are `REFUTED`, with and
  without stage 27-C, and the input of each of these refutations has a poison lane.
  `REGIONS_REFUTED` is a claim about the lane statement alone.
- 17 opcodes have no proof here, because their meaning depends on the LLVM revision
  ([vector-operations.md](vector-operations.md)). They have a refutation.

```sh
lake build
python3 -B tests/test_vector_flow.py Expectations Scalar Index
python3 -B tests/test_vector_flow.py Production
GMIR_LLC=/path/to/llc python3 -B tests/test_vector_flow.py Passes
python3 -B tests/test_register_views.py
gmir pass tests/codegen/vectors.mir --llc /path/to/llc --output out
# Batch C, 27C01 to 27C20. IN, OUT and READ must not exist.
python3 -B -S tests/batch_c.py inputs IN --llc /path/to/llc
lake env python3 -B -S tests/verdicts.py record . IN OUT --replay
python3 -B -S tests/batch_c.py check IN OUT READ
```
