# Operations on fixed-length integer vectors (C4 to C6)

This document defines lane-wise operations, integer reductions and bit conversions in
the theorem about a whole function. [vectors.md](vectors.md) defines the lanes, the
registers and the structure operations. The importer is
[region_vector_ops.py](../../integration/region_vector_ops.py). Its header names the
source of each rule at the model pin `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.

## Lane-wise operations

A lane-wise operation becomes one scalar instruction for each lane, with the opcode and
the flags of the vector operation. There is no second rule for vectors. A change of a
scalar rule or of a flag changes each vector form.

| Group | Operations |
| --- | --- |
| Arithmetic and bits | `G_ADD`, `G_SUB`, `G_MUL`, `G_AND`, `G_OR`, `G_XOR`, minimum, maximum, `G_ABS`, `G_ABDS`, `G_ABDU`, averages, saturating addition and subtraction, high multiplication, carry-less multiplication, `G_BSWAP`, `G_BITREVERSE`, `G_SEXT_INREG`, bit counts |
| Shifts | `G_SHL`, `G_LSHR`, `G_ASHR`, rotates, funnel shifts, saturating shifts |
| Conversions | `G_TRUNC`, `G_ZEXT`, `G_SEXT`, saturating truncations |
| Comparison and selection | `G_ICMP`, `G_SCMP`, `G_UCMP`, `G_SELECT` |
| Division | `G_UDIV`, `G_SDIV`, `G_UREM`, `G_SREM` |
| Two results | `G_UADDO`, `G_SADDO`, `G_USUBO`, `G_SSUBO`, `G_UMULO`, `G_SMULO`, `G_UADDE`, `G_SADDE`, `G_USUBE`, `G_SSUBE`, `G_UDIVREM`, `G_SDIVREM` |

`LaneOp.lower_sound` in [VectorLanes.lean](../../GMIR/VectorLanes.lean) proves that the
instructions compute the scalar rule in each lane.

- **Poison.** A flag, a shift amount that is too large or a poison operand makes only its
  own lane poison (`LaneOp.eval_local`).
- **Undefined behavior.** A division is different. If one lane divides by zero or has a
  signed overflow, the complete operation has undefined behavior, also if no other
  instruction reads that lane (`LaneOp.lower_traps`).
- **Selection.** `G_SELECT` with a vector condition selects in each lane. With a scalar
  condition it selects one of the two vectors. If that condition is poison, all lanes
  are poison (`LaneOp.eval_select_whole`).
- **Two results.** Each lane has one instruction with two results
  ([multi-result.md](../phase26/multi-result.md)), so a carry stays in its lane.
  `LanePair.lower_sound` in [VectorPairs.lean](../../GMIR/VectorPairs.lean) is the theorem.
  The carries have one `i1` for each lane.
- **Revision.** The meaning of 17 opcodes depends on the LLVM revision (`UNSTABLE` in
  [vector_ops_cases.py](../../tests/vector_ops_cases.py)). As for a scalar, a proof needs a
  capture that the pinned compiler wrote. Without it, the result is `UNSUPPORTED` with the
  reason `opcode-not-revision-stable`. A refutation does not need the capture.
- **Constants.** A lane that is a copy of a `G_CONSTANT` is read as that constant. So a
  fact about the constant of one lane is available in the statement about this lane, and
  in no other one (`c13_mask_lane_0`, `c13_mask_lane_1`).

## Reductions

`G_VECREDUCE_ADD`, `MUL`, `AND`, `OR`, `XOR`, `SMAX`, `SMIN`, `UMAX` and `UMIN` become a
chain of the scalar operation, first lane first (`Reduction.lower_sound`).

- The addition and the multiplication wrap in the element type.
- One poison lane makes the result poison, also for `AND` or `MUL` with a zero lane
  (`Lanes.reduce_poison`).
- The order of the lanes does not matter (`Lanes.reduce_perm`). A start with the neutral
  element of `LegalizerHelper.cpp` changes nothing (`Lanes.reduce_neutral`).
- If the result is wider than the element, its high bits are unspecified. The importer
  writes a `G_ANYEXT`, which is a choice of the high bits ([choices.md](../phase26/choices.md)).
  If the source function has the wide result, a wrong target can stay `UNKNOWN`: a refutation
  must examine each choice of the source.
- A result that is narrower than the element has no rule and stays opaque.

## Bit conversions

`G_BITCAST` puts the same bits in lanes of another width. An integer is one lane.
`G_UNMERGE_VALUES` of a vector does the same with several results. The importer splits
each lane into equal pieces and joins them with `G_MERGE_VALUES`. `Cast.lower_sound` in
[VectorCast.lean](../../GMIR/VectorCast.lean) proves that this computes `Lanes.regroup`.

- **Layout.** The module DataLayout determines which bits belong to lane 0.
  It holds the low bits on little-endian targets and the high bits on big-endian targets.
  [Endian.lean](../../GMIR/Endian.lean) proves the lane mapping, including poison
  (`Lanes.regroupEndian_lane`), the result of the split/merge tree
  (`Cast.lower_sound_endian`) and the defined round trip (`Lanes.round_trip_endian`).
  A shuffle still addresses logical lanes. Scalar merges always start at the low bits.
  A missing or ambiguous order cannot authorize a regrouping. Big-endian
  vector unmerge to different-width scalar results remains unsupported
  (AMB.UNMERGE_BIG_ENDIAN). The pin does not resolve the result ordering.
- **Poison in bitcasts and lane merges.** The model makes a result lane poison if any of
  its bits comes from a poison lane. Other result lanes stay defined. For bitcasts and
  vector regrouping through `G_MERGE_VALUES`, the pin leaves mixed lanes open
  (`AMB.BITCAST_PARTIAL_POISON` in [forms.md](forms.md)). A proof can use this conservative
  reading. A refutation cannot rely on it. For a target join, `region_partial.require_whole_lanes`
  checks the execution, including the recorded target choices. For floating-point choices
  the renderer rejects a join with missing inputs. On memory paths `region_memory.require_whole_lanes`
  checks definedness through copies and literals in one returning block. An ambiguous join
  blocks the refutation with `bitcast-poison`. Strict replay repeats these checks.
  So `c15_poison_spreads_back` and
  `c15_same_group_is_poison_back`, which had a refutation before stage D, have no verdict now. Two outputs of LLVM's Legalizer need this rule:
  `shufflevector_v2s16_0_1` and `shufflevector_v2s16_1_0` replace a shuffle with a detour over an `i32`.
- **Explicit integer packing.** LangRef poison propagation applies to scalar `G_AND`,
  `G_SHL` and `G_OR`. A poison operand of `G_OR` makes the whole word poison.
  In `merge_values` the target shifts and ORs two extended halves. One poison half
  loses the bytes of the defined half. The same rule applies to the three packed
  `v4s8` stores in the [P0 results](../zero-fuzzing.md#legalizer-workload-changes).
- **Round trip.** A detour over wider lanes gives a vector without poison back
  (`Lanes.round_trip`). It does not give a vector with a poison lane back, because the
  neighbors of that lane are lost (`Lanes.round_trip_poison`). So the round trip can be
  replaced with the vector, and the vector cannot be replaced with the round trip.

`G_ANYEXT` of a vector is one choice site for each lane. Production decides these pairs
with the rules of [choices.md](../phase26/choices.md) (`unspecified` in the case file).

## Forms without a verdict

| Form | Reason |
| --- | --- |
| A carry with another number of lanes than the values | No meaning at the pin |
| A lane of a comparison result, a condition or a carry with more than one bit, on a target other than AMDGPU | A true lane is all ones on AArch64, and a consumer that reads another value has no single meaning |
| Vector forms of other operations, for example `G_PTRTOINT` and `G_INTTOPTR` | The importer has no lane-wise form of them |
| `G_BITCAST` between two vectors, or `G_UNMERGE_VALUES` of a vector to parts of another width, if an element or a part is not a whole number of bytes | The sources at the pin do not say how far a poison lane spreads |
| `G_BITCAST` with more than 8 pieces in a lane, if the number of pieces has a prime factor above 8 | The importer joins at most 8 pieces in each step (`region_vector_ops.FAN`) |
| A shift amount or a bit count with another number of lanes, for the operations where the verifier has no rule | No meaning at the pin |
| `G_UBFX` or `G_SBFX` with a scalar result and a vector offset and size | `AMB.BFX_VECTOR_RANGE` in [forms.md](forms.md): the verifier accepts it and no source gives it a meaning |
| Floating-point and pointer elements, scalable vectors, more than 64 lanes, elements wider than 256 bits | Outside the model |

These operations stay opaque, so a function with one gets no verdict. A form that
`MachineVerifier.cpp` rejects at the pin gives `INVALID_INPUT`.
`test_the_machine_verifier` compares the legal and the illegal forms with the `llc` that
`LLC` names. This compiler can be a later build than the model pin. The stage gate prints
its revision (`4991ea572754f3b9411c6ec4afc8ccf506369633` when this document was written).

## Lanes of truth values

A comparison result, a condition or a carry can have lanes with more than one bit. `SITargetLowering` calls
`setBooleanVectorContents(ZeroOrOneBooleanContent)`, so a lane has the rule of a scalar ([truths](../families/truths.md)):

- A result lane is the zero extension of the one-bit result.
- An operand lane is `TRUTH`: bit 0 of a value that must be 0 or 1. Without a proof of this there is no verdict.
- `lanewise` and `two_results` in [region_vector_ops.py](../../integration/region_vector_ops.py) write both for each lane.

The pairs are `lanes_*` and `*_lanes` in [truth_cases.py](../../tests/truth_cases.py), and `vector_*_wide_*` in
[shared_choice_cases.py](../../tests/shared_choice_cases.py) for an undefined register that one instruction reads two times.
Stage 27-D closed this item. No item of this page waits for another stage.

## Acceptance cases

The pairs are in [vector_ops_cases.py](../../tests/vector_ops_cases.py).
[test_vector_ops.py](../../tests/test_vector_ops.py) runs them through `gmir diff` and
strict replay. It compares each verdict with an interpreter of the MIR text that uses
nothing of the pipeline.

| Case | Pairs |
| --- | --- |
| 27C10 | `c10_*`, `each_*`, `two_*` |
| 27C11 | `c11_*`, `division_other_lane` |
| 27C12 | `c12_*`, `test_illegal_forms_are_rejected` |
| 27C13 | `c13_*`. In `c13_*_one_bad_*` only lane 2 has a shift amount that is too large |
| 27C14 | `c14_*`, `wide_*` |
| 27C15 | `c15_*`, `Lanes.round_trip`, `Lanes.round_trip_poison` |
| 27C16 | `c16_*`, `test_the_layout`, `test_big_endian_cast_claims` |

```sh
lake build
python3 -B tests/test_vector_ops.py
```
