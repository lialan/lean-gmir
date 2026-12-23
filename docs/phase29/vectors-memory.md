# Vectors and memory with floating-point values

This document gives the lanes of fixed-length vectors with a floating-point
type, and floating-point loads and stores, in the GMIR program model (Phase 2.9,
D1 and D2, 29D01 to 29D08). [Formats](formats.md) has the formats and the NaN
results. [Memory](../phase28/memory.md) has the memory model.

| Part | File |
| --- | --- |
| One scalar operation for each lane | [region_float_lanes.py](../../integration/region_float_lanes.py) |
| An access as bits and a conversion | [region_float_access.py](../../integration/region_float_access.py) |
| Programs with sites and memory effects | [FPMemory.lean](../../GMIR/FPMemory.lean), [region_float_memory.py](../../integration/region_float_memory.py) |
| Theorems about one lane | [FPLane.lean](../../GMIR/FPLane.lean) |
| Cases, written before the first run | [float_vector_cases.py](../../tests/float_vector_cases.py), [float_matrix_cases.py](../../tests/float_matrix_cases.py), [float_memory_cases.py](../../tests/float_memory_cases.py) |
| Function theorems | [RegionFloatVector.lean](../../tests/RegionFloatVector.lean), [RegionFloatMatrix.lean](../../tests/RegionFloatMatrix.lean), [RegionFloatMemory.lean](../../tests/RegionFloatMemory.lean) |
| Independent reference | [float_text_model.py](../../tests/float_text_model.py) |
| Evidence for each ID | [float_core_ledger.py](../../tests/float_core_ledger.py) |

**Status.**

| Function | `gmir diff` and strict replay |
| --- | --- |
| Each operation on a vector or on a loaded value moves or tests bits: `G_FNEG`, `G_FABS`, `G_FCOPYSIGN`, `G_FCMP`, `G_IS_FPCLASS`, `G_SELECT`, `G_BITCAST`, a load, a store, and the operations that build and divide vectors | `PROVED` or `REFUTED`, by the function theorem |
| It has a conversion or arithmetic, also in `G_FPEXTLOAD` or `G_FPTRUNCSTORE` | no function verdict: WAITS FOR 2.6 C2. The theorems are about `FPProgram` and `FPMemoryProgram`, for each `FPEnv` |
| It has a form of the section Limits | no function verdict |

The claim is about one execution context. For a function with memory, the
contract has the field `interference: no-other-agent`: no other agent changes or
sees the memory between two steps. A proof here says nothing about another wave.
LLVM vector lanes are elements of one value. They are not EXEC lanes.

## Vectors

The model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.

- The element type gives the format of each lane. `<2 x s16>` names no format,
  so an operation on it has no meaning (`fp-format-unknown`).
- A lane-wise operation is one scalar operation for each lane, with the key and
  the flags of the vector operation. There is no second definition of a scalar
  operation.
- Each lane that an operation computes has its own choice. A lane that is a copy
  has none. So one converted value in two lanes has one NaN (29D03).
- A NaN lane is a value. A lane is poison only if its operand is poison or a flag
  makes it poison. A flag applies to each lane separately.
- `G_BITCAST` between two shapes joins or divides the bits of the lanes. One
  poison lane makes an integer that contains it poison.

**The matrix of 29D01.** Addition, multiplication, comparison with selection, and
conversion each have a correct pair and a wrong pair for `f16` and `f32` with 2, 3
and 4 lanes. These are 48 pairs. The product decides the 12 pairs of comparison and
selection. The other 36 pairs have a theorem. In each wrong pair with a theorem, only
the last lane is wrong. Each class of values (normal, −0, quiet NaN, signaling NaN,
largest, smallest, infinity) is an input in each lane.

**Selection (29D02).** A lane that the mask does not select has no effect, also if it
is NaN or poison: `unselected_nan`, `unselected_poison`. With another mask the lane has
an effect: `unselected_nan_mask`, `unselected_poison_mask`.

**Two regions (29D03).** The source of `splat_after_trip` converts one value and copies
it into two lanes. Its proof has two parts, and `FPSim.append` joins them:

1. The first region makes the converted value, with one NaN choice.
2. The second region reads that value and makes the two lanes.

`splat_two_regions` has a change in both regions. If the target converts one time for
each lane, the relation between the lanes is lost: `splat_split_after_trip` and
`splat_two_regions_split` are refuted.

| Wrong pair | Wrong lane | Evidence |
| --- | --- | --- |
| `neg_v2f16_one_lane` | 0 | counterexample in the report |
| `abs_by_lanes_one_lane` | 1 | counterexample in the report |
| `mul_one_lane_two` | 1 | theorem, with the input in `WITNESS` |
| `add_zero_lane_two` | 2: source `0x00000000`, target `0x80000000` | theorem, with the input in `WITNESS` |

The report names the lanes of each input, and its witness has the index of the wrong
lane and the bits of both sides. The test compares them with the independent model.

**Interleaved regions.** The two lanes of an operation are separate instructions, so
the regions of two lanes can be interleaved in a block.
[region_schedule.py](../../integration/region_schedule.py) then proposes another order
of the instructions, and `Program.Refines.reorder` in
[Reorder.lean](../../GMIR/Reorder.lean) proves that the order has no effect. The claim
is about the programs in the printed order. Some correct integer pairs that had no
verdict before, for example `real_udiv_shifted_zero`, are now `PROVED`.

## Memory

There is no storage model for floating point. Before the memory import,
`region_float_access.lower` writes each access as an access of bits:

| Instruction | Instructions of the model |
| --- | --- |
| `G_LOAD` of a floating-point type | load of the integer type, `G_BITCAST` |
| `G_STORE` of a floating-point type | `G_BITCAST`, store of the integer type |
| `G_FPEXTLOAD` | load of the memory type as an integer, `G_BITCAST`, `G_FPEXT` |
| `G_FPTRUNCSTORE` | `G_FPTRUNC`, `G_BITCAST`, store of the memory type as an integer |

- `LegalizerHelper::narrowScalar` divides the two fused accesses in the same way,
  with the same memory operand.
- The memory operand keeps its size, alignment, address space and attributes.
- A copy keeps a zero sign and each NaN bit. Only a real conversion makes a choice,
  and one fused access makes one choice.
- An observer sees the bytes of the memory and the returned registers together.

| Difference | Pairs without a refinement |
| --- | --- |
| Bytes that are read | `wide_load`, `load_reads_more`: the two bytes behind the value can be invalid |
| Address | `other_address`, `load_other_address` |
| Alignment | `align_raised`, `load_raises_align`, `store_raises_align`: the address `0x1002` is not a multiple of 4 |
| Extension or format | `load_zero_extends`, `load_other_format` |
| Bytes that are written | `store_writes_more`: four bytes are writable, the register is equal, and the two adjacent bytes `0xaa` change |
| Rounding | `store_rounds_twice`: f64 to f32 to f16. `store_truncates_f16`, `store_truncates_bf16`: the lost bits are cut. The register is equal, and the stored value is not |
| Relation of memory and register | `joint_two_choices`: two NaN choices. `joint_zero`, `joint_zero_memory`: −0 and +0 |

**Forms.** `G_FPEXTLOAD` and `G_FPTRUNCSTORE` each have five mandatory forms: f16 and
f32, f32 and f64, f16 and f64, bf16 and f32, bf16 and f64. Each form has a theorem in
both directions. A function with `denormal_fpenv(float: preservesign)` has no function
verdict yet. The table `WAITS` has the input, the expected result and the reason for
each form in such a function, and a test makes sure that none has a verdict.

`joint_memory_sign` and `joint_register_sign` are the same kind of difference without
a choice. The product refutes both, and strict replay accepts the evidence.

## The historical pair

The pair of 29A08 is `prelegalizer-combiner-fptrunc_fpext`. Its source extends
`<2 x s16>` to `<2 x s32>` and truncates the result. Its target returns the operand.

| Text | Source to target | Target to source |
| --- | --- | --- |
| The captured text, with `s16` | no verdict: `fp-format-unknown` | no verdict |
| Lanes with the format `f16` | theorem `history_f16`: refinement | theorem `history_f16_reverse`: refuted |
| Lanes with the format `bf16` | theorem `history_bf16`: refinement | theorem `history_bf16_reverse`: refuted |

An earlier tool gave `REFUTED` for the captured text. The input lane was `0x7c01`,
the source had the result `0x7e01`, and the target had `0x7c01`. Two assumptions
caused this verdict:

1. The tool read `s16` as `f16`. The text does not say this. In `bf16`, `0x7c01`
   is a number, and both sides return it.
2. The tool gave the source only the quieted NaN. `LangRef.md` also permits the
   NaN operand without a change. So the result of the target is a permitted
   result of the source.

In the other direction, the operand is the only permitted result, and the two
conversions can quiet it. That direction is wrong in both formats.

`Historical` in [test_float_vectors.py](../../tests/test_float_vectors.py) compares the
captured files with the cases and with the saved counterexample. F01 stays open. The
captured text names no format, so there is no function verdict for it.

## Limits

These forms have no verdict:

- An access whose register and memory have two formats, and an extension from a
  memory type without a format, for example `(load (s16))`.
- A vector `G_FPEXTLOAD` or `G_FPTRUNCSTORE`. No source at the pin says that it
  converts each lane.
- A volatile or atomic access, and each other attribute that the memory model
  refuses. `G_ATOMICRMW_F*` is not a part of Phase 2.9.
- A reduction (`G_VECREDUCE_F*`), an `undef` operand, and operands with two formats.
- `neg_by_register` and `abs_by_register`: a sign operation on two lanes as one
  32-bit integer. It is correct for values and wrong with one poison lane. A proof
  covers poison, and a counterexample of the product has no poison.
- `joint_neg_twice`: a correct pair whose source has two equal instructions. The
  memory rules do not join two registers of the old side.

## Tests

```sh
python3 -B -S -m unittest discover -s tests -p "test_float_*.py"
lake env lean tests/RegionFloatVector.lean
lake env lean tests/RegionFloatMatrix.lean
lake env lean tests/RegionFloatMemory.lean
```

`Model` compares each expected result with `float_text_model.py`. That interpreter imports
nothing from `integration/` and reads a fused access directly. The host processor
rounds its `f16`, `f32` and `f64` values, and it has its own rounding for `bf16`. It
samples entry states, so it is a check and not a proof. It leaves out the NaN payloads
that only a target defines. The theorems include them. `Lean` compares the programs in the Lean files with the programs
that the import makes. The `Replay` classes use strict replay without the library cache for
each pair with a production verdict. `Ledger` makes sure that no pair is missing.
