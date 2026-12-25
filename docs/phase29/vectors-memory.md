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

## Production path

Dcore prepares the cases of the consolidated D batch. The frozen rows stay
`NOT RUN` until that batch. The test tables specify 177 production pairs
(112 expected proofs and 65 expected refutations). They cover 38 vector
examples, 48 matrix pairs, 50 memory examples and 41 access mode cases.
The original untyped capture and other refusals are separate. The joined
regressions add repeated operands, comparison widths, modes and flags.

A pure bit operation uses the existing deterministic or choice program.
Arithmetic and conversions use `FPProgram` or, with a memory effect,
`FPMemoryProgram`. Both enter function verification and strict replay through
the family registry. The concrete Lean examples provide supplementary checks.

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
and 4 lanes. These are 48 pairs. All 48 go through function verification and strict replay.
The 36 arithmetic and conversion pairs also have individual Lean theorems.
The packing checks retain the bits of each class. In `test_mixed_add`, one
vector contains 1, a quiet NaN, negative zero and the least positive subnormal.
Adding negative zero preserves it. Changing only the addend of lane 2 to
positive zero changes the sign of that lane.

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

`CheckedLanes.located` reads the checked entry registers from the report,
reconstructs all allowed results of each lane with the independent interpreter
and prints the differing index and bits. NaN choices need not be singletons.

A comparison with an AMDGPU i32 result zero-extends its i1 predicate. A
comparison that flushes inputs uses one read for each distinct operand.
When lowering `G_FMAD`, the product and sum share any undefined input of that
instruction. Their result flushes are independent. With an exact product of
2^-127 followed by addition of −2^-127, flushing only the product admits
−2^-127. The computation cannot produce +2^-127. See
[test_float_joined.py](../../tests/test_float_joined.py).

## Memory

The `float-sites-in-memory` interface of [Phase 2.8](../phase28/acceptance.md#interface-for-phase-29)
uses the original byte store. Before the memory import,
`region_float_access.lower` writes each access as an access of bits:

| Instruction | Instructions of the model |
| --- | --- |
| `G_LOAD` of a floating-point type | load of the integer type, `G_BITCAST` |
| `G_STORE` of a floating-point type | `G_BITCAST`, store of the integer type |
| `G_FPEXTLOAD` | load of the memory type as an integer, `G_BITCAST`, `G_FPEXT` |
| `G_FPTRUNCSTORE` | `G_FPTRUNC`, `G_BITCAST`, store of the memory type as an integer |

- When the narrow type matches the memory width, `LegalizerHelper::narrowScalar`
  splits each access at that width and keeps its memory operand.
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
both directions. Each direction has function tests in the default and two
static mode configurations. `test_float_modes.Compiler.test_the_lowering`
checks the conversion sequences on gfx900, gfx950, gfx1100 and gfx1250.
MachineVerifier and lowering checks use the capture compiler `57ec09d1`
identified by SHA-256 in [captures.json](captures.json). The [freeze](README.md#identity)
records its source differences from the model pin `37a1706d`.
The legalizer can use f32 between f64 and bf16. The intermediate and final
roundings then have separate decisions. The two readings of `env_two` do
not establish a common verdict. For `env_load_wrong_sign`, f16 `0x8001`
can extend to −2^-24 or −0 with sign preservation. Neither is +0.
For `store_rounds_twice`, f64 `0x3ff0020008000000` rounds to f16 `0x3c01`
directly, and to `0x3c00` through f32.
The comparison concerns the generic MIR operation. The pinned AMDGPU
legalizer has no rule for the fused opcodes. With a narrow type wider than
memory, `LegalizerHelper.cpp` lines 1799–1819 can emit a truncation followed
by a second truncating store. The example above distinguishes those
roundings. The open point `truncstore-double-round` in [forms.json](forms.json)
records the limit (F29-103). There is no AMDGPU rule at the pin that invokes
this lowering for these opcodes. No lowering claim follows from the direct-store proof.

**Composition and refutation.** `FPMemoryStep` lifts the existing sequential
memory simulation and carries block-local facts about old conversion sites.
For example, `joint_forward` forwards the actual converted bits. A twin step
can reuse an old permitted choice for the same calculation. A second,
independent target choice can break that relation. [FPMemoryRefute.lean](../../GMIR/FPMemoryRefute.lean)
checks a single target execution against the possible source executions.
`SEnd.clash` observes registers and byte probes together. Refinement ranges
over the environments of the model. `RefutedIdle` quantifies over environments
in which rewrite flags alone grant no extra rewrite. Replay reconstructs the
programs, contract, site steps, choices and probes from the evidence and inputs.

`joint_memory_sign` and `joint_register_sign` are the same kind of difference without
a choice. The product refutes both, and strict replay accepts the evidence.

In [test_float_joined.py](../../tests/test_float_joined.py), `nnan_forward`
returns the same flagged sum that the store writes. At input 1,
`nnan_wrong_store` returns 2 but stores 1. The register alone cannot expose
the error. In the same mode, `sum_reassoc` refuses a rewrite flag on the sum.

## The historical pair

The pair of 29A08 is `prelegalizer-combiner-fptrunc_fpext`. Its source extends
`<2 x s16>` to `<2 x s32>` and truncates the result. Its target returns the operand.

| Text | Source to target | Target to source |
| --- | --- | --- |
| The captured text, with `s16` | no verdict: `fp-format-unknown` | no verdict |
| Lanes with the format `f16` | `history_f16`: refinement | `history_f16_reverse`: refuted |
| Lanes with the format `bf16` | `history_bf16`: refinement | `history_bf16_reverse`: refuted |

The legacy report in corpus5 gave `REFUTED` for the captured text. The input lane was `0x7c01`,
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
captured files with the cases and the saved counterexample. `Capture` uses the
unchanged complete before and after MIR with MachineVerifier, the product and
strict replay in each direction. Phase 2.5 recorded the transition from
`REFUTED` to `unmodeled-opcode` in [migration.csv](../phase25/migration.csv).
The current refusal identifies the missing format. The typed variants have
separate proof and refutation evidence. Batch D owns the F01 decision.

## Limits

These forms have no verdict.

- An operation requiring a range proof beside a floating-point site and memory.
  The planner also discards local site facts across block boundaries.
- A proof requiring selection of old flag results beside a memory effect.
  The memory planner has no counterpart of `FPProgram.Refines.chosen`.
- A memory proof requiring an exchange of the operands of a floating-point
  site, as in `test_region_arith.Memory`. The site rule preserves operand order.

- An access whose register and memory have two formats, and an extension from a
  memory type without a format, for example `(load (s16))`.
- A vector `G_FPEXTLOAD` or `G_FPTRUNCSTORE`. No source at the pin says that it
  converts each lane.
- A volatile or atomic access, and each other attribute that the memory model
  refuses. `G_ATOMICRMW_F*` is not a part of Phase 2.9.
- A reduction (`G_VECREDUCE_F*`), an `undef` operand, and operands with two formats.
- `abs_by_register` still lacks a function proof. Both register sign operations
  lose the defined lane when the other lane is poison. [Function entry](../phase210/entry-contract.md)
  defines both physical input lanes, so `neg_by_register` can use a single
  32-bit XOR to flip both signs. The local poison controls cover both operations.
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
checks named fixed examples. The general Lean proofs cover target-defined
payloads beyond that reference. `Lean` compares the programs in the Lean files with the programs
that the import makes. The `Replay` classes use strict replay without the library cache for
each pair with a production verdict. `Ledger` makes sure that no pair is missing.
