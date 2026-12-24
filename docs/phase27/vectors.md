# Fixed-length integer vectors (C1 to C3)

This document defines vector values, their structure operations, dynamic indices
and shuffles in the theorem about a whole function. The typed operations and their
proofs are in [Vector.lean](../../GMIR/Vector.lean). The importer is
[region_vector.py](../../integration/region_vector.py).

## Model

A vector is the list of its lanes, first lane first. Each lane is an integer with its
own poison. A vector lane is not a lane of a wave.

The importer gives each lane a register and writes ordinary instructions. The search,
the certificates, the function theorem, the refutation and strict replay then need no
rule for vectors, and a lane operation has the meaning of the scalar operation.
`VectorOp.lower_sound` proves that the instructions compute the typed operation for
each number of lanes, each width and each poison lane, and that they change no other
register. `test_the_importer_writes_the_proved_instructions` compares the instructions
of the importer with `VectorOp.lower` in Lean.

A shape has 2 to 64 lanes with elements of 1 to 256 bits. A vector with pointer or
floating-point elements, a scalable vector and a longer vector are opaque. An opaque
operation keeps its vector types in its key, and a function with one gets no verdict.

## Operations

| Operation | Result |
| --- | --- |
| `G_BUILD_VECTOR` | Lane `k` is operand `k` |
| `G_BUILD_VECTOR_TRUNC` | Lane `k` has the low bits of operand `k` |
| `G_SPLAT_VECTOR` | Each lane is the operand, or its low bits |
| `G_CONCAT_VECTORS` | The lanes of the operands, in order |
| `G_EXTRACT_SUBVECTOR` | The lanes from the index |
| `G_INSERT_SUBVECTOR` | The first vector, with the lanes from the index replaced |
| `G_EXTRACT_VECTOR_ELT` | The lane at the index, or poison |
| `G_INSERT_VECTOR_ELT` | The vector with one lane replaced, or a vector of poison lanes |
| `G_SHUFFLE_VECTOR` | Lane `k` is the lane at mask element `k` of both vectors together |

`COPY` and `G_PHI` of a vector move each lane.

**Index.** The index is unsigned. If it is poison, or not less than the number of
lanes, the element of an extraction is poison and each lane of an insertion is poison.
No rule here reduces an index modulo the number of lanes. A constant index follows the
same rule. An index register has 32 bits for AMDGPU.

**Mask.** An `undef` element, which is also written as -1, gives a poison lane. It is not zero, and it says
nothing about the other lanes. Another negative element has no meaning at the pin, so
there is no verdict.

**Illegal forms.** A form that `MachineVerifier.cpp` rejects at the pin gives
`INVALID_INPUT`. Examples are a mask element outside both vectors, a subvector index
that is not a multiple of the part, and an index register of 64 bits.

The header of the importer names the source of each rule at the model pin
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`.

**Register without a value.** Each instruction that uses an `IMPLICIT_DEF` register reads a new
value, and all operands of that instruction with this register read the same value
([choices.md](../phase26/choices.md)). So with `%0 = IMPLICIT_DEF`, the two lanes of
`G_BUILD_VECTOR %0, %0` are equal. The importer writes one choice before the lanes of the operation. Two
instructions, two registers, two lanes of an `IMPLICIT_DEF` vector and two iterations of a loop have
independent choices.

## Registers

Lane `k` of the register `$r` with the type `<n x iw>` is the location `$r[k:nxiw]`.
If the two functions use a register with two shapes, or a vector and a part of its
register, the result is `UNSUPPORTED` with the reason `register-view`. Without this rule,
one register would be two independent inputs, and equal functions could get a
counterexample. Scalar tuples have the rules `register-alias` and `register-overlap` of
Phase 2.6 ([acceptance.md](../phase26/acceptance.md)).

## Composition

The instructions of different lanes are independent, so the changed regions of a block
can be interleaved. Then no interval of the block has only one region. The composer
tries again with an order in which each region is one interval
([region_schedule.py](../../integration/region_schedule.py)). `Program.Refines.reorder`
in [Reorder.lean](../../GMIR/Reorder.lean) goes back to the printed order. The kernel
checks that each instruction moves only over instructions that are independent of it.
There is no such theorem for `FPProgram`. So a function with a floating-point conversion,
`G_FCANONICALIZE` or an arithmetic operation ([floats.md](../families/floats.md)) keeps the printed order.

This order also gives a proof for scalar functions with an independent shared instruction
between the members of a changed region. There is no such order if the shared instruction
needs one member and another member needs the shared instruction. Then the composer asks
for another plan, and without a proof the result stays `REGIONS_PROVED`
([test_region_realign.py](../../tests/test_region_realign.py)).

Equal lanes, for example of a splat, are one output of a local statement. The optional
field `slots` of a step names that output for each register, and
`Rule.Valid.at` or `TrapValid.at` gives the statement with one output for each register.

[indexed.py](../../integration/indexed.py) proves local statements about an index
register. It makes one case for each position and one for all other values, so the lanes
stay arbitrary. The result is a proof attempt that Lean checks.

## Limits

- `G_IMPLICIT_DEF` and `G_FREEZE` of a vector have one independent choice for each lane.
  [Choices](../phase26/choices.md) has the rules and the limits of a function proof with
  such sites.
- A vector operation that reads an `IMPLICIT_DEF` register has a function verdict only if one operand of one
  instruction reads its result, until a freeze or a return. Other functions have the reason
  `ambiguous-undefined-value`.
- A vector operation that reads a register without a value on some paths only is opaque. An `undef` operand
  of a vector operation is not modeled.
- `G_IMPLICIT_DEF` of a vector is not in the denominator of F0 (`DEF.IMPLICIT_DEF.vector`). The class does not
  change. The function path has a model for it, because it is one undefined value for each lane.
- [vector-operations.md](vector-operations.md) has the lane-wise operations, reductions and bit conversions
  (C4 to C6). [vector-flow.md](vector-flow.md) has the facts and choices across blocks (C7).
- The rules of an operation are those of the model pin. An undefined mask element was not poison in each older
  LLVM revision. If a capture names a compiler of another revision, the reader refuses such an operation before it
  writes the scalar instructions of the lanes (`region_vector.revision_dependent`, reason `opcode-not-revision-stable`).
- In `c05_bounded_same_back` the index becomes poison on unsigned overflow.
  Masking the index bounds its defined values and preserves poison.
  See [poison inputs](facts.md#poison-inputs).

## The access under a branch

An access under a branch `i < 4` has function proofs in both directions (`c05_guarded_same`,
`c05_guarded_same_back`), and so has an access with a masked index. In the second direction the
access has its own comparisons and equal lanes, so an instruction of the context has several
partners or none ([Vectors across blocks](vector-flow.md#facts-of-lanes)).

## Acceptance cases

The pairs are in [vector_cases.py](../../tests/vector_cases.py).
[test_vector.py](../../tests/test_vector.py) runs them through `gmir diff` and strict
replay, and compares each verdict with an interpreter of the MIR text that uses nothing
of the pipeline.

| Case | Pairs |
| --- | --- |
| 27C01 | `c01_*`, `phi_*` |
| 27C02 | `c02_*`, `splat_trunc*` |
| 27C03 | `c03_*`, `Lanes.freeze_splat_to_splat_freeze`, `Lanes.splat_freeze_to_freeze_splat` |
| 27C04 | `c04_*` |
| 27C05 | `c05_*` |
| 27C06 | `c06_*` |
| 27C07 | `c07_*`, `test_illegal_forms_are_rejected` |
| 27C08 | `c08_*` |
| 27C09 | `c09_*`, `test_illegal_forms_are_rejected`, `test_other_forms_have_no_program` |

```sh
lake build
python3 -B tests/test_vector.py
```
