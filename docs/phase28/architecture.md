# Memory: architecture and execution scope

This document freezes the memory architecture (28G05) and the execution scope (28G06) of Phase 2.8.
[Verification scope](../verification-scope.md) has the boundary of the phases. [inventory.md](inventory.md)
describes the frozen lists.

**State after stage A.** Stage G made the definitions, their basic theorems and the memory part of the contract. Stage A
connected them to the function theorem. A pair gets a function verdict if each memory effect of both sides has a
meaning. [memory.md](memory.md) describes the theorem, the importer, the rules and the results. The drafts of 28B to 28D add
forms: [loads.md](loads.md), [forms.md](forms.md), [stores.md](stores.md), [resize.md](resize.md) and [bulk.md](bulk.md).

## Four concepts

Each concept has one definition. A later stage extends this definition and adds no second one.

| Concept | Definition | Responsibility | It does not contain |
| --- | --- | --- | --- |
| `MemoryEffect` | [MemoryEffect.lean](../../GMIR/MemoryEffect.lean) | One access request, as the instruction states it | The bytes, the permissions, a verdict |
| `MemoryState` | [MemoryEffect.lean](../../GMIR/MemoryEffect.lean) | The bytes of each store, and the permissions of each address space | Registers, the history of the accesses |
| `MemorySemantics` | [MemoryModel.lean](../../GMIR/MemoryModel.lean) | The results that one execution model permits for an effect in a state | The choice of what a caller sees |
| `ObservationPolicy` | [MemoryModel.lean](../../GMIR/MemoryModel.lean) | The bytes that a caller can see after a normal return | A rule about internal accesses |

The dependencies have one direction:

```text
registers → MemoryEffect → MemorySemantics → function theorem → contract
              MemoryState ↗        ObservationPolicy ↗
```

RegionCore knows none of these concepts. It has no address space and no wave.

### MemoryEffect

The fields are the kind, the address space or the frame object, the address register and its width, the size,
the alignment, the byte order, the extension, the value or the destination, the order (plain, volatile,
atomic), the guard, the lanes, the update of the address, the source of a bulk operation, and the
identity of the instruction. An effect names registers. An execution gives the address and the value. So one
instruction in a loop is one effect with several executions.

`MemoryEffect.supported` says which effects the sequential semantics interprets: a plain load or store of a
whole number of bytes, without extension, guard, update or lanes. The stages 28A to 28D extend it with the
operations of their package.

### MemoryState

A byte is eight bits or poison. The address spaces 0, 1 and 4 share one store, because their pointers name
the same bytes. The spaces 3 and 5 have one store each, and so has each frame object. The permission
belongs to the address space: a pointer that is valid in space 1 is not known to be valid in space 4.

A flat address can also name a byte of local or private memory. The state has no aperture. So a function that uses
space 0 together with space 3 or 5 must get no verdict.

### MemorySemantics

`sequential` is the only instance. For a supported effect its result is `MemoryEffect.run`: a new state, or
undefined behavior. The access is undefined if its address is poison, is not a multiple of the stated
alignment, wraps, or if one byte has no permission.

An effect that is not supported has **no result**. It is not undefined behavior, which would make each new program
correct, and it is not an operation without effect (`sequential_refuses`). The field `progress` says that a
covered effect always has a result, so no claim is true because an execution is missing.

### ObservationPolicy

Three things are different:

| Term | Meaning | Where it is |
| --- | --- | --- |
| Internal effect | One access | In the program only. It is in no event log |
| Final observable memory | The visible bytes at a return | Part of the result of the return, together with the registers of the same execution |
| Externally observable event | An entry of `NMachine.log` | None in this phase. An effect that needs one has no meaning |

The policy compares final bytes and not lists of accesses. So the new side can have another number or another order
of accesses (`store_twice` in [the tests](../../tests/MemoryModel.lean)). It must still keep
the validity of each access, the defined bytes, the results, and termination.

The contract selects the policy, from both programs and the target. A program does not select it: a
policy that sees fewer bytes accepts a wrong store, as an example in the tests shows. Bytes of a frame object are
invisible only if the trusted rule `region_memory.frame_values` shows for both programs that the address does not escape. If it does not,
the pair gets no verdict.

## A future execution model

The interfaces permit a second model without a change of the effect, the pointer or the object:

1. Add an instance of `MemorySemantics` for its states. `MemoryEffect` already has the order and the instruction identity.
2. Add a value for `model` and `scope`, and the value of `interference` that is right for it.
3. Prove a function theorem for it. A theorem about `sequential` does not apply.

[tests/MemoryModel.lean](../../tests/MemoryModel.lean) checks that this is possible. `Disturbed` lets an
environment change the memory before each access. With an environment that does nothing, its results are those of `sequential`
(`no_other_agent`). With another environment they are not (`not_concurrent`). `Disturbed` is an example
for this test. It is no model of a wave, and no verdict uses it.

## The contract

`ComparisonContract/v1`, revision 10, has the optional part `memory`. [region_memory.py](../../integration/region_memory.py)
calculates it from the two graphs and the two target descriptions. A pair without a memory
effect and without a pointer has no such part. A pair with pointers only has it, because the widths and the
null values are in it. The optional part `placement` names the assumptions about the addresses of objects
([pointers.md](pointers.md)).

| Field | Value | Meaning |
| --- | --- | --- |
| `model`, `modelVersion` | `sequential`, 3 | The semantics. A change of a meaning needs a new version |
| `scope` | `one-execution-context` | At most one wave |
| `interference` | `no-other-agent` | An **assumption** of the claim: no other agent changes the memory that the function reads, and none sees an intermediate state |
| `observation` | `returns-and-final-memory` | The returned registers and the final visible bytes, from one execution |
| `alias` | `unknown-without-proof` | Two addresses can be equal or overlap until a proof says that they do not |
| `validity` | `checked-at-each-access` | A valid access is no premise. An invalid access of the old side is undefined behavior; one that only the new side has is a difference |
| `bytes` | `defined-or-poison` | An **assumption** about the entry state: no byte is `undef`. See below |
| `stores` | One fixed text | Which address spaces share bytes (`Place.store`). The spaces 0, 1 and 4 are one memory. Different stores have no common byte |
| `constants` | One fixed text | An **assumption** about the entry state: a byte that space 4 can read is not writable through space 0 or 1 (`MemoryContract.Entry.constant`). A pair that reads space 4 and writes space 0 or 1 has `constantRead`, and its report row names the assumption |
| `aliases`, `objects`, `copies` | One fixed text each | The alias assumption, the object validity and the meaning of a bulk copy ([composition.md](composition.md)) |
| `accesses` | `none`, `unmodeled`, `modeled` | `none`: no instruction of the pair can access or order memory. `unmodeled`: one can, and no function claim is possible. `modeled`: each one has a meaning |
| `layout` | `little-endian`, `big-endian`, `unknown` | From the data layout of both modules |
| `addressSpaces` | Space, pointer width, index width, null value, spaces that can name one byte | Only the spaces 0, 1, 3, 4 and 5, and only if the layout states the expected widths |

A pair with `modeled` accesses also has the observation. Both modules must agree on a known byte order.
The importer binds it to the two machine summaries and to every stated and expanded access, including FP and
vector accesses. Vector lanes stay in address order. Within a lane or scalar word, byte offset `i` selects
significance slot `i` for little endian and `size - 1 - i` for big endian.
The search, Lean execution, proof relations and witness replay use that same map.
On `aarch64_be` and `arm64eb`, only explicitly specified integral AS0 with 64-bit pointer and index is modeled.
No AMDGPU-specific address spaces are inferred there. The AMDGPU packing shortcut remains little-endian only.

| Field | Meaning |
| --- | --- |
| `observed` | Each byte of each address space at a return |
| `spaces`, `pointers` | The address spaces that the two functions access, and the width of their pointers |
| `frames` | The frame objects that they access: the name, the size, and `observed`, which is false because the address does not escape |
| `copied` | Present if the pair has a copy, so the assumption `copies` is a condition of its claim |
| `premises` | The promises of the caller, for example `noalias`. No proof uses them, and no refutation is possible with one |

The interference assumption is no fact about the program. The address space gives no reason to believe that global or local memory is private.
A verdict is no claim about threads, waves or a complete kernel. Example: the exchange of two stores without overlap can be proved here, although
another wave can see the difference.

`mayAlias` is about spaces, not about two addresses. A pair of spaces that is not in it has no common byte. A pair that is in it gives no information.

### Bytes that are `undef`

LLVM memory can hold `undef`: a load from an `alloca` without a store gives an undefined value (LangRef, `alloca`). `MemoryState`
has no such byte. The difference is important. Two loads of one `undef` byte can give two values, but two loads of one
defined byte cannot. So the replacement of one load by two can be proved here, and it is wrong for an `undef` byte.

- The contract names the assumption for the memory that exists at the entry. A claim says nothing about an entry state with an `undef` byte.
- The first bytes of a frame object are `undef` in LangRef and poison in the model. An old side with poison permits each new side. So a
  proof needs that the old side never loads such a byte (`uninitialized-memory`), and a refutation needs that the new side never
  loads one (`MemoryProgram.readsDefined`). In each other case there is no verdict.

### Identity

The part is in the digest of the contract, and the semantic key and the manifest contain this digest. Strict replay calculates
the part again from the stored MIR, and refuses

- another value in a field,
- evidence without the part for a pair with a memory effect or a pointer, and evidence with the part for another pair,
- a function claim for a pair with an access that has no meaning, or without the observation (`contract.memory_gaps`),
- a refutation whose frame objects have no possible place (`region_memory.require_frames`).

So old evidence without the part, or of another model, cannot decide a request with memory. The tests are in
[test_memory_contract.py](../../tests/test_memory_contract.py).

## Refused effects

Volatile and atomic accesses, fences, barriers, unknown calls and unknown memory effects keep their gap, and the function gets
no verdict. The memory part of the contract gives them no meaning. If only one side has such an instruction, the
pair still gets no verdict. The interpretation of a new form always starts here: without a rule there is no verdict.

The memory event of an instruction in the graph has the kind, the volatile flag, the orders and the fence flag. The kind is
the gap: `memory-effect`, `atomic-effect` or `fence-effect`, and `volatile-effect` for a volatile access. So a rule for plain
accesses cannot permit an atomic access or a fence. Some opcodes have an effect and no event, because the reader gives them
another gap. `region_memory.EFFECTS` lists them. Add an opcode there before you remove its gap.

A frame object permits an access in `[0, size)` only (`frameAccess` in [Pointer.lean](../../GMIR/Pointer.lean)). An address
below the base gives no result: its offset wraps to a value after the end (`frame_access_inside`, `frame_access_below`).

## Obligations of the next stages

| Stage | Obligation |
| --- | --- |
| 28B, 28C, 28D | Extend `supported` and `run`, with the theorems of the ledger. No second semantics |
| 28D | Closed: [bulk.md](bulk.md), [composition.md](composition.md) and the record of the phase, [acceptance.md](acceptance.md) |
| 2.9 | Floating-point accesses use the same effects and states. The memory layer moves bits. The format layer gives them a value |
