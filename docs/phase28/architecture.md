# Memory: architecture and execution scope

This document freezes the memory architecture (28G05) and the execution scope (28G06) of Phase 2.8.
[Verification scope](../verification-scope.md) has the boundary of the phases. [inventory.md](inventory.md)
describes the frozen lists.

**State.** Stage G made the definitions, their basic theorems and the memory part of the contract. The drafts of 28A to 28C
connect the definitions to the function theorem: [memory.md](memory.md), [loads.md](loads.md), [stores.md](stores.md) and
[forms.md](forms.md). A pair gets a function verdict only if each of its memory effects has a model.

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
invisible only if a proof shows that the address does not escape. Without this proof they are visible, or the pair gets no verdict.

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

`ComparisonContract/v1`, revision 7, has the optional part `memory`. [region_memory.py](../../integration/region_memory.py)
calculates it from the two graphs and the two target descriptions. A pair without a memory
effect and without a pointer has no such part. A pair with pointers only has it, because the widths and the
null values are in it. The optional part `placement` names the assumptions about the addresses of objects
([pointers.md](pointers.md)).

| Field | Value | Meaning |
| --- | --- | --- |
| `model`, `modelVersion` | `sequential`, 2 | The semantics. A change of a meaning needs a new version |
| `scope` | `one-execution-context` | At most one wave |
| `interference` | `no-other-agent` | An **assumption** of the claim: no other agent changes the memory that the function reads, and none sees an intermediate state |
| `observation` | `returns-and-final-memory` | The returned registers and the final visible bytes, from one execution |
| `alias` | `unknown-without-proof` | Two addresses can be equal or overlap until a proof says that they do not |
| `validity` | `checked-at-each-access` | A valid access is no premise. An invalid access of the old side is undefined behavior; one that only the new side has is a difference |
| `bytes` | `defined-or-poison` | An **assumption** about the entry state: no byte is `undef`. See below |
| `addressing`, `aliases`, `objects`, `copies` | One sentence each | The meaning of the address spaces, of overlap, of permissions and of a copy. [composition.md](composition.md) has them |
| `accesses` | `none`, `unmodeled`, `modeled` | `none`: no instruction of the pair can access or order memory. `unmodeled`: one can, it has no model, and no function claim is possible. `modeled`: each such instruction has a model |
| `layout` | `little-endian`, `big-endian`, `unknown` | From the data layout of both modules |
| `addressSpaces` | Space, pointer width, index width, null value, spaces that can name one byte | Only the spaces 0, 1, 3, 4 and 5, and only if the layout states the expected widths |

If each effect of the pair has a model, the part also has the observation: `observed`, `spaces`, `premises` and `frames`.
[memory.md](memory.md) defines these fields, and `pointers`. The model of the accesses is little-endian, so another `layout` gives no
observation. Without the observation the pair gets no function verdict.

The interference assumption is no fact about the program. The address space gives no reason to believe that global or local memory is private.
A verdict is no claim about threads, waves or a complete kernel. Example: the exchange of two stores without overlap can be proved here, although
another wave can see the difference.

`mayAlias` is about spaces, not about two addresses. A pair of spaces that is not in it has no common byte. A pair that is in it gives no information.

### Bytes that are `undef`

LLVM memory can hold `undef`: a load from an `alloca` without a store gives an undefined value (LangRef, `alloca`). `MemoryState`
has no such byte. The difference is important. Two loads of one `undef` byte can give two values, but two loads of one
defined byte cannot. So the replacement of one load by two can be proved here, and it is wrong for an `undef` byte.

- The contract names the assumption for the memory that exists at the entry. A claim says nothing about an entry state with an `undef` byte.
- A frame object is not in the entry state. Its first bytes are `undef`, and not poison. Stage 28A must model a load of them as a choice of
  a value for each load, or give no verdict. To use poison there is wrong: an old side with poison permits each new side.

### Identity

The part is in the digest of the contract, and the semantic key and the manifest contain this digest. Strict replay calculates
the part again from the stored MIR, and refuses

- another value in a field,
- evidence without the part for a pair with a memory effect or a pointer, and evidence with the part for another pair,
- a function claim for a pair with an access that has no model, or without the observation (`contract.memory_gaps`).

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
| 28A | The first bytes of a frame object, as stated above. The function theorem with registers and memory, its conclusion in `RegionCore.BehaviorRefines`. One importer from the MIR to `MemoryEffect`. The observation for a function without a register result. Then `memory_gaps` gives the gap only for an effect without a meaning |
| 28B, 28C, 28D | Extend `supported` and `run`, with the theorems of the ledger. No second semantics |
| 28D | Close each subcase, and each `WAITS FOR` entry |
| 2.9 | Floating-point accesses use the same effects and states. The memory layer moves bits. The format layer gives them a value |
