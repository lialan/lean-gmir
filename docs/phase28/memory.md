# Memory: effects, state, observation and proof

This document gives the meaning of memory accesses in the theorem about a whole
function (Phase 2.8, A3 and A4). [pointers.md](pointers.md) gives the meaning of
addresses. The tests are [test_memory.py](../../tests/test_memory.py),
[memory_cases.py](../../tests/memory_cases.py) and
[RegionMemory.lean](../../tests/RegionMemory.lean).

## What a verdict states

A verdict about a function with memory compares complete executions in one
execution context. For each entry state that the contract admits, each result of
the new function is a result that the old function allows. A result is the returned
registers and the final bytes of memory, from the same execution.

The claim assumes that no other agent changes the memory while the function runs,
and that no other agent sees an intermediate state. The contract states this as
`interference: no-other-agent`. The verdict is no claim about threads, waves or a
complete kernel. The tool does not infer that global or local memory is private.

## Four concepts (input for 28G05)

| Concept | Definition | Responsibility |
| --- | --- | --- |
| Effect | `MemoryEffect` in [MemoryEffect.lean](../../GMIR/MemoryEffect.lean) | What one instruction requests: kind, place, address, size, alignment, value, order, lanes, guard, update, source, origin |
| State | `MemoryState` in the same file | The bytes of each store and the permissions of each address space |
| Semantics | `MemoryEffect.run` in the same file | The result and the next state for an effect in a state, or undefined behavior |
| Observation policy | `MemoryContract.observes` in [MemoryProgram.lean](../../GMIR/MemoryProgram.lean), for the general `ObservationPolicy` in [MemoryModel.lean](../../GMIR/MemoryModel.lean) | The bytes that a caller can see after the return |

Dependencies go in one direction: the effect depends on registers only, the
semantics on the effect and the state, the program on the semantics, and the
contract on the program. A new execution model can keep `MemoryEffect` and the
address semantics, and replace `MemoryEffect.run` and the state.

There is one importer, `region_memory.access`, and one semantics. The effect of an
instruction is part of the Lean program. Lean prints each program back with each
field, and the tool compares it with the effects that it reads from the MIR.

## The contract (input for 28G06)

`ComparisonContract/v1` has the optional part `memory`. It is part of the contract
digest, thus of the semantic key. Each pair with a memory effect has the part.
[architecture.md](architecture.md) defines the fields that the model and the target give. A pair has `observed`,
`spaces`, `frames` and `premises` only if each effect has a model.

| Field | Value |
| --- | --- |
| `model`, `modelVersion`, `scope`, `interference` | `sequential`, 2, `one-execution-context`, `no-other-agent` |
| `addressing`, `aliases`, `objects`, `copies` | The other assumptions of the model, see [composition.md](composition.md) |
| `layout` | From the data layout that the target must state. A claim needs `little-endian` |
| `observed` | Each byte of each address space at a return |
| `spaces`, `pointers` | The address spaces that the two functions access, and the width of their pointers |
| `frames` | The accessed frame objects, with size and `observed: false` |
| `premises` | Promises of the caller in the IR header that the model does not have, for example `noalias` |

Both graphs and the two profiles give this part. No search result, and neither
function alone, can change it. Strict replay calculates it again from the stored
MIR.

### Entry states

- Each byte has any value or is poison. Each address space has any permissions.
- Memory that a pointer of space 4 can read is not writable.
- A frame object is live, has its size, and is not initialized.

### Observation

Three things are different:

- An internal effect is one access. It is in no event log. Two functions can have
  different numbers and orders of accesses.
- The final observable memory is part of the result of a return.
- An externally observable event is an entry of `NMachine.log`. This contract has
  no events (`NMachine Empty`). Each effect that needs one has no model.

A frame object is not observed, because its lifetime ends at the return. This needs
that its address stays in the function. Each use of the address other than an access,
a copy or an addition gives `escaped-object` and no verdict.

A function without a register result has a valid contract if the memory part exists.
A function with neither has none: `no observable output`. If the memory part is not
sure, the reason is the name of the gap, for example `volatile-effect`.

## Undefined behavior and poison

An access is undefined if its address is poison, is not a multiple of the stated
alignment, or wraps around the address space, or if a byte has no permission. To
form such an address is defined. A load of a poison byte gives poison.

LangRef gives `undef` for a byte that is not initialized. The model gives poison,
which allows more. Thus a proof needs that the old function never reads such a byte
(`uninitialized-memory`), and a refutation needs that the new function reads none
(`MemoryProgram.readsDefined`).

## Spaces

| Space | Store | Note |
| --- | --- | --- |
| 0, 1, 4 | One store | Their pointers name the same bytes |
| 3, 5 | One store each | Not together with space 0: `mixed-address-spaces` |
| Frame object | One store for each object | An address is an offset in the object |

## Proof and refutation

`region_memory_search.compose` proposes one step for each instruction. Lean checks
each step (`MemorySim` in [MemorySim.lean](../../GMIR/MemorySim.lean)), each edge and each
block, and `MemoryProgram.refines_of_blocks` in [MemoryFlow.lean](../../GMIR/MemoryFlow.lean)
gives the theorem for all paths and loops. [forms.md](forms.md) describes what is known at
the entry of a block.

| Rule | Use |
| --- | --- |
| `load`, `store` | One access of each side at the same place |
| `oldLoad`, `oldStore` | An access that only the old side has. A store makes its bytes different until a later store covers them. |
| `newLoad`, `newStore` | An access that repeats an earlier access of the old side with a known value |
| `sums` | Address arithmetic: equal root and equal constant |
| `congr`, `again` | The same operation on related operands |
| `site` | One choice on both sides |
| `known`, `narrow`, `choose`, `forgetSite` | Known bits of loaded values, see [loads.md](loads.md) |
| `passed`, `safe`, `cases`, `distant`, `rewrite`, `between`, `oldSite`, `newSite` | Copies, moves and unused choices, see [bulk.md](bulk.md) |
| `merge` | Known bits of a value from two values, see [forms.md](forms.md) |
| `learn` | Ranges without a common byte, and values that come from several stores, see [stores.md](stores.md) |

If a choice of the source has no reader, `MemoryProgram.not_refines_without` removes it before the
enumeration ([composition.md](composition.md)).

`region_memory_search.refutation` proposes an entry state and one execution of the
new side. The kernel runs the old side with each choice, and compares registers and
bytes together (`MemoryProgram.refutes`). Limits of a refutation:

- No verdict if the contract has `premises`.
- No object is at address 0 of the spaces 0, 1 and 4.
- The alignment of a frame object must give the alignment of each access.
- It does not cover a new function that diverges.

## Effects without a model

`MemoryEffect.supported` is false for them and the importer names the gap. They are
never pure and never removed.

| Gap | Effect | Owner |
| --- | --- | --- |
| `volatile-effect`, `atomic-effect` | Volatile and atomic access | Outside Phases 2.6 to 2.9 |
| `unmodeled-memory-opcode` | Fence, atomic operation | Outside Phases 2.6 to 2.9 |
| `unmodeled-bulk-operation` | A copy or a fill with a form outside [bulk.md](bulk.md) | None |
| `unmodeled-memory-width` | A memory type with a part of a byte | None |
| `unmodeled-memory-operand` | A vector access with a type outside [forms.md](forms.md) and [resize.md](resize.md) | None |
| `unmodeled-memory-operand` | Vector load with a form that [forms.md](forms.md) excludes | None |
| `unmodeled-memory-attribute` | `dereferenceable`, `invariant`, `non-temporal`, metadata | None. 28B04 permits a gap. |
| `multiple-memory-operands` | More than one memory operand | None. 28B04 permits a gap. |

## Ledger of 28A09 to 28A16

P is proved, R is refuted, G is no verdict, T is a theorem. The names are pairs of
`memory_cases.py`. 28A01 to 28A08 are in [pointers.md](pointers.md).

| Subcase | Evidence | Status |
| --- | --- | --- |
| 28A09 | `store_value` R, `store_deleted` R | closed |
| 28A10 | `frame_two_stores`, `frame_no_store` P, `frame_escaped_store`, `frame_escaped_return` G | closed |
| 28A11 | `MemoryState.store_other`, `MemoryEffect.run_frame` T, `adjacent_byte` R | closed |
| 28A12 | `choice_one` P, `choice_split` R | closed |
| 28A13 plain load and store | `run_load`, `run_store`, `run_poison`, `run_denied`, `load_store` T, `space_*` P | closed |
| 28A13 extending load | `MemoryEffect.expand_runs` T, `fuse_*` of `load_cases.py` P | closed |
| 28A13 indexed load, vector load | `IndexedLoad.expand_runs`, `VectorLoad.expand_runs` T, `index_*`, `vector_*` of `form_cases.py` P and R | closed |
| 28A13 truncating and indexed store | `truncate_runs`, `indexed_runs` T, `narrow_*`, `index_*` of `store_cases.py` P and R | closed |
| 28A13 vector store | `VectorLoad.store_runs`, `storeLanes_get`, `storeLanes_other` T, `vector_store_cases.py` P and R | closed |
| 28A13 bulk operations | `move_runs`, `CopyTest.program_runs`, `fill_runs` T, `bulk_cases.py` P and R | closed |
| 28A14 plain load and store | `run_frame`, `run_reads` T, `Kernel` tests, `test_a_removed_effect_is_rejected` | closed |
| 28A14 conditional access | `branch`, `branch_used` P, `branch_speculated`, `branch_deleted` R | closed |
| 28A14 repeated access in a loop | `loop` P, `loop_value` R, `loop_*` of `composition_cases.py` P and R | closed |
| 28A14 extending load | `extending_*`, `any_extending_*` of `load_cases.py` P and R, `test_a_changed_extension_is_rejected`, `test_the_register_width_is_not_the_size` | closed |
| 28A14 indexed load, vector load | `index_unused`, `vector_unused` P, `index_new`, `vector_new_range`, `vector_unused_new` R, `vector_gap_*` G of `form_cases.py`, `test_a_changed_form_is_rejected`, `test_a_smaller_effect_is_rejected` | closed |
| 28A14 truncating and indexed store | `narrow_deleted`, `narrow_new`, `index_dead_deleted`, `index_new` of `store_cases.py` R | closed |
| 28A14 vector store | `new_store`, `new_range` R, `gap_*` G of `vector_store_cases.py`, `test_a_smaller_effect_is_rejected` | closed |
| 28A14 bulk operations | `copy_deleted`, `nothing_read`, `nothing_one` R, `unknown_*` G of `bulk_cases.py` | closed |
| 28A15.1 forwarding | `forward`, `forward_apart` P, `forward_alias` R | closed |
| 28A15.2 redundant load | `load_twice` P, `load_twice_store` R | closed |
| 28A15.3 dead store | `dead_store` P, `dead_store_read`, `dead_store_partial` R | closed |
| 28A15.4 deleted store | `store_deleted` R | closed |
| 28A15.5 new access | `new_load`, `new_store_same`, `new_alignment` R | closed |
| 28A15.2, 28A15.5 with extending loads | `repeat_*`, `extending_*` of `load_cases.py` | closed |
| 28A15 with truncating and indexed stores | `narrow_*`, `index_*` of `store_cases.py` | closed |
| 28A15 with indexed and vector loads and over edges | `index_chain`, `vector_twice`, `vector_after_store`, `flow_*` of `form_cases.py` | closed |
| 28A15 with the memory optimizations of C | `forward*`, `dead_*`, `merge_*` of `resize_cases.py` | closed |
| 28A15 with bulk operations | `copy_loaded`, `copy_frame`, `fill_loaded`, `copy_itself` of `bulk_cases.py`, `copy_then_*`, `fill_then_*` of `composition_cases.py` | closed |
| 28A16.1 | `only_memory` P | closed |
| 28A16.2 to 28A16.5 | `only_memory_value`, `_address`, `_deleted`, `_wide` R | closed |
| 28A16.6 | `only_memory_volatile`, `nothing` G | closed |
| 28A16.7 | `only_memory_moved` R, `only_memory_hidden` G, `test_no_document_can_make_the_observation_smaller` | closed |

An entry with an owner stays in the denominator. The owner package must close it
with the same effect, state and contract.
