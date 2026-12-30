# Memory in the function theorem

This document describes stage 28A: the observation of memory (A3) and the typed memory effect (A4) in production.
[architecture.md](architecture.md) defines the four concepts and the contract. [pointers.md](pointers.md) defines the addresses.
The drafts of the later stages use the same effect, state and contract: [loads.md](loads.md), [forms.md](forms.md), [stores.md](stores.md),
[resize.md](resize.md), [bulk.md](bulk.md) and [composition.md](composition.md).

## What a verdict states

`PROVED` means `MemoryProgram.Refines` ([MemoryProgram.lean](../../GMIR/MemoryProgram.lean)), which is
`RegionCore.BehaviorRefines` for a machine with registers and memory. For each entry state that the contract
admits, each result of the new function is a result that the old function permits. One result is the returned registers **and**
each observed byte of one execution. Undefined behavior and divergence of the new function also need a match.

`REFUTED` means the negation of the same statement. The evidence has one entry state. The kernel runs the new function one time and
the old function with each choice, and finds a difference for each old execution
([MemoryRefute.lean](../../GMIR/MemoryRefute.lean)).

Both are claims about one execution context. Each one names `memory-interference:no-other-agent` and
`memory-bytes:defined-or-poison` in the report and in the answer of strict replay. Neither is a claim about threads or waves.

### The entry states

| Condition | Definition | Reason |
| --- | --- | --- |
| A frame object is live, has its size, and permits an access in `[0, size)` only | `MemoryContract.Entry.live` | The stack table |
| The bytes of a frame object are not initialized | `MemoryContract.Entry.fresh` | LangRef, `alloca` |
| A byte that space 4 can read is not writable through space 0 or 1 | `MemoryContract.Entry.constant` | AMDGPUUsage, address space 4 |

A state with these conditions always exists (`entryMemory_entry`), so no claim is true because an entry state is missing.
There is no other condition: a pointer argument can be invalid, and two pointer arguments can be equal.

### What is observed

Each byte of each address space is observed at each return. A frame object is not observed, because its lifetime ends at the
return. This is permitted only if its address stays in the function. `region_memory.frame_values` permits these uses of the address: a
copy, the first operand of an addition, and the address of a load or a store. Each other use has the gap `escaped-object`, and
the pair gets no verdict. The number under the address (before the alignment mask) has one permitted use, the mask.

Both graphs and this rule give the contract. A function does not select it. Strict replay calculates it again from the stored
MIR. A contract that observes more gives a stronger claim (`MemoryProgram.Refines.observe_less`).

### Internal effects and observation

A load or a store is an internal step. It is in no event log (`MemoryProgram.silent`), so the two functions can have different numbers
and orders of accesses. [MemoryProjection.lean](../../GMIR/MemoryProjection.lean) connects the accesses to the observation:

| Theorem | Statement |
| --- | --- |
| `MemoryRuns.traced`, `MemoryTrace.length` | Each normal execution has a list of its accesses with one entry for each access |
| `MemoryTrace.frame` | A byte outside each written range keeps its value, and no permission changes |
| `MemoryTrace.hidden` | An execution that writes only bytes that the policy hides has no visible effect |

An access with undefined behavior has no list. The execution is then undefined, and the contract compares that.

### A function without a register result

The memory observation alone is a complete observation (`contract.build`). The check for an observation stays. A pair without a
register result and without a memory observation has no contract and gets no verdict: `no observable output`, or the gap of the effect
that has no model.

## From MIR to a memory effect

`region_memory.access` is the only importer. It reads the opcode, the types, the memory operand and the address, and gives one
`MemoryEffect`. Lean prints both programs again, and the checker compares this text with the import of the graph. So a proof about
another effect is refused.

| Form | Meaning |
| --- | --- |
| `G_LOAD`, `G_STORE` of an integer or a pointer of the spaces 0, 1, 3, 4 and 5, with the width of the register | `MemoryEffect.run` |
| `G_LOAD`, `G_ZEXTLOAD` and `G_SEXTLOAD` of fewer bytes than the register has | `MemoryEffect.expand` ([loads.md](loads.md)) |
| `G_STORE` of fewer bytes than the register has, `G_INDEXED_STORE` | `MemoryEffect.truncate`, `MemoryEffect.indexed` ([stores.md](stores.md)) |
| `G_LOAD`, `G_STORE` of a vector of integers in one address space or in a frame object | `MemoryEffect.vector` ([stores.md](stores.md)) |
| The address is poison, not a multiple of the alignment, or wraps; or a byte has no permission | Undefined behavior |
| A store in space 4 | `store-to-constant-memory` |
| Indexed load, vector load | [forms.md](forms.md) |
| Truncating store, indexed store, vector store | [stores.md](stores.md), [resize.md](resize.md) |
| Copy, move and fill of a fixed length | [bulk.md](bulk.md). Another form has the gap `unmodeled-bulk-operation` |
| Another opcode, for example `G_ATOMICRMW_ADD`, `G_FENCE` | `unmodeled-memory-opcode` |
| A memory type with a part of a byte, or a value or a lane whose size is not a power of two | `unmodeled-memory-width` |
| A vector access with a type outside [forms.md](forms.md) and [resize.md](resize.md) | `unmodeled-memory-operand` |
| `volatile`, or an atomic order | `volatile-effect`, `atomic-effect` |
| `invariant`, `dereferenceable`, `non-temporal` or metadata | `unmodeled-memory-attribute` |
| No memory operand, more than one, or one that contradicts the instruction | `missing-memory-operand`, `multiple-memory-operands`, `contradictory-memory-operand` |
| Space 0 together with space 3 or 5, on one side or on different sides | `address spaces 0 and 3 can name the same memory`, or the same text with 5 |
| A stored value or an address that depends on `undef` before a freeze | `ambiguous-undefined-value` |
| A PHI, or a physical register, with a value from `IMPLICIT_DEF` on some paths | `implicit-def-copy`, as in a function without memory |
| `G_FPEXT`, `G_FPTRUNC` or `G_FCANONICALIZE` in a function with memory | [FP memory](../phase29/vectors-memory.md) preserves the joint choice across registers and bytes |

In a sequential refutation, an object must have a representable one-past address (LLVM LangRef.md, line 3797).
AMDGPU may widen a load through its alignment, including in constant space 4
(AMDGPULegalizerInfo.cpp, line 588 and AMDGPURegBankLegalizeHelper.cpp, line 452).
For an over-aligned source load the contract records
`memory-readExtent:source-load-readable-through-alignment`. The witness checker requires uniform
permissions through each aligned block of the backing store. For a frame load the declared object
size and offset can establish that the complete block fits. Otherwise the search excludes the final
partial block on the source side. The kernel also checks that every source execution returns with
that tail inaccessible. This stronger check can miss witnesses that use the tail for unrelated
accesses. The original object sizes still apply to both programs in the refutation.
Proofs still quantify over the full permission model.
Unsupported caller promises such as `dead_on_return`, `readnone`, `readonly` or `writeonly` block
refutation. A dereferenced flat-to-local conversion also needs an aperture premise. The sequential
noninterference assumption applies throughout, even for global and LDS objects.

A gap ends the verdict for the function. No effect is removed, and no effect is taken as an operation without effect.

### Two rules about bytes that are not initialized

LangRef gives `undef` for such a byte, and the model has poison, which permits more.

- A proof needs that the old function never loads such a byte of a frame object (`uninitialized-memory`).
- A refutation needs that the new function never loads one (`MemoryProgram.readsDefined`).

## The rules of a proof

The search ([region_memory_search.py](../../integration/region_memory_search.py)) proposes a list of steps, and the kernel checks
each one. It has no list of cases. [forms.md](forms.md) describes what is known at the entry of a block. The relation of the memories (`MemRel` in [MemorySim.lean](../../GMIR/MemorySim.lean)) has the known
values of bytes (`held`), the bytes that can be different (`dirty`), and the frame objects that nobody reads later (`lost`).
The document `memory.json` has this relation for the entry of each block (`entry`), see [stores.md](stores.md).

| Step | Theorem | Use |
| --- | --- | --- |
| `load`, `store` | `MemorySim.load`, `MemorySim.store` | The same access on both sides |
| `oldLoad` | `MemorySim.oldLoad` | A load that the new function does not have, and forwarding |
| `newLoad` | `MemorySim.newLoad` | An additional load of bytes that the old function accessed |
| `oldStore` | `MemorySim.oldStore` | A dead store, or a store to an object without observation |
| `newStore` | `MemorySim.newStore` | A store that writes the value that the bytes have |
| `pair`, `again`, `sums`, `site` | `InstsSim.congr`, `MemorySim.again`, `MemorySim.sums`, `ChoicesSim.same` | Equal operations, equal sums with constants, equal choices |
| `certified` | `MemorySim.certified` | A changed calculation with the local certificate of its region |
| `known`, `narrow`, `choose`, `forgetSite` | [loads.md](loads.md) | Known bits of loaded values |
| `passed`, `safe`, `cases`, `distant`, `rewrite`, `between`, `newSite` | [bulk.md](bulk.md) | Copies, moves and unused choices |
| `merge` | [forms.md](forms.md) | Known bits of a value from two values |
| `learn` | `MemorySim.learn` | Ranges without a common byte, and values that come from several stores ([stores.md](stores.md)) |
| `poison` | `MemorySim.poison` | A poison register of the old function stands for each value of the new function |
| `fade` | `MemorySim.fade` | The new function can have any bytes where the old function stored poison |
| `weave`, `split` | `MemorySim.weave`, `MemorySim.split` | Accesses with other sizes ([resize.md](resize.md)) |
| `region` | `MemorySim.region` | A complete region of the old function that the new function does not have ([summary.md](summary.md)) |
| `forgetChoice` | `MemorySim.forgetChoice` | A dead `G_IMPLICIT_DEF` or `G_FREEZE` that only the old function has |

`Inst.fold` calculates an operation with constant operands. A `certified` step reads constants of the new side, so a relation of the
registers can have constants. Only `newOnly`, `again`, `sums` and `certified` add one. If no proof with a certificate exists, the search
tries without certificates. At a return, `dirty` must have no observed byte (`MemRel.closed`).

Two accesses do not overlap only if they have one base and their constant offsets show it, if their stores are different
(`Span.apart`), or if the facts of the path show it (`MemRel.evidence`, [stores.md](stores.md), [bulk.md](bulk.md)). Without such a fact, two pointer
arguments in the spaces 0, 1 and 4 can always overlap.

## Limits of a refutation

If a choice of the source has no reader, `MemoryProgram.not_refines_without` removes it before the enumeration
([composition.md](composition.md)). A refutation does not cover a new function that diverges.

- An argument attribute such as `noalias`, `align` or `dereferenceable` is a promise that the model does not have. A
  refutation then has the gap `unmodeled-premise`. A proof covers more states, so it is correct.
- No byte is at address 0 in spaces 0, 1 and 4. No address space permits its last byte in a witness.
- Each frame object must have a possible place: aligned, above null, below the limit of the private space, and apart from each
  other object and from other private memory (`require_frames`).
- A stated alignment of an access to a frame object must follow from the alignment of the object.

These wrong pairs can stay `UNKNOWN` or `UNSUPPORTED`. No wrong verdict follows from them.

- The new function loads a byte of a frame object that is not initialized (see above).
- A function has the address of a frame object and no access to it (`a refutation cannot select the address`).

## Results on real AMDGPU pairs

The [real AMDGPU fixtures](../../tests/gmir/fixtures/memory) cover 29 changed functions with modeled accesses.
`test_memory.Real` checks their verdicts and strict replay. Thirteen have function proofs, including the
extending loads in [loads.md](loads.md). [stores.md](stores.md#real-workloads) covers additional vector loads.

| Pair | Change |
| --- | --- |
| `combine-add-nullptr`, `store_via_constant_null` | The address is null plus a constant |
| `combine-shifts`, `combine_ashr2` and `combine_shl` | A stored constant |
| `postlegalizer-combiner-zextload-from-and`, `zextload_from_inreg` | A mask after a load, with a region certificate |
| `postlegalizer-combiner-sextload-from-sextinreg`, `sext_inreg_8_sextload_s8`, `sext_inreg_8_sextload_s32`, `sext_inreg_16_sextload_s16`, `sext_inreg_16_sextload_s32` | A load and a sign extension in the register become an extending load ([loads.md](loads.md)) |
| `postlegalizer-combiner-zextload-from-and`, `zext_inreg_8_zextload_s32`, `zext_inreg_16_zextload_s32`, `zext_inreg_8_zextload_s8`, `zext_inreg_16_zextload_s16` | A load and a mask become an extending load ([loads.md](loads.md)) |
| `regbankcombiner-redundant-and`, `replaceRegWith_requires_copy` | A mask of a comparison result of 32 bits. The result is 0 or 1 ([truths](../families/truths.md)) |

The other 16 have no function verdict. For no pair is a memory rule missing, and no acceptance ID needs them. They are open limits of the phase
([acceptance.md](acceptance.md#open-limits)):

| Pair | Reason | Cause | Missing part |
| --- | --- | --- | --- |
| `combine-shifts`: `combine_ashr`, `combine_lshr` | `unmodeled-effect` | The stored value is a shift of `llvm.amdgcn.workitem.id.x`. The range of this intrinsic (0 to 1023) makes the result 0, and the graph has no such fact | The range of an intrinsic as a fact |
| `prelegalizer-combiner-divrem`: `test_sdiv_srem`, `test_srem_sdiv`, `test_udiv_urem`, `test_urem_udiv`, their `_v2` and `_v4` forms, `test_sdiv_srem_extra_sdiv`, `test_sdiv_srem_extra_srem` | `memory: block 0 has no proof with these rules` | A division can trap. The new function has one `G_SDIVREM` or `G_UDIVREM` for two divisions, and no step relates them. A certificate of a region with a trap is not a premise of `MemorySim.certified` | A rule for a certificate with a trap |

## Acceptance

[memory_cases.py](../../tests/memory_cases.py) has the pairs, with the result that was written before the first run, and
`ID` maps each acceptance ID to them. Each pair goes through `gmir diff` and strict replay. An interpreter of the MIR text that shares no
code with the pipeline checks each verdict. `test_memory.Forged` changes the evidence and seals each digest again. Strict replay refuses each change.

| Item | Evidence |
| --- | --- |
| 28A09 | `store_value`, `store_deleted` |
| 28A10 | `frame_two_stores`, `frame_no_store`; `frame_escaped_*` |
| 28A11 | `MemoryTrace.frame`; `adjacent_*` |
| 28A12 | `choice_one`, `choice_split` |
| 28A13.1 | `MemoryEffect.run_load`, `run_store`, `run_reads`, `run_poison`, `run_denied`; `space_*`, `certified*` |
| 28A14.1 | `MemoryEffect.run_frame`, `MemoryProgram.covered`, `sequential_refuses`; `effect_*`, `choice_undef_flag`, `choice_undef_phi`; `Kernel.test_a_changed_effect_is_refused`, `Forged` |
| 28A15.4, 28A15.5 | `store_deleted`; `new_load`, `new_store_same`, `new_alignment` |
| 28A16 | `only_memory*`, `nothing`; `Reader.test_an_empty_contract_is_rejected` |

These subcases need an operation of a later package. The field `owner` in
[coverage.json](../phase26/coverage.json) registers each one, and they stay in the denominator:

| Owner | Subcases |
| --- | --- |
| 28B | 28A13.2, .4, .6, .9; 28A14.2, .4, .6, .9; 28A15.2 |
| 28C | 28A13.3, .5, .7; 28A14.3, .5, .7: closed in [stores.md](stores.md). 28A15.1, 28A15.3: closed in [resize.md](resize.md) |
| 28D | 28A13.8, .10; 28A14.8, .10: closed in [bulk.md](bulk.md) and [composition.md](composition.md) |

The pairs `forward*`, `load_twice*`, `dead_store*`, `branch*` and `loop*` already run here. They show that the theorem of this stage covers
forwarding, load removal, dead stores, branches and loops with plain accesses. The owner closes the subcase with its own evidence.

The drafts of the later stages have this evidence. P is proved, R is refuted, G is no verdict, T is a theorem.

| Subcase | Evidence | State of the draft |
| --- | --- | --- |
| 28A13 extending load | `MemoryEffect.expand_runs` T, `fuse_*` of `load_cases.py` P | closed |
| 28A13 indexed load, vector load | `IndexedLoad.expand_runs`, `MemoryEffect.vector_load_runs` T, `index_*`, `vector_*` of `form_cases.py` P and R | closed |
| 28A13 truncating and indexed store | `truncate_runs`, `indexed_runs` T, `narrow_*`, `index_*` of `store_cases.py` P and R | closed |
| 28A13 vector store | `MemoryEffect.vector_store_runs`, `storeLanes_get`, `storeLanes_other` T, `vector_store_cases.py` P and R | closed |
| 28A13 bulk operations | `move_runs`, `CopyTest.program_runs`, `fill_runs` T, `bulk_cases.py` P and R | closed |
| 28A14 conditional access | `branch`, `branch_used` P, `branch_speculated`, `branch_deleted` R | closed |
| 28A14 repeated access in a loop | `loop` P, `loop_value` R, `loop_*` of `composition_cases.py` P and R | closed |
| 28A14 extending load | `extending_*`, `any_extending_*` of `load_cases.py` P and R, `zero_extension` in `test_loads.Forged`, `test_the_register_width_is_not_the_size` | closed |
| 28A14 indexed load, vector load | `index_unused`, `vector_unused` P, `index_new`, `vector_new_range_short`, `vector_unused_new` R, `vector_new_range` must not be refuted, `vector_gap_*` G of `form_cases.py`, `test_a_changed_form_is_rejected`, `test_a_smaller_effect_is_rejected` | closed |
| 28A14 truncating and indexed store | `narrow_deleted`, `narrow_new`, `index_dead_deleted`, `index_new` of `store_cases.py` R | closed |
| 28A14 vector store | `new_store`, `new_range` R, `gap_*` G of `vector_store_cases.py`, `test_a_smaller_effect_is_rejected` | closed |
| 28A14 bulk operations | `copy_deleted`, `nothing_read`, `nothing_one` R, `unknown_*` G of `bulk_cases.py` | closed |
| 28A15 with truncating and indexed stores | `narrow_*`, `index_*` of `store_cases.py` | closed |
| 28A15 with indexed and vector loads and over edges | `index_chain`, `vector_twice`, `vector_after_store`, `flow_*` of `form_cases.py` | closed |
| 28A15 with the memory optimizations of C | `forward*`, `dead_*`, `merge_*` of `resize_cases.py` | closed |
| 28A15 with bulk operations | `copy_loaded`, `copy_frame`, `fill_loaded`, `copy_itself` of `bulk_cases.py`, `copy_then_*`, `fill_then_*` of `composition_cases.py` | closed |

```sh
lake build
python3 tests/test_memory.py
python3 tests/test_memory_contract.py
```
