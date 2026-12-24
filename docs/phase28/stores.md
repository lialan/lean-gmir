# Stores: ranges, alias answers and facts of several blocks

This document gives the meaning of stores and of alias facts in the theorem about a
whole function (Phase 2.8, C1 and C2). [memory.md](memory.md) defines the effect, the
state and the claim, and [loads.md](loads.md) the loads. The tests are
[test_stores.py](../../tests/test_stores.py), [store_cases.py](../../tests/store_cases.py)
and [RegionStores.lean](../../tests/RegionStores.lean).

## What a store writes

`MemoryEffect.run` is the only definition that writes memory. The importer makes a list
of instructions with one plain `MemoryEffect` from each store. A theorem in
[MemoryStore.lean](../../GMIR/MemoryStore.lean) gives the meaning of the complete list.

| Instruction | List | Theorem |
| --- | --- | --- |
| `G_STORE`, equal widths | The store | `MemoryEffect.run_store` |
| `G_STORE`, wider register | The low bits into a new register, then the store of this register | `MemoryEffect.truncate_runs` |
| `G_INDEXED_STORE` | The new address, then the store at the base (mode 0) or at the new address (mode 1) | `MemoryEffect.indexed_runs` |
| `G_STORE`, `G_LOAD` of a vector | For each lane its address and one access, then one load of the complete range | `MemoryEffect.vector_store_runs`, `vector_load_runs` |

The memory operand gives the number of bytes. Each other byte stays
(`MemoryState.store_other`). A stored poison value makes the bytes poison, and it is
not undefined behavior.

An indexed store has two results: the new address and the bytes. If nothing uses the
new address, the store is still there. The AMDGPU legalizer refuses `G_INDEXED_STORE`, and
no AMDGPU combine makes one. So the pairs `index_*` are an abstract model: they have the
generic meaning of the opcode in a module for AMDGPU before the legalizer, and they are no
result about code that LLVM makes for AMDGPU.

No verdict:

| Form | Answer |
| --- | --- |
| A vector of pointers, a memory type with another shape than the register | `unmodeled-memory-operand` |
| A memory type with a part of a byte, or wider than the register. A value or a lane whose size is not a power of two | `unmodeled-memory-width` |
| An indexed store whose address is a frame object | `escaped-object` |
| A store of a value that has more than one possible value | `ambiguous-undefined-value` |
| Volatile, atomic | `volatile-effect`, `atomic-effect` |

## Vectors

A vector access is one access to its complete range
([MemoryVector.lean](../../GMIR/MemoryVector.lean)). Each lane has a register of its own
([vectors.md](../phase27/vectors.md)). `MemoryState.storeLanes` gives the layout: the lane
0 is at the lowest address, and no byte is between two lanes. `storeLanes_get` is the round
trip, and `storeLanes_other` is about the bytes outside.

The importer writes one access for each lane. The access has undefined behavior exactly if
the complete range has: a wrong alignment, an address range that goes around the end of the
address space, or a byte without permission. The lanes alone do not see the second
condition. So a load of the complete range follows them, into a register that nothing uses.
The old function always has it. The new function has it if the alignment is less than the
size of the vector. With a larger alignment, an aligned address is never near the end. The
theorems cover both lists.

An address in a frame object counts from the start of the object, and the alignment says
nothing about this distance. So a vector access to a frame object always has the load. The
theorems need that no object is larger than the address space (`MemoryContract.Entry.room`).

A vector can have three lanes, for example 12 bytes in `<3 x i32>`. A load of 12 bytes has no
verdict, because the legalizer can make it wider. No pass makes a store wider.

**Poison.** A poison lane makes only its own bytes poison, and a poison byte makes only its
own lane poison. The step `poison` relates a poison register of the old function to each
value of the new function. The step `fade` is for the bytes: where the old function has
stored a poison register, the new function can have any bytes, for example those from before
the store (`vector_poison_deleted`). These cases have no verdict:

- A lane without a value (`G_IMPLICIT_DEF` before a freeze): `ambiguous-undefined-value`. The
  model of memory has poison and no `undef`.
- A part of the bits of a lane is poison. A register is poison as a whole.
- The poison comes from another instruction than a left shift by a constant that is at least
  the width. The importer writes a poison lane as this shift, and `Inst.poisons` knows only
  this form.

LangRef gives a vector with byte-sized elements the layout of an array. It has no sentence
about the bytes of the other elements if one element is poison. The model treats each
element as its own value, as in an array.

## Alias answers

A range (`Span`) has a store, a root register, an offset and a size. `Span.alias` in
[MemoryAlias.lean](../../GMIR/MemoryAlias.lean) compares two ranges, and
`Span.alias_sound` says what each answer means.

| Answer | Meaning | Use |
| --- | --- | --- |
| `same` | Equal start and equal size | A stored value goes to a load |
| `start` | Equal start, different size | No value goes from one access to the other as it is |
| `overlap` | Different starts and a common byte | The bytes that stay are known one by one |
| `apart` | No common byte | A rule can ignore the store |
| `unknown` | No information | The facts about the range are lost |

`unknown` is no proof of an overlap and no refutation. A refutation needs an entry state
that the kernel runs. The offsets go around the address space. Two frame objects, or two
address spaces that cannot name the same bytes, have different stores and are `apart`.

## Evidence for ranges with different roots

The kernel computes `MemRel.evidence` from facts that hold at this point of the path. The
rule `learn` adds the result to the relation. The search proposes and is not trusted.

- **Bounds.** The address is a base plus a register. Known bits or a comparison on the
  path bound the register. The access is then inside a larger range with a constant
  offset from the base. An operation that can wrap gives no bound.
- **Different pointers.** The path has compared two addresses, and they are different.
  This does not separate two accesses: with `q = p + 1` they have common bytes. The
  evidence also needs that both addresses are multiples of the size. An alignment comes
  only from an access that ran on this path.

No rule uses `noalias`, the name of an IR value or an address space as evidence that
memory is private.

## Bytes of several stores

`MemRel.parts` says which bytes of memory are still bytes of a stored register. A later
store removes the bytes that it can write. A load whose bytes come from several stores
gets its known bits from them.

## Facts of another block

`MemRel.crosses` in [MemoryFlow.lean](../../GMIR/MemoryFlow.lean) checks each edge. The
facts at the entry of a block must follow from the facts at the end of each block before
it, the back edge of a loop too. A branch adds the value of its condition. A PHI removes
each fact that names the register that it writes, and gets the known bits, the address and
the held value of its incoming value ([forms.md](forms.md)). Bytes of several stores and
ranges without a common byte do not go through a PHI. Nothing is known at the entry of the
function.

A store removes facts about memory. It does not change a register that an earlier load
wrote.

The search first tries each block without facts from other blocks, and after that with
them. A third search follows if a later instruction can write the root of a range with
different bytes. It uses the complete store in place of this range. The document
`memory.json` has the relation at the entry of each block (`entry`), and the obligations of
a loop point to it (`composition.entry`).

## Limits

- The search does not find a partner for an address that only the new function calculates
  before its first access (`vector_copy_early`, no verdict).
- Two scalar stores with a small alignment do not give a vector store
  (`vector_weak_back`, no verdict). They can go around the end of the address space. No
  object is there, so this is no refutation.
- The known bits of a load can name one register. A load with bytes of two different unknown
  registers, for example across two lanes, has no proof. The wrong value is still refuted.
- No rule moves a load of the new side before the first load of the old side
  (`loop_hoist_apart`, no verdict).
- A bound needs at most three steps back through the definitions.
- An alias fact needs a comparison with `ne` or `eq`, or a bound from a constant.
- The claim needs that no other agent changes the memory
  (`interference: no-other-agent`).

## Ledger of 28C01 to 28C09

P is proved, R is refuted, G is no verdict, T is a theorem in `RegionStores.lean`. The
names are pairs of `store_cases.py`. The expected results were written before the first run.
Two changed after it: `loop_hoist_apart` and `vector_copy_early` are correct pairs, and they
have no verdict.

| Item | Evidence |
| --- | --- |
| 28C01 | Both values T. `overlay` P, `overlay_moved` R by the register, `overlay_moved_memory` R by memory only, `overlay_any` P for each stored word, `overlay_stale`, `overlay_order`, `overlay_any_wrong` R |
| 28C02 | The bytes T. `narrow`, `narrow_any*`, `narrow_half*`, `narrow_mask` P, `narrow_wide*`, `narrow_size`, `narrow_high_byte`, `narrow_mask_small`, `narrow_deleted`, `narrow_new`, `narrow_merge` R. Registers of 16 and 64 bits and local memory: `narrow_short`, `narrow_long`, `narrow_local` P, `narrow_*_wide` R |
| 28C03 | An abstract model, see above. Both modes T. `index_pre*`, `index_post*`, `index_dead`, `index_dead_pre`, `index_forward` P. `index_mode*`, `index_update_wrong`, `index_dead_deleted*`, `index_live_deleted`, `index_value`, `index_new` R |
| 28C04 | Both accesses and the layout T. `vector_scalars*`, `vector_round`, `vector_round_scalar`, `vector_round_byte`, `vector_copy`, `vector_beside`, `vector_half*`, `vector_three*`, `vector_weak`, `vector_aligned_back`, `vector_load_unused`, `vector_poison`, `vector_poison_lane`, `vector_choice_dead`, `vector_quad*`, `vector_long`, `vector_poison_deleted`, `vector_poison_deleted_read`, `vector_poison_deleted_again`, `vector_frame`, `vector_frame_dead`, `vector_frame_scalars`, `vector_frame_round` P. `vector_swapped*`, `vector_round_swapped`, `vector_wide`, `vector_inside`, `vector_deleted`, `vector_new`, `vector_aligned`, `vector_aligned_scalars`, `vector_load_new`, `vector_load_aligned`, `vector_poison_back`, `vector_choice_dead_swapped`, `vector_quad*_swapped`, `vector_long_swapped`, `vector_poison_deleted_live`, `vector_poison_deleted_all`, `vector_poison_deleted_none`, `vector_frame_swapped`, `vector_frame_first_swapped`, `vector_frame_round_swapped`, `vector_frame_outside` R. `vector_undefined`, `vector_pointers`, `vector_volatile` G |
| 28C05 | The answers T. `next_word`, `last_byte_below`, `last_byte_itself`, `start_wide` P, `last_byte`, `last_byte_old`, `start_narrow`, `start_dead` R |
| 28C06 | What `apart` permits T. `order_apart*`, `order_last` P, `order_free`, `order_moved` R |
| 28C07 | `distinct_aligned` P, `distinct_weak`, `distinct_half` R with addresses 1 to 3 bytes apart, `distinct_other_path`, `distinct_unknown` R. The false claim for `q = p + 1` T. |
| 28C08 | `range_bound*`, `range_mask` P, `range_none`, `range_large`, `range_mask_large`, `range_wrap`, `range_product` R |
| 28C09 | `path_store_apart`, `path_load`, `path_register`, `path_dead`, `register_kept`, `loop_apart`, `loop_last`, `loop_back_apart` P. `path_store`, `path_store_part`, `path_store_any`, `path_load_stale`, `path_dead_skipped`, `path_dead_read`, `register_stale`, `loop_store`, `loop_back`, `loop_hoist` R |

An interpreter of the MIR text that shares no code with the pipeline checks each P and R.
Each test of `Kernel` in `test_stores.py` replaces a rule of the search with a wrong one,
and Lean rejects the proposals.

## Real workloads

The two pairs are unchanged copies from the local corpus `corpus5`. The compiler of the corpus is another build than the
pin: it prints `s32` for `i32`, and its combiner drops the IR pointer of the memory operand, which the LLVM test at the pin
expects. No rule uses this pointer.

`combine-extract-vector-load` is a test of LLVM for the AMDGPU prelegalizer combiner. The
combiner loads one lane of `<4 x s32>` or `<2 x s32>` instead of the vector.
`test_stores.Real` runs its three functions with strict replay, and they are `PROVED`. At
the base of stage G they had no verdict.

Two of the functions load from the address 0. With the wrong lane, they have no verdict: the
model has no object at the address 0, so there is no counterexample. The same functions at
the address 4096 are `REFUTED` with the wrong lane, and `PROVED` with the correct lane.

`prelegalizer-combiner-shuffle` is another test of this combiner. In four functions the combiner removes a shuffle and its
undefined operand. They are `PROVED`. With a wrong lane they are `REFUTED`: no other instruction uses the undefined lanes, and
[MemoryUnread.lean](../../GMIR/MemoryUnread.lean) removes such a choice before the enumeration ([composition.md](composition.md)). The other two functions store an
undefined lane, which the model of memory does not have (`ambiguous-undefined-value`).

The eight vector functions of `prelegalizer-combiner-divrem` have a model now and no proof, as the six scalar functions: the
combiner changes two divisions to `G_SDIVREM` or `G_UDIVREM`, and no memory rule is missing ([acceptance.md](acceptance.md#open-limits)).

## Owners of open items

[resize.md](resize.md) has forwarding, dead stores and joined accesses (28C10 to 28C13), and [summary.md](summary.md) the
effect summary of a region (28C14, 28C15).

| Item | Owner |
| --- | --- |
| Bulk operations | None, see [bulk.md](bulk.md) |
| Bulk operations | Closed by stage D ([bulk.md](bulk.md)) |

## Commands

```sh
lake build
lake env lean tests/RegionStores.lean
python3 tests/test_stores.py
```
