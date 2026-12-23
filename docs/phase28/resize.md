# Vector stores, forwarding, dead stores and accesses with other sizes

This document gives the rules for memory optimizations in the theorem about a whole
function (Phase 2.8, C3), and the meaning of a vector store (the open part of C1).
[stores.md](stores.md) defines stores and alias facts. [summary.md](summary.md) defines
the summary of a region. The claim is about one execution context, with the assumption
`interference: no-other-agent` ([memory.md](memory.md)).

The tests are [test_vector_stores.py](../../tests/test_vector_stores.py),
[test_resize.py](../../tests/test_resize.py) and
[RegionResize.lean](../../tests/RegionResize.lean).

## Vector stores

`integration/region_load.py` writes a `G_STORE` of `<N x iW>` as a store of 0 to the
complete range, and then one store for each lane. `VectorLoad.store_runs` in
[MemoryLanes.lean](../../GMIR/MemoryLanes.lean) proves what this list does:

- It is undefined exactly if the complete range has a wrong alignment, goes around the
  end of the address space, or has a byte without the permission to write. The first
  store is there for this. The conditions of the lanes alone are weaker.
- The lanes then write each byte of the range (`MemoryState.storeLanes`). No byte keeps
  the 0. Lane 0 is at the lowest address, and no byte is between two lanes.
- A poison lane makes only its own bytes poison. No other byte changes.

A test compares the instructions of the importer with the list in the theorem. The lanes
are elements of one LLVM vector. They are not EXEC lanes and not waves.

No verdict, with a named reason: elements that are not whole bytes, vectors of pointers,
a memory type with another shape than the value (`(store (s64))` for `<2 x i32>`), an
alignment that is not a power of two, more than 1024 bits, more than one memory operand,
volatile, atomic, and each attribute without a model.

Limit of poison: no rule uses that an operation always gives poison. So a store with a
poison lane that gets a value on the new side has no verdict (`poison_filled`).

## The rules

The old side runs an access first. The new side must then find a permission and the
bytes in what the old side did.

| Rule | Instructions | What it shows |
| --- | --- | --- |
| `oldLoad`, `newLoad`, `oldStore`, `newStore` | One access of one side | Equal width: forwarding, a load that repeats, a dead store |
| `narrow` | One new load | It reads fewer bytes than an old load at the same address |
| `weave` | A list of new accesses and operations | Accesses with other sizes: parts of a stored value, joined and divided accesses |
| `split` | None | A range that is different becomes its bytes, so that a store that covers only a part of it, and also bytes outside it, can remove that part |

`weave` and `split` are in [MemoryResize.lean](../../GMIR/MemoryResize.lean). For
`weave`, the kernel computes the source of each bit of a new value
([MemoryWeave.lean](../../GMIR/MemoryWeave.lean)): a constant, or one bit of a register of
the old side. A value from memory has the bits of the stored registers
([MemoryOrigin.lean](../../GMIR/MemoryOrigin.lean)). A new value and an old value with the
same bits are related if the new one is not poison more often.

A new access in `weave` needs three things:

1. **Permission.** Each byte is a byte of an old access that ran on this path. An old load
   gives no permission for a store. So a new access never fills a gap between two old
   accesses, and it never reads after their end.
2. **Alignment.** It follows from the alignment of an old access with the same root.
3. **An end in the address space.** The two bytes of two old accesses can be the last byte
   and the first byte of the space. The joined access is then undefined. The evidence is
   one old access that contains the range, or an aligned block that contains it.

A joined access with only the weaker alignment of its parts has no verdict
(`merge_weak`). This is no refutation: an LLVM object does not go around the end of the
address space. For the same reason, the trusted text of a refutation
(`render_refutation`) refuses an entry state in which one store has a permission for its
first and for its last byte.

The search is not trusted. `region_weave_search.py` proposes the steps, and Lean computes
each fact again. Each test of `Kernel` in `test_resize.py` makes one rule of the search
wrong, and Lean rejects the proposals.

## Limits

- One `weave` step has at most 40 new instructions and goes at most 8 definitions back.
- A new store of a value with two poison sources in place of two stores has no verdict
  (`merge_values`): one poison half would make the other half poison. This rewrite is
  wrong if a half is poison, and the entry registers have no poison in a refutation.
- A load of one part before a wide load that was poison has no verdict (`part_load`).
- Two aligned accesses that exclude each other make an execution undefined
  (`part_aligned`). No rule uses this.

## Ledger

P is proved, R is refuted, G is no verdict, T is a theorem or an example in
`RegionResize.lean`. The names are pairs of `vector_store_cases.py` (28C04, 28A14) and
`resize_cases.py`. The expected results were written before the first run. Two changed after
it, both from P to G: `poison_filled` is a correct pair without a rule, and the first
expectation for `part_load` was wrong.

| Item | Evidence |
| --- | --- |
| 28C04 | `VectorLoad.store_runs`, `storeLanes_get`, `storeLanes_other` T. `round_low`, `round_high`, `round_vector`, `merged`, `split`, `poison_other`, `align_weaker`, `dead`, `local`, `frame`, `path` P. `round_high_wrong`, `round_deleted`, `swapped`, `merged_swapped`, `split_missing`, `neighbour`, `poison_made`, `poison_whole`, `align_stronger`, `dead_part`, `path_always` R. `poison_filled` G. |
| 28C10 | `forward`, `forward_back`, `forward_frame`, `forward_local`, `forward_path` P, `forward_deleted`, `forward_wrong` R |
| 28C11 | The bits of the part T. `part_word`, `part_any`, `part_two`, `part_over`, `part_load_join`, `part_load_split` P, `part_word_swapped`, `part_word_deleted`, `part_any_high`, `part_two_swapped`, `part_over_stale`, `part_over_place`, `part_load_offset`, `part_load_join_swapped`, `part_load_join_stale`, `part_load_split_wrong` R |
| 28C12 | `split` T. `dead_full`, `dead_wide`, `dead_two*`, `dead_read_forward`, `dead_read_apart`, `dead_paths`, `dead_loop`, `dead_over` P, `dead_part`, `dead_over_part`, `dead_first_kept`, `dead_read`, `dead_read_any`, `dead_paths_skipped`, `dead_paths_part`, `dead_loop_part` R |
| 28C13 | Alignment, permission and end of the range T. `merge_halves`, `merge_halves_order`, `merge_halves_back`, `merge_bytes*`, `merge_constants`, `merge_local`, `merge_between_apart`, `merge_paths` P, `merge_hole`, `merge_two_objects`, `merge_load_beyond`, `merge_load_hole`, `merge_weak_aligned`, `merge_halves_swapped`, `merge_constants_order`, `merge_between`, `merge_paths_skipped` R, `merge_weak`, `merge_weak_local`, `merge_values` G |
| 28A13 vector store | `VectorLoad.store_runs` T, the pairs of 28C04 |
| 28A14 vector store | `new_store`, `new_range` R by the new bytes, `align_stronger` R by the complete range, `gap_*` G, `test_a_smaller_effect_is_rejected` |
| 28A15 with C | `forward*`, `dead_*`, `merge_*`: the two sides have different numbers of accesses |
| Only the memory is different | `forward_deleted`, `dead_first_kept`, `split_missing` R |

An interpreter of the MIR text ([byte_model.py](../../tests/byte_model.py)) that shares no
code with the pipeline checks each P and R. It reads a vector access as one access.

## Commands

```sh
lake build
lake env lean tests/RegionResize.lean
python3 tests/test_vector_stores.py
python3 tests/test_resize.py
```
