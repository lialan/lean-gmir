# Loads: memory operands, extensions and known bits

This document gives the meaning of scalar loads in the theorem about a whole function
(Phase 2.8, B1 and B2). [memory.md](memory.md) defines the effect, the state and the
claim. A load has no second semantics here. The tests are
[test_loads.py](../../tests/test_loads.py), [load_cases.py](../../tests/load_cases.py)
and [RegionLoads.lean](../../tests/RegionLoads.lean).

## What a load reads

The memory operand gives the number of bytes. The width of the register does not.

| Instruction | Bytes | High bits of the register |
| --- | --- | --- |
| `G_LOAD`, equal widths | The memory type | None |
| `G_LOAD`, wider register | The memory type | No rule: one arbitrary value for each execution |
| `G_ZEXTLOAD` | The memory type | Zero |
| `G_SEXTLOAD` | The memory type | The sign bit of the memory value |

The importer makes two instructions from an extending load: a `MemoryEffect` that
reads the memory type into a register of its own, and an extension of that register.
`MemoryEffect.expand` in [MemoryLoad.lean](../../GMIR/MemoryLoad.lean) is this pair.
`MemoryEffect.expand_runs` proves the complete meaning: the undefined cases are those
of the narrow load, and each value of the high bits is a result. `MemoryEffect.run` is
the only definition that reads memory.

A poison byte makes the complete result poison, the high bits included.

## Memory operands

The importer uses the text of the operand only for these fields: kind, size, alignment,
address space and stack object. An alignment is a requirement of the access. It is no
fact about the address, so a stronger alignment on the new side is a refutation.

| Operand | Answer |
| --- | --- |
| None | `missing-memory-operand` |
| More than one, also if they are equal | `multiple-memory-operands`. No order is used. |
| Another address space than the pointer | `contradictory-memory-operand` |
| `store` on a load, an equal size on an extending load, a size above the register | `contradictory-memory-operand` |
| `unknown-size` | `unmodeled-memory-operand` |
| A size that is not a number of bytes | `unmodeled-memory-width` |
| `dereferenceable`, `invariant`, `non-temporal`, a target flag, metadata such as `!range` | `unmodeled-memory-attribute` |
| Volatile, atomic | `volatile-effect`, `atomic-effect` |

Each answer in the table is a gap with no verdict. The attributes are promises of the
compiler. No rule uses one as a fact.

## Facts about loaded values

`Fact` in [LoadFacts.lean](../../GMIR/LoadFacts.lean) says for each bit of a register
where it comes from: 0, 1, a bit of a root register, or unknown. The root is normally
the register that a load wrote. Thus a fact is about the value of that execution of the
load. It holds until an instruction writes the root or the register. A store to the
address does not change it, and it says nothing about a later load.

- Known bits come from extensions, masks, shifts by a constant and constants.
- A range comes from the known bits: the smallest and the largest possible number. It
  decides a comparison or a minimum with a constant.
- Repeated sign bits are the same root bit in several places.
- The high bits of an extension without a rule are unknown. They are never 0.

The search proposes facts and is not trusted. The kernel computes each one again.

| Rule | Use |
| --- | --- |
| `known` | Operations of the new side have the known bits of an old register |
| `narrow` | The new side reads fewer bytes than an earlier load of the old side at this address. The bytes did not change. |
| `choose` | The old side extends without a rule. It takes the high bits of the new value. |
| `forgetSite` | The old side extends without a rule, and no related register needs the result |

`choose` has no counterpart for the new side.

## Repeated loads

The proof needs that the memory still has the value of the first load. A store that can
have the same address stops it. A byte that is not initialized has no verdict
(`uninitialized-memory`), and a volatile load has none. Two loads without a rule for the
high bits have two independent values. The claim needs that no other agent changes the
memory (`interference: no-other-agent`).

## Two names of one register

A real AMDGPU test often reads its pointer from `$vgpr0_vgpr1` and returns `$vgpr0`.
`Builder.separate` in `region_graph.py` accepts such a function if the order makes the
overlap harmless:

- Each read of a shared name is in the entry block before the first write, and the entry
  block does not repeat.
- The written names do not overlap.
- The block of each exit writes each written name that the exit observes, and the exit
  observes no other name of the same storage.

Each other function keeps the gap `register-alias`. A refutation still rejects two
inputs that share storage.

## Ledger of 28B01 to 28B08

P is proved, R is refuted, G is no verdict, T is a theorem in `RegionLoads.lean`. The
names are pairs of `load_cases.py`.

| Item | Evidence |
| --- | --- |
| 28B01 | Both byte orders T. `endian_big` R, `endian_low_byte` P, `endian_high_byte` R. `endian_little` G: a load of several stores has no rule yet (C). AMDGPU is little-endian, so no big-endian function gets a verdict. |
| 28B02 | `wide_read`, `wide_read_aligned` R because of the access, `narrow_read*` P, `narrow_read_mask`, `narrow_read_store` R |
| 28B03 | `align_raised`, `align_raised_word`, `align_narrow_raised` R, `align_lowered`, `align_unaligned`, `align_byte` P |
| 28B04 | `operand_*` G with the reasons above, `operand_offset` P, `space_*` P and `space_*_wrong` R |
| 28B05 | The four bytes T. `fuse_*` P in both directions, `fuse_sign_then_zero`, `swap_*` R, `shared_*` |
| 28B06 | `mask_zero` P, `mask_zero_small` R, `inreg_*`, `range_*` |
| 28B07 | `any_low_*` P in both directions, `any_to_zero`, `any_to_sign` P, `zero_to_any`, `sign_to_any` R, `any_low_more` R |
| 28B08 | `repeat_zero`, `repeat_mixed`, `repeat_any`, `repeat_store_local`, `repeat_stored` P, `repeat_any_split`, `repeat_store_other` R, `repeat_volatile`, `repeat_uninitialized`, `repeat_any_split_wide` G |

`repeat_any_split_wide` is not correct, but a refutation runs the old side with each of
its 2^24 choices. The same pair with 8 choice bits is `repeat_any_split`.

An interpreter of the MIR text that shares no code with the pipeline checks each P and R.

## From the memory operand to the theorem

The pair `zext_inreg_8_zextload_s8` of the LLVM test
`postlegalizer-combiner-zextload-from-and.mir` replaces `G_LOAD (s8)` and `G_AND 255`
with `G_ZEXTLOAD (s8)`. The pair `shared_zero` has the same form.

1. `(load (s8), addrspace 1)` gives an effect of one byte on each side.
2. The rule `load` relates the two loaded bytes, because the addresses are equal.
3. The old side extends without a rule: 24 bits are unknown. The mask makes them 0.
4. The zero extension of the new side has the same 32 known bits.
5. `MemoryProgram.refines_of_blocks` gives the theorem about the function.

## Owners of open items

| Item | Owner |
| --- | --- |
| Indexed loads, facts on several paths, a comparison or a minimum of two loads (28B09 to 28B12) | Batch B |
| Vector loads | Batch B, after Phase 2.7 C |
| A load of several stores, truncating stores | C |
| Metadata and flags as facts | Batch B |

## Commands

```sh
lake build
lake env lean tests/RegionLoads.lean
python3 tests/test_loads.py
```
