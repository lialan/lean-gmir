# Loads: memory operands, extensions and known bits

This document gives the meaning of scalar loads in the theorem about a whole function
(Phase 2.8, B1 and B2). [memory.md](memory.md) defines the effect, the state and the
claim. [forms.md](forms.md) adds indexed loads, vector loads, values from two loads and
control flow (B3). A load has no second semantics here. The tests are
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

A poison byte makes the complete result poison, the high bits included. A load through a
poison address is undefined.

The rendered Lean file has a second list: each access as MIR states it, with the opcode's
extension and the width of the register. `MemoryProgram.states` compares this list with
the program. Each access of the program is a listed effect, or it is the load of `expand`
and the next instruction is its extension (`statesList_access`). Each listed effect is in the
program (`statesList_effect`). The checker compares the printed list with the graph. So a wrong
extension, a missing access or an additional access is refused by the kernel.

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
| A size that is not a number of bytes, or a load of a size that is no power of two | `unmodeled-memory-width` |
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

These facts are not the facts of [facts.md](../phase27/facts.md) and [joins.md](../phase27/joins.md). Those belong to the
theorem about a program without memory. In a program with memory, `MemRel.crosses` carries the facts of this document into
another block (`path-facts`), see [forms.md](forms.md#facts-across-blocks).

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

Each other function keeps the gap `register-alias`. Two entry registers that share storage
have the gap `register-overlap` (`contract.register_overlap`), for a proof and for a refutation.

The rule is about each function, with or without memory. The pairs `shared_*` have one block,
a branch, two exits and a loop. `shared_loop_late` reads the wide name again in the loop after
the write. As two independent registers its two sides are equal. In the machine they are not.

With the rules of this document alone, 76 functions of `corpus5` lose the gap `register-alias`, all with one block. 49 of them are
changed pairs. Before the rule none had a function verdict. Now 25 are `PROVED`, all with
strict replay, and none is `REFUTED`:

| Test | `PROVED` now |
| --- | --- |
| `combine-sext-inreg` | `sext_inreg_s32_7_sext_from_s8`, `sext_inreg_s32_8_sext_from_s8`, `sext_inreg_s32_8_sext_from_s9`, `sext_inreg_s32_8_sextload_from_1`, `sext_inreg_s32_9_sextload_from_1`, `sext_inreg_s32_9_zextload_from_1` |
| `combine-shl-from-extend-narrow.postlegal` | `narrow_shl_s64_by_2_from_anyext_s32`, `narrow_shl_s64_by_2_from_sext_s32`, `narrow_shl_s64_by_2_from_zext_s32`, `narrow_shl_s64_by_2_from_zext_s32_lookthrough_amount` |
| `combine-shl-from-extend-narrow.prelegal` | `narrow_shl_s64_by_2_from_zext_s16` |
| `combine-trunc-shift` | `trunc_s32_shl_s64_5` |
| `combine-zext-trunc` | `zext_trunc_s32_s16_s64`, `zext_trunc_s64_s16_s32` |
| `postlegalizer-combiner-sextload-from-sextinreg` | `sext_inreg_8_sextload_s8`, `sext_inreg_8_sextload_s32`, `sext_inreg_16_sextload_s16`, `sext_inreg_16_sextload_s32` |
| `postlegalizer-combiner-zextload-from-and` | `zext_inreg_8_zextload_s8`, `zext_inreg_8_zextload_s32`, `zext_inreg_16_zextload_s16`, `zext_inreg_16_zextload_s32` |
| `postlegalizercombiner-and` | `remove_and_255_zextload`, `remove_and_umin_lhs_only`, `remove_and_umin_rhs_only` |

The other 24 keep their status. Five are cases of 28B11 and 28B12 with two loads, which
[forms.md](forms.md#the-nine-historical-cases) closes. The others have
another gap, for example `volatile-effect` (5), `unmodeled-memory-operand` (4) or `register-view` (3).

## Ledger of 28B01 to 28B08

P is proved, R is refuted, G is no verdict, T is a theorem in `RegionLoads.lean`. The
names are pairs of `load_cases.py`.

| Item | Evidence |
| --- | --- |
| 28B01 | Both byte orders T. `endian_big` R, `endian_low_byte` P, `endian_high_byte` R. `endian_little` P: a load of several stores, see [stores.md](stores.md). These are the little-endian AMDGPU results. The four results reverse under an explicit big-endian test layout (see `test_endian.py`). |
| 28B02 | `wide_read` R because of the access, `wide_read_aligned` must not be refuted under the AMDGPU read extent, `narrow_read*` P, `narrow_read_mask`, `narrow_read_store` R |
| 28B03 | `align_raised`, `align_raised_word`, `align_narrow_raised` R, `align_lowered`, `align_unaligned`, `align_byte` P |
| 28B04 | `operand_*` G with the reasons above, `operand_offset` P, `space_*` P and `space_*_wrong` R |
| 28B05 | The four bytes T. `fuse_*` P in both directions, `fuse_sign_then_zero`, `swap_*` R. `shared_*` is the same with the registers of real tests: P, R, and G for the orders that have no model. |
| 28B06 | `mask_zero` P, `mask_zero_small` R, `inreg_*`, `range_*` |
| 28B07 | `any_low_*` P in both directions, `any_to_zero`, `any_to_sign` P, `zero_to_any`, `sign_to_any` R, `any_low_more`, `any_one_bit` R |
| 28B08 | `repeat_zero`, `repeat_mixed`, `repeat_any`, `repeat_store_local`, `repeat_stored` P, `repeat_any_split`, `repeat_store_other` R, `repeat_volatile`, `repeat_uninitialized`, `repeat_any_split_wide` G |

`repeat_any_split_wide` is not correct, but a refutation runs the old side with each of
its 2^24 choices. The same pair with 8 choice bits is `repeat_any_split`.

An interpreter of the MIR text that shares no code with the pipeline checks each P and R. It has one cell for each
32-bit register, so two names of one register share it.

The field `status` of [coverage.json](../phase26/coverage.json) is `PASS` for these 20 subcases. The evidence here also covers
28A13.2, 28A14.2 (extending load) and 28A15.2 (a redundant load). [forms.md](forms.md) has the ledger of the rest of 28B.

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
| A refutation without each choice of the old side (`choices-of-the-old-side`), for `repeat_any_split_wide` | D |
| Metadata and flags as facts | No mandatory row needs them. They stay a gap (28B04) and have no verdict. |
| A refutation without each choice of the old side (`choices-of-the-old-side`) | Closed by stage D ([composition.md](composition.md#choices-of-the-old-side)). `repeat_any_split_wide` itself still has no verdict |
| Metadata and flags as facts | No mandatory row needs them. They have no verdict. |

## Commands

```sh
lake build
lake env lean tests/RegionLoads.lean
python3 tests/test_loads.py
python3 tests/test_memory.py Real
python3 tests/test_memory_registry.py Historical
```
