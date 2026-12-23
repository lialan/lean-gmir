# Indexed loads, vector loads, joins and control flow

This document completes the package B of Phase 2.8 (B3). [loads.md](loads.md) gives the
meaning of a scalar load and of its known bits. [memory.md](memory.md) gives the effect,
the state and the claim, with its assumption `interference: no-other-agent`. The tests are
[test_memory_forms.py](../../tests/test_memory_forms.py),
[test_historical_loads.py](../../tests/test_historical_loads.py) and
[RegionForms.lean](../../tests/RegionForms.lean).

## Indexed and vector loads

There is no second semantics of memory. The importer writes each form as instructions
that already have a meaning (`integration/region_load.py`), before the search, the proof,
the refutation and strict replay see the function.

| Form | Instructions |
| --- | --- |
| `G_INDEXED_LOAD`, `G_INDEXED_ZEXTLOAD`, `G_INDEXED_SEXTLOAD` | `G_PTR_ADD` of base and offset, then the load. The address is the new one if the last operand is 1 (pre-indexed), and the base if it is 0 (post-indexed). |
| `G_LOAD` of `<N x iW>` | One load of the complete range, then one load for each lane |

[MemoryForms.lean](../../GMIR/MemoryForms.lean) states what each form means and proves
that the instructions compute it: `IndexedLoad.expand_runs` and `VectorLoad.expand_runs`.
A test compares the instructions of the importer with `expand` in these theorems.

- An indexed load has two results of one execution: the value and the new address. If the
  access is undefined, the complete instruction is undefined.
- A vector load is one access. The alignment and the permission are those of the complete
  range, also if nothing reads some lane. The first load decides this, and nothing reads
  its value.
- Lane 0 is at the lowest address. A poison byte makes only its own lane poison.
- The lanes are elements of one LLVM vector. They are not EXEC lanes and not waves.

These forms have no model and get no verdict: elements that are not whole bytes, vectors
of pointers, an extending vector load, a register with more elements than the memory
type, a memory type with another shape, an alignment that is not a power of two, more
than 1024 bits, and each gap of the scalar load. [resize.md](resize.md) has vector stores.

## A value from two loads

A `Fact` has one root. The minimum of two loads and a select of two loads have two
sources, and they can be poison although one source is not. So such a value is its own
root: the fact gives the constant bits, and the bits that repeat another bit of the same
value.

The rule `merge` ([MemoryMerge.lean](../../GMIR/MemoryMerge.lean)) adds the fact to the
relation. The kernel derives it from each source.

| Operation | What must have the fact |
| --- | --- |
| `G_SMIN`, `G_SMAX`, `G_UMIN`, `G_UMAX`, `G_SELECT` | Both values |
| `G_AND`, `G_OR`, `G_XOR` | The result of the operation on the known bits |
| `G_PHI` | The value of each edge |

`G_UMIN` with one byte operand is a byte. No rule here uses this (`two_umin_one`), and
the answer is no verdict.

## Control flow

Each block has a complete relation of the memories at its entry
([MemoryFlow.lean](../../GMIR/MemoryFlow.lean)). It holds known bits, the bytes that the
old memory has, and the accesses that ran. `MemRel.crosses` is the check for one edge with
its PHIs, and `MemRel.taken` adds the value of the branch condition before it.
`MemoryProgram.refines_of_blocks` needs it for each edge of both functions, so
it covers each path and each execution of a loop. At the entry of the function nothing is
known.

An access runs only if its block runs. A new access needs an old access that ran before
on the same path. So a load that moves above the branch that protects it has no proof,
and the refutation gives an entry state in which the address is not valid. The model does
not use a branch condition as evidence that an address is valid (`guard_hoisted_known`).

## The nine historical cases

An earlier tool compared only the changed operation. It gave the operand `0xffffffff` to
`G_AND x, 255` and reported the rewrite as wrong. The operand comes from a load of one byte
with zero extension. No byte gives this value
(`test_the_operand_of_the_old_counterexample_is_impossible`), and the function theorem
does not assume a value: it derives the bits from the load.

| Case | Rewrite | Fact used at |
| --- | --- | --- |
| `remove_and_255_zextload` | No AND 255 | The load |
| `remove_and_255_smin_zextload`, `_smax_`, `_umin_`, `_umax_` | No AND 255 | The minimum or maximum, from both loads |
| `sext_inreg_s32_8_sextload_from_1` | No SEXT_INREG 8 | The load: 25 equal sign bits |
| `sext_inreg_s32_9_sextload_from_1` | No SEXT_INREG 9 | The load |
| `sext_inreg_s32_9_zextload_from_1` | No SEXT_INREG 9 | The load: 24 zero bits |
| `sext_inreg_s32_select_sextload_from_1` | No SEXT_INREG 8 | The select, from both loads |

Each case has a proof. Each has a mutant with the constant 127 or the width 7, and the
same rewrite is refuted for it.

## Demonstration: a real ZEXTLOAD

`tests/gmir/fixtures/zextload-from-and` is one run of the pass
`amdgpu-postlegalizer-combiner` for the LLVM test
`postlegalizer-combiner-zextload-from-and.mir`. `provenance.json` gives the test, its
commit, the command, the compiler with its source commit and digest, and the digest of each
file. The compiler is older than the model pin. A test compares its output with the CHECK
lines of the LLVM test at the model pin.

| Input | Answer |
| --- | --- |
| The five changed functions without `volatile` | PROVED, strict replay accepts |
| The two functions with a volatile load | No verdict: `volatile-effect` |
| Mutant: `G_SEXTLOAD` for `G_ZEXTLOAD` | REFUTED |
| Mutant: one byte for two bytes | REFUTED |
| Mutant: alignment 16 for alignment 8 | REFUTED, the new load is undefined |
| Without the memory operand | No verdict: `missing-memory-operand` |

A refutation runs the old function with each choice of the high bits without a rule. So a
mutant of a function with a `G_LOAD` of one byte into 32 bits (2^24 choices) has no verdict.

The chain for `zext_inreg_8_zextload_s32`, which replaces a load of four bytes and
`G_AND 255` with a load of one byte:

1. The operands `(load (s32))` and `(load (s8), align 4)` give effects of four bytes and
   of one byte, both with the alignment 4.
2. The old load has the permission for its four bytes, and the byte of the new load is one
   of them.
3. The rule `narrow` relates the new byte to the low bits of the old value.
4. The mask on the old side and the zero extension on the new side have the same known bits.
5. `MemoryProgram.refines_of_blocks` gives the theorem about the function.

## Ledger

P is proved, R is refuted, G is no verdict, T is a theorem or an example in
`RegionForms.lean`. The names are pairs of `form_cases.py`.

| Item | Evidence |
| --- | --- |
| 28B09 | Both forms T. `index_pre`, `index_post` P in both directions, `index_pre_post`, `index_post_pre`, `index_value_only` R, `index_address`, `index_address_old` R with equal data |
| 28B10 | `guard_mask` P, `guard_hoisted`, `guard_other_path` R, `flow_*`, `loop_*` P and R |
| 28B11 | Five historical cases P and their mutants R, `two_smin`, `two_smax`, `two_umin`, `two_umax` P, `_small`, `_one` R |
| 28B12 | Four historical cases P and their mutants R, `two_select` P, `two_select_small`, `two_select_mixed` R |
| 28A13 indexed load | `IndexedLoad.expand_runs` T, `index_*` P and R |
| 28A13 vector load | `VectorLoad.expand_runs` T, `vector_lane*`, `vector_after_store*`, `vector_local` P and R |
| 28A14 indexed load | `index_unused` P, `index_new`, `index_alignment` R, `index_volatile` G, `test_a_changed_form_is_rejected` |
| 28A14 vector load | `vector_new_range`, `vector_unused_new`, `vector_lane_alignment` R, `vector_gap_*` G, `test_a_smaller_effect_is_rejected` |
| 28A14 conditional and repeated access | `guard_*`, `loop_*` |
| 28A15 with B | `index_chain`, `vector_twice`, `vector_after_store`, `flow_forward`, `flow_repeat` P, `flow_forward_store` R |

An interpreter of the MIR text that shares no code with the pipeline checks each P and R.

## Owners of open items

| Item | Owner |
| --- | --- |
| Bulk operations, more loop forms | D |
| A branch condition as evidence that an address is valid, `!range`, `dereferenceable`, `invariant` | No owner yet. No pair of the corpus needs one. |

## Commands

```sh
lake build
lake env lean tests/RegionForms.lean
python3 tests/test_memory_forms.py
python3 tests/test_historical_loads.py
```
