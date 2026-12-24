# Indexed loads, vector loads, facts across blocks and the historical cases

This document completes the package B of Phase 2.8 (B3). [loads.md](loads.md) gives the meaning of a scalar load and of its
known bits. [memory.md](memory.md) gives the effect, the state and the claim, with its assumption
`interference: no-other-agent`. All results here are about one execution context with sequential memory.

## Indexed and vector loads

There is no second semantics of memory. The family `loads` writes an indexed load as instructions that already have a meaning
([region_load.py](../../integration/region_load.py)), before the search, the proof, the refutation and strict replay see the
function.

| Form | Instructions |
| --- | --- |
| `G_INDEXED_LOAD`, `G_INDEXED_ZEXTLOAD`, `G_INDEXED_SEXTLOAD` | `G_PTR_ADD` of base and offset, then the load. The address is the new one if the last operand is 1 (pre-indexed), and the base if it is 0 (post-indexed). |
| `G_LOAD` of `<N x iW>` | One load for each lane, and then one load of the complete range ([region_memory.py](../../integration/region_memory.py)) |

`IndexedLoad.expand_runs` in [MemoryForms.lean](../../GMIR/MemoryForms.lean) and `MemoryEffect.vector_load_runs` in
[MemoryVector.lean](../../GMIR/MemoryVector.lean) state what each form means and prove that the instructions compute it. A test
compares the instructions of the importer with the lists in these theorems. [stores.md](stores.md) says when the new function has
the load of the complete range.

- An indexed load has two results of one execution: the value and the new address. If the access is undefined, the complete
  instruction is undefined.
- A vector load is one access. The alignment and the permission are those of the complete range, also if nothing reads some
  lane. The load of the complete range decides this, and nothing reads its value.
- Lane 0 is at the lowest address. A poison byte makes only its own lane poison.
- The lanes are elements of one LLVM vector. They are not EXEC lanes and not waves.

The AMDGPU legalizer accepts no indexed load, and no AMDGPU pass makes one. The frozen inventory has this row as
`version-inapplicable`. So the pairs `index_*` are generic MIR from before the legalizer. MachineVerifier accepts them, and
their results say nothing about code that AMDGPU generates.

These forms have no model and get no verdict: elements that are not whole bytes, vectors of pointers, an extending vector load,
a register with more elements than the memory type, a memory type with another shape, an alignment that is not a power of two,
and each gap of the scalar load. The stores of these forms
belong to package C: [stores.md](stores.md) has indexed stores, and [resize.md](resize.md) has vector stores.

## Facts across blocks

Each block has a complete relation of the two memories at its entry ([MemoryFlow.lean](../../GMIR/MemoryFlow.lean)). It holds
known bits, the bytes that the old memory has, the accesses that ran, the equations of old instructions, and the conditions of
the branches. `MemRel.taken` adds the condition of the branch on each edge, and `MemRel.crosses` is the check for one edge with
its PHIs. `MemoryProgram.refines_of_blocks` needs it for each edge of both functions, so it covers each path and each execution
of a loop. At the entry of the function nothing is known.

An access runs only if its block runs. A new access needs an old access that ran before on the same path. So a load that moves
above the branch that protects it has no proof, and the refutation gives an entry state in which the address is not valid. The
model does not use a branch condition as evidence that an address is valid.

### A changed calculation that is right only in its place

[MemoryContext.lean](../../GMIR/MemoryContext.lean) imports the contextual statements of Phase 2.7 ([facts.md](../phase27/facts.md)).
`MemorySim.contextual` takes a local certificate whose premises are equations of the old side and conditions of the path. The
kernel needs each premise in the relation at this point. The local statement has no word about memory:

- An extending load is a load of the narrow bytes and an ordinary extension. The equation of the extension gives the range of the
  value. So `G_AND 511` after the sum of two bytes has a proof.
- A loaded value itself has no equation. In the certificate it is a free input.
- A condition of a branch is a premise only on its own edge.
- A store does not change an equation of registers, and no equation says that memory still has a value.

[region_memory_facts.py](../../integration/region_memory_facts.py) proposes the statements. It is not trusted. The first statements
are those of the changed regions. If a block still has no proof, each value that a store, a branch, a PHI or the end of this block
needs gives one more statement. So a store in a loop can use the range of a value from before the loop. Strict replay
checks each certificate again and applies the limits of a normal region to the statement.

### A value from two loads

A `Fact` has one root. The minimum of two loads and a select of two loads have two sources, and they can be poison although one
source is not. So such a value is its own root: the fact gives the constant bits, and the bits that repeat another bit of the
same value. The rule `merge` ([MemoryMerge.lean](../../GMIR/MemoryMerge.lean)) adds the fact to the relation, and the kernel
derives it from each source.

| Operation | What must have the fact |
| --- | --- |
| `G_SMIN`, `G_SMAX`, `G_UMIN`, `G_UMAX`, `G_SELECT` | Both values |
| `G_AND`, `G_OR`, `G_XOR` | The result of the operation on the known bits |
| `G_PHI` | The value of each edge |

## The nine historical cases

An earlier tool compared only the changed operation. It gave this operation a value that no load can produce, and it reported
the rewrite as wrong. The function theorem does not assume a value: it derives the bits from the load.

The input of each case is the capture in `tests/gmir/fixtures/historical-loads`. "Local" is the operand that refutes the local
statement. `test_the_operand_of_the_old_counterexample_is_impossible` runs each byte value for the cases with a mask.

| Case | Changed operation | Local | Values that the loads give | Fact used at | Function |
| --- | --- | --- | --- | --- | --- |
| `remove_and_255_zextload` | `G_AND 255` removed | `ffffffff` | 0 to 255 | The load | PROVED |
| `remove_and_255_smin_zextload` | `G_AND 255` removed | `ffffffff` | 0 to 255 | `G_SMIN`, from both loads | PROVED |
| `remove_and_255_smax_zextload` | `G_AND 255` removed | `ffffffff` | 0 to 255 | `G_SMAX`, from both loads | PROVED |
| `remove_and_255_umin_zextload` | `G_AND 255` removed | `ffffffff` | 0 to 255 | `G_UMIN`, from both loads | PROVED |
| `remove_and_255_umax_zextload` | `G_AND 255` removed | `ffffffff` | 0 to 255 | `G_UMAX`, from both loads | PROVED |
| `sext_inreg_s32_8_sextload_from_1` | `G_SEXT_INREG 8` removed | `80000000` | -128 to 127 | The load: 25 equal sign bits | PROVED |
| `sext_inreg_s32_9_sextload_from_1` | `G_SEXT_INREG 9` removed | `80000000` | -128 to 127 | The load | PROVED |
| `sext_inreg_s32_9_zextload_from_1` | `G_SEXT_INREG 9` removed | `80000000` | 0 to 255 | The load: 24 zero bits | PROVED |
| `sext_inreg_s32_select_sextload_from_1` | `G_SEXT_INREG 8` removed | `80000000` | -128 to 127 | `G_SELECT`, from both loads | PROVED |

Each case has a mutant with the constant 127, or with a smaller width, and the same new function. Each mutant is REFUTED.

## Demonstration: a real ZEXTLOAD

`tests/gmir/fixtures/zextload-from-and` is one run of the pass `amdgpu-postlegalizer-combiner` for the LLVM test
`postlegalizer-combiner-zextload-from-and.mir`. `provenance.json` gives the test, its commit, the command, the compiler with its
source revision and digest, and the digest of each file before and after the one edit (a path of the machine is removed). The
compiler is older than the model pin. A test compares its output with the CHECK lines of the LLVM test at the model pin.

| Input | Answer |
| --- | --- |
| The five changed functions without `volatile` | PROVED, and strict replay accepts |
| The two functions with a volatile load | No verdict: `volatile-effect` |
| Mutant: `G_SEXTLOAD` for `G_ZEXTLOAD` | REFUTED |
| Mutant: one byte for two bytes | REFUTED |
| Mutant: alignment 16 for alignment 8 | REFUTED, the new load is undefined |
| Without the memory operand | No verdict: `missing-memory-operand` |

A refutation runs the old function with each choice of the high bits without a rule. So a mutant of a function with a `G_LOAD`
of one byte into 32 bits (2^24 choices) has no verdict.

The chain for `zext_inreg_8_zextload_s32`, which replaces a load of four bytes and `G_AND 255` with a load of one byte:

1. The operands `(load (s32))` and `(load (s8), align 4)` give effects of four bytes and of one byte, both with the alignment 4.
2. The old load has the permission for its four bytes, and the byte of the new load is one of them.
3. The rule `narrow` relates the new byte to the low bits of the old value.
4. The mask on the old side and the zero extension on the new side have the same known bits.
5. `MemoryProgram.refines_of_blocks` gives the theorem about the function.

## Ledger

P is proved, R is refuted, G is no verdict, T is a theorem or an example in [RegionForms.lean](../../tests/RegionForms.lean). The
names are pairs of [form_cases.py](../../tests/form_cases.py) and
[memory_context_cases.py](../../tests/memory_context_cases.py). Each pair goes through `gmir diff` and strict replay. An
interpreter of the MIR text that shares no code with the pipeline checks each P and R. MachineVerifier accepts each side of each
pair, except the two sides with two memory operands (`vector_gap_two`), which test a refusal.

| Item | Evidence |
| --- | --- |
| 28B09 | Both forms T. `index_pre`, `index_post` P in both directions, `index_pre_post`, `index_post_pre`, `index_value_only` R, `index_address`, `index_address_old` R with equal data |
| 28B10 | `guard_mask`, `path_*` P, `guard_hoisted`, `guard_other_path` R, `flow_*`, `loop_*`, `keep_*` P and R |
| 28B11 | Five historical cases P and their mutants R. `two_smin`, `two_smax`, `two_umin`, `two_umax`, `value_*` P and R |
| 28B12 | Four historical cases P and their mutants R. `two_select` P, `two_select_small`, `two_select_mixed` R |
| 28A13.2, 28A14.2 (extending load) | `MemoryEffect.expand_runs` T, `test_loads.Extensions` P and R, the changed evidence of `test_loads.Forged` |
| 28A13.4, 28A14.4 (indexed load) | `IndexedLoad.expand_runs` T, `index_*` P and R; `index_new`, `index_alignment` R, `index_volatile` G, `test_a_changed_form_is_rejected` |
| 28A13.6, 28A14.6 (vector load) | `MemoryEffect.vector_load_runs` T, `vector_lane*`, `vector_16_*`, `vector_after_store*` P and R; `vector_new_range_short`, `vector_unused_new`, `vector_lane_alignment` R. The source alignment of `vector_new_range` covers both lanes, so it must not be refuted. `vector_gap_*` G, `test_a_smaller_effect_is_rejected` |
| 28A13.9, 28A14.9 (access under a condition) | `MemorySim.contextual` T, `guard_*`, `path_*` P and R, `test_a_changed_condition_is_rejected`, `test_a_changed_entry_is_rejected` |
| 28A15.2 (a redundant load) | `test_loads.Repeated`, `vector_twice`, `flow_repeat` P |

The pairs `vector_16_*` are the frozen row `load-vector-16`: `<4 x s32>` and `<2 x s64>` in the spaces 1, 3, 4 and 5.

## Owners of open items

| Item | Owner |
| --- | --- |
| A refutation without each choice of the old side (`choices-of-the-old-side`) | Closed by stage D ([composition.md](composition.md#choices-of-the-old-side)) |
| More loop forms | Closed by stage D ([composition.md](composition.md#ledger)) |
| `!range`, `dereferenceable`, `invariant` and a branch condition as evidence about an address; vectors of pointers | No mandatory row needs them. They have no verdict. |

## Commands

```sh
lake build
lake env lean tests/RegionForms.lean
python3 tests/test_memory_forms.py
python3 tests/test_memory_context.py
python3 tests/test_historical_loads.py
```
