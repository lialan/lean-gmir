# Phase 2.8 acceptance record

Phase 2.8 gives sequential memory to the function theorem. This page is the entry of the phase. It has the identity of the runs, the
results, the open limits and the commands. It repeats no rule: the documents in the next table are the authority.

**Release decision: READY FOR 2.9.** Reads and writes are complete, so this is not `READ-ONLY PARTIAL`. The decision is valid for a
commit whose Release gate passed.

- The [ledger](../phase26/coverage.json) (key `memory`) has 62 acceptance items with 218 subcases. Each subcase is `PASS` and names
  its evidence. No subcase is `VERSION-INAPPLICABLE`, and nothing waits for a stage of Phase 2.8.
- Each of the 30 mandatory forms has a function-level proof and a refutation, in each address space and with each width of its row
  ([below](#mandatory-forms)).
- The corpus has 224 function proofs, and the base of the phase had 130. No claim is lost, and none is contradicted.
- Strict replay accepts each function claim of the corpus and of the Legalizer workloads.
- CPU time against the base of the phase is between 1.00 and 1.06 times the old one for equal results.
- The claims are about one execution context, at most one wave, and no other agent changes the memory
  ([verification-scope.md](../verification-scope.md)). No claim here is a claim about concurrent execution.

The stage Release repaired the last findings of the phase in the product. So its gate runs the complete regression matrix, the
workloads, the corpus and the performance runs again on the delivered source, and the stage has a commit only if this gate passes.
[record.py](record.py) compares this page and the ledger with the output of the gate: the digest, each count, each condition, the limit of
the CPU ratios, and a passed test for each citation. The log is `.build/phase28/Release.gate.log`, which is not in the repository.

## Identity

| Item | Value |
| --- | --- |
| Base of the phase | `c7b6d980c8b2b49da5d8336c82a0f115148454dc` |
| Base of stage D | `bdcce72070eb1e716ffc404a453fe13e6eb709f5` |
| Base of the stage Release | `afb300c0c852ac81cf250780b7c79e83024feb5e` |
| Checker digest | `cb2e58027ace97c1c09c6d6b4efdeb77a67873a7aefcf8186be324a6baddca61`. Each manifest of the runs below has it |
| LLVM model pin | `37a1706d0eac1774701a0a44d9fb4fa542f56fde` |
| `llc` for the real passes | SHA-256 `2c404c906bbdee1b01d51bd47396cf2019fd771e545d40458796f68a8a1de53f`, `amdgcn-amd-amdhsa`, `gfx1250` |
| Lean | `leanprover/lean4:v4.37.0`, no packages |
| Limits | 900 s for one Lean check of a function with memory, 2 Lean threads for each process, 16 jobs |
| Corpus | 81 pairs with 771 functions. The comparison stops if an input hash, a triple or a data layout differs |

## Documents

| Subject | Document |
| --- | --- |
| Model, contract and observation | [architecture.md](architecture.md), [memory.md](memory.md) |
| Pointers and objects (28A) | [pointers.md](pointers.md) |
| Loads and facts (28B) | [loads.md](loads.md), [forms.md](forms.md) |
| Stores, aliases and widths (28C) | [stores.md](stores.md), [resize.md](resize.md), [summary.md](summary.md) |
| Bulk operations and composition (28D) | [bulk.md](bulk.md), [composition.md](composition.md) |
| Inventory, ledger, interfaces, workloads | [coverage.json](../phase26/coverage.json), checked by [test_memory_registry.py](../../tests/test_memory_registry.py) |

## Acceptance of stage D

The case tables have the expected results, written before the first run. Where a result changed an expectation, the table says so.

| Item | Evidence |
| --- | --- |
| 28D01 to 28D04 | [bulk.md](bulk.md#ledger-of-28d01-to-28d04), and [free_cases.py](../../tests/free_cases.py) for the lengths 1 and 16, the other spaces and known overlaps |
| 28D05 to 28D09, 28D11 to 28D13 | [composition.md](composition.md#ledger) |
| 28D10.1 One entry | `test_memory_acceptance.Entries`: `diff`, `diff --forward`, `offline` and `pass` give one statement, one contract and one verdict |
| 28D10.2 Integer and vector regression | The complete matrix ([matrix.py](../../tests/matrix.py)) and the [corpus](#historical-verdicts) |
| 28D10.3 Cache between the packages | `test_memory_acceptance.Cache`: functions with and without memory use one cache, and no verdict changes |
| 28D10.4 The nine historical cases | [forms.md](forms.md) and `test_historical_loads.py`: each one is `PROVED` with strict replay |
| 28D10.5 Performance | [Below](#performance) |
| 28D10.6 Trusted parts | [Below](#trusted-parts) |
| 28D10.7 Tracker issues | [Below](#tracker-issues) |
| 28A13 to 28A16 | Each subcase is `PASS` in the ledger. The last ones were closed by the stages B, C and Dcore |

[acceptance_cases.py](../../tests/acceptance_cases.py) has the cases that no other table had: the lanes of an entry register, the
exact bits of floating-point numbers, and addresses below and behind an object of the function.

## Mandatory forms

`memory.forms` of the ledger freezes 30 mandatory forms. `test_widths.Registry` reads the MIR of the case tables and requires a pair
with `PROVED` and a pair with `REFUTED` for each cell. The production classes run each pair through `gmir diff` and strict replay, and
[byte_model.py](../../tests/byte_model.py) or the model of the pointer tests gives the same answer without the pipeline. MachineVerifier
of LLVM accepts both sides of each pair (`Verifier` in `test_widths.py` and `test_stores.py`, and [test_memory_legal.py](../../tests/test_memory_legal.py)).

| Forms | Cells | Cases |
| --- | --- | --- |
| 16 forms of accesses and bulk operations | Form, address space and width. Natural and weaker alignment of each form | [width_cases.py](../../tests/width_cases.py), 436 pairs |
| 14 forms of pointers and objects | Form and address space | [pointer_cases.py](../../tests/pointer_cases.py), [object_cases.py](../../tests/object_cases.py) |

The weaker alignment is in space 1 only.

## Demonstrations

Each input is in a lasting test, and strict replay accepts each claim.

| | Real `G_ZEXTLOAD` | Store to load forwarding between blocks | Accesses with a partial overlap |
| --- | --- | --- | --- |
| Original: `PROVED` | `zext_inreg_8_zextload_s32`, a run of the combiner of LLVM ([forms.md](forms.md#demonstration-a-real-zextload)) | `path_store_apart`: the block between writes the next word | `overlay`: 0x11223344 at p, the byte 0xaa at p+1, then a load |
| One change: `REFUTED` | `G_SEXTLOAD` for `G_ZEXTLOAD` | `path_store_part`: the block between writes one byte of the word | `overlay_moved`: p+2 for p+1 |
| Only memory shows the error: `REFUTED` | | `forward_deleted`: the result is equal, and the store is removed | `overlay_moved_memory`: no result |
| Without the premise | No memory operand: no verdict, `missing-memory-operand` | `path_store_any`: nothing separates the two pointers, and the pair is `REFUTED`. A fact of one edge only: Lean refuses the proposal (`test_stores.Kernel`) | The changed byte is not removed from the known word: strict replay refuses the evidence (`test_stores.Overlap`) |
| Tests | `test_historical_loads.Demonstration` | `test_stores.Paths`, `test_resize.Forward` | `test_stores.Overlap` |

### Examples

| Verdict | Pair | Reason |
| --- | --- | --- |
| `PROVED` | `shuffle_vector_to_copy`, output of LLVM's pre-legalizer combiner | One element of a loaded vector is stored. The new side loads only this element |
| `PROVED` | `copy_word`, output of LLVM's Legalizer | A copy of 4 bytes becomes one load and one store |
| `PROVED` | `loop_bounded` | A loop with a memory update in each round |
| `REFUTED` | `chain_byte` | The results are equal, and one stored byte is wrong |
| `REFUTED` | `move_to_copy` | A copy without overlap in the place of a move, with ranges that overlap |
| `REFUTED` | `below_store` | The new side stores below the base of an object |

## Historical verdicts

| Metric | Base of Phase 2.8 | Release |
| --- | --- | --- |
| Functions | 771 | 771 |
| Functions with GMIR changes | 580 | 553 |
| Function-level `PROVED` | 130 | 224 |
| Function-level `REFUTED` | 10 | 10 |
| Local results only | 10 | 1 |
| `UNKNOWN` | 12 | 27 |
| `UNSUPPORTED` | 418 | 291 |
| Capture failures | 0 | 0 |
| Strict replays that failed | not run | 0 of 81 |
| Outputs without a claim and without evidence to replay | not run | 5 |

| Change | Functions | Class |
| --- | --- | --- |
| `UNSUPPORTED` to `PROVED` | 84 | New proof |
| `REGIONS_REFUTED` or `REGIONS_PROVED` to `PROVED` | 10 | New proof |
| `UNSUPPORTED` to `NO_GMIR_CHANGE` | 27 | The text of the function is equal on both sides |
| `UNSUPPORTED` to `UNKNOWN` or `REGIONS_PROVED` | 16 | No function claim in either run |

- The base refused a function with an unknown operation before it compared the two sides. So it called 27 unchanged functions
  `UNSUPPORTED`. `report.py --inputs` reads the two MIR files, which must have the recorded hash, and compares the text. Without equal text,
  such a change stops the check.
- 43 of the 224 proofs have the memory part of the contract. 34 of them have a memory access, and 9 only a pointer.
- The base also has the stages of the Phases 2.7 and 2.9 that the trunk has now. So the new proofs are not all from this phase.

### Legalizer workloads

[workloads.py](workloads.py) runs LLVM's `Legalizer` on the 17 files of the inventory that had no capture, compares each function
and reads the results. The files have 701 functions.

| Result | Functions |
| --- | --- |
| `PROVED`, with strict replay | 81 |
| No change, or no function in one of the outputs that can be compared | 292 |
| `UNSUPPORTED` | 292 |
| `UNKNOWN` | 32 |
| `REGIONS_REFUTED`, which is no function claim | 4 |

Each changed function whose forms are all mandatory is `PROVED`: 100 % of the frozen scope. The program fails if one of them has another
result. It prints the form that excludes each other function, for example a load of 96 bits. The four local results are loads of
`<3 x s16>` with a free lane, which is no mandatory form.

### Claims with a condition

A report row lists the conditions of its claim in `assumptions`. A count of claims must name the conditional ones apart (F28-017):

| Condition | Corpus | Workloads |
| --- | --- | --- |
| No other agent changes the memory, and each byte is defined or poison | 34 of 234 claims | 72 of 81 |
| `memory-constants:space-4-is-not-written-through-space-0-or-1` | 0 | 0 |
| `symbol-has-one-address` | 1 | 0 |
| `frame-index-has-one-address` | 0 | 0 |
| `memory-copies:partly-undefined-source-undefines-destination` | 0 | 0 |

`llc` can break `frame-index-has-one-address` under register pressure ([pointers.md](pointers.md)). No claim about a real function
in this record depends on it.

## Performance

Both revisions ran at the same time on one host with 32 cores and other jobs, so both had the same load. The wall time is the best run, and the CPU
time is the median. The peak is the largest process. With one to three runs, no percentile is given.

| Workload | Runs | Wall old, s | Wall new, s | CPU old, s | CPU new, s | CPU ratio | Peak old, MB | Peak new, MB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Small rewrite | 3 | 3.87 | 3.89 | 4.39 | 4.44 | 1.01 | 1590 | 1635 |
| Arithmetic with flags | 3 | 6.24 | 6.42 | 7.47 | 7.55 | 1.01 | 1633 | 1686 |
| Choices | 3 | 7.83 | 8.06 | 10.59 | 10.73 | 1.01 | 1619 | 1674 |
| Two results | 3 | 6.04 | 6.12 | 11.26 | 11.29 | 1.00 | 1718 | 1766 |
| Bit fields | 3 | 6.6 | 6.73 | 8.62 | 8.83 | 1.02 | 1717 | 1761 |
| Several blocks | 3 | 3.95 | 4.02 | 4.68 | 4.82 | 1.03 | 1608 | 1645 |
| Loop (`count_mask`) | 3 | 4.99 | 5.12 | 6.02 | 6.2 | 1.03 | 1622 | 1674 |
| 512 instructions | 3 | 34.06 | 35.54 | 118.16 | 124.83 | 1.06 | 3435 | 3623 |
| Local change, empty cache | 1 | 25.95 | 26.19 | 110.01 | 113.05 | 1.03 | 2455 | 2619 |
| Local change, warm cache | 3 | 7.19 | 7.68 | 8.27 | 8.57 | 1.04 | 2463 | 2630 |
| Strict replay: small rewrite | 1 | 2.07 | 2.11 | 2.34 | 2.39 | 1.02 | 1593 | 1630 |
| Strict replay: flags | 1 | 3.06 | 3.14 | 3.56 | 3.63 | 1.02 | 1620 | 1664 |
| Strict replay: choices | 1 | 3.26 | 3.38 | 4.29 | 4.43 | 1.03 | 1617 | 1665 |
| Strict replay: two results | 1 | 4.64 | 4.6 | 7.49 | 7.47 | 1.00 | 1683 | 1727 |
| Strict replay: bit fields | 1 | 4.22 | 4.24 | 4.99 | 4.99 | 1.00 | 1717 | 1747 |
| Strict replay: several blocks | 1 | 2.18 | 2.21 | 2.67 | 2.66 | 1.00 | 1600 | 1644 |
| Strict replay: loop | 1 | 2.55 | 2.6 | 3.19 | 3.22 | 1.01 | 1620 | 1666 |
| Strict replay: 512 instructions | 1 | 36.95 | 39.57 | 117.68 | 122.92 | 1.04 | 3334 | 3571 |

- Each result is `PROVED` or `ACCEPTED` with both revisions.
- Each workload ran alone, with both revisions at the same time.
- The corpus needs 778 s of CPU time and not 423 s: 94 more functions have a proof, and 15 more get to the search. The largest
  process has 1996 MB, and the base has 1749 MB. In these runs the check of the library by `leanchecker` used its saved result.
- The chains of 29, 209, 10,009 and 100,009 instructions are `PROVED` in both modes, with this checker digest and on the same host with other jobs.
  The longest one needs 390 s and 56.3 GB in one file, and 257 s and 50.3 GB in chunks (1 GB is 10^9 bytes).

## Trusted parts

| Part | Added by Phase 2.8 | Check |
| --- | --- | --- |
| Lean statements | `MemoryState`, `MemoryEffect`, `MemoryContract`, `MemoryProgram.Refines` | [MemoryModel.lean](../../GMIR/MemoryModel.lean), [MemoryEffect.lean](../../GMIR/MemoryEffect.lean) and [MemoryProgram.lean](../../GMIR/MemoryProgram.lean) are the definitions that a reader must accept |
| Lean proofs | Each `Memory*.lean` file | The kernel, `leanchecker` on the library, and the axioms `propext`, `Classical.choice` and `Quot.sound` only. No `sorry`, `native_decide` or new axiom |
| Importer | `region_memory.py`, `region_pointer.py`, `region_load.py`, `region_bulk.py` | It writes the Lean term from MIR. Lean prints the term, and strict replay writes it again. `test_free.Statement` compares a copy with the program of the theorem |
| Independent model | None. [byte_model.py](../../tests/byte_model.py) is a test | An interpreter of the MIR text that uses nothing of the pipeline agrees with each verdict of the case tables |
| Search | `region_memory_search.py` and the files `region_*_search.py` | Not trusted. The `Kernel` classes make one rule wrong, and Lean refuses each proposal |

## Tracker issues

The repository has no text of the tracker issues. This is the coverage that they can use. The owner of the tracker decides if an issue closes.

| Issue | Covered now | Not covered |
| --- | --- | --- |
| A01, the part that needs pointers (28A) | `G_PTR_ADD`, `G_PTRMASK`, `G_PTRTOINT`, `G_INTTOPTR` and `G_ADDRSPACE_CAST` for the frozen spaces, with alignment facts | Vectors of pointers, pointers above 64 bits, casts between the spaces 0 and 5, `inbounds` on the new side |
| D01 | Loads, stores, copies and fills of 1 to 16 bytes in the spaces 0, 1, 3, 4 and 5, in blocks, branches and loops with a sequential contract | Volatile and atomic accesses, fences, calls, loops over a heap without a bound, and concurrent execution |
| D02 (28B12) | The nine historical cases, with the four of `combine-sext-inreg`, are `PROVED` with strict replay. None is `UNKNOWN` | The [real pairs](memory.md) without a proof |

## Interface for Phase 2.9

| Need of a floating-point operation | Interface |
| --- | --- |
| A load after a store returns each bit | `MemoryState.load_store` in [MemoryEffect.lean](../../GMIR/MemoryEffect.lean) |
| Bits of a signaling NaN, a negative zero, a half and a double | `test_memory_acceptance.Bits`: the exact bits are `PROVED`, and a changed bit is `REFUTED` |
| Lanes of a vector | [MemoryForms.lean](../../GMIR/MemoryForms.lean), [MemoryVector.lean](../../GMIR/MemoryVector.lean) |
| Size, alignment, space and order of each access | The effect in `graph.old.json` and `graph.new.json`, and the program that Lean checks |
| Registers and memory in one observation | `MemoryObsRefines` |

A floating-point operation with a choice of its NaN, next to a memory access, has no importer (`float-sites-in-memory`). Phase 2.9, stage D, owns it.
The Lean theorems accept such a choice. Format, rounding and NaN rules are not in this phase, and no second memory model is necessary.

## Open limits

A correct pair without a verdict is a limit and no error. No acceptance item and no mandatory form needs one of these:

- **Expansions with several accesses.** LLVM writes `inbounds` in the second address, and this flag needs the extent of the object
  ([bulk.md](bulk.md#output-of-the-legalizer)). `dereferenceable invariant` has no rule.
- **Real pairs of the combiners.** The range of an intrinsic, and one division instruction for two ([memory.md](memory.md)).
- **A store that only the new side has**, also into an object of the function (`above_added_store`).
- **One copy as two copies with their own tests** (`split_copy`). In local memory it is proved.
- **A copy or a move of 8 or 16 bytes as words, directly after a store to its source** (`copy_known_source`, `move_known_source`). The
  search does not relate the stored value to the loaded words, so the correct pair is `UNKNOWN`. Without this store, or with a store to
  the destination or to another memory, the pair is proved. The stage Release found this with the first version of `width_cases.py`.
- **An addition of 0 to the address of the first word of a fill** has no proof. The Legalizer does not write it.
- **Free high bits.** A refutation needs a reader that ignores them ([composition.md](composition.md#choices-of-the-old-side)).
- **Poison or fresh bytes.** A counterexample that needs a poison byte of the entry state has no verdict, because the Legalizer makes such
  loads itself. `part_of_wide` is an example. A fresh byte of an object is `undef` in LangRef, and it gives no counterexample.
- **A frame object with less alignment than the access of the old side** gives no counterexample.
- **Two loads of equal bytes.** The condition of a branch gives no equality of two loaded values (RD05, `fallback`).
- **Two views of one entry register** ([acceptance_cases.py](../../tests/acceptance_cases.py), `view_*`). The kernel state has one value for each name.
- **Other targets.** A function of AArch64 with memory has no verdict (28D09.3).
- **Semantic risk.** The contract leaves out entry states with `undef` bytes, and it makes the complete destination of a copy with a partly undefined source
  undefined. Each claim that depends on this names it.

## Skipped tests

These tests of the complete matrix skip themselves. The gate compares this table with the logs.

| Test | Reason in the log | Note |
| --- | --- | --- |
| `test_region_discovery.RD03.test_RD03_per_lane_masked_writes` | a write under the EXEC mask of a wave is outside the scope | The lanes of an LLVM vector have a model |
| `test_region_discovery.RD04.test_RD04_two_phase_alignment_end_to_end` | GMIR pipeline: the aligner gives no sync/half phase plan | A plan of the alignment, and not a part of the memory model |
| `test_region_alignment.FixedMachine.test_every_length_is_proved_in_both_modes` | set GMIR_FIXED_MACHINE=1 | A scale test with up to 100,009 instructions. It ran apart from the matrix ([commands](#commands)) |
| `test_vector_flow.Provenance.test_the_upstream_input_is_the_file_of_the_pin` | set LLVM_SRC to a checkout of LLVM | The gate of stage D runs it with this variable |

RD05 skipped itself before, because the pipeline had no memory model. It runs now.
The modules that need the checkout `.consumer` are not in the matrix ([list](../phase26/acceptance.md#tests-that-were-not-run)).

## Review findings

Each deferred finding of Phase 2.8 has one of these results.

| Finding | Result |
| --- | --- |
| F28-001 | Fixed by stage A: `atomic-effect`, `volatile-effect` and `unmodeled-memory-opcode` are apart (`test_memory.Effects`) |
| F28-002 | Fixed by stage A: a pair with only pointers has the memory part, and an unknown effect is never a calculation (`test_memory_model.py`) |
| F28-003 | Fixed by stage A: each claim with an access has `memory-bytes:defined-or-poison` in `assumptions` |
| F28-004 | `test_memory_acceptance.Frames`. `MemoryContract.Entry.live` gives the permission for exactly `[0, size)` |
| F28-005 | The `Theorems` classes and `tests/Trust.lean` permit only the three standard axioms, and the gate refuses `sorry`, `axiom` and `native_decide` |
| F28-006 | `test_memory_contract.Contract` compares `contractHash` of real runs |
| F28-007, F28-022, F28-054 | No split is necessary. The longest group of these modules needed 247 s |
| F28-008 to F28-012 | `production_requests.UNSEEN` names the three tests with the reason |
| F28-013 to F28-016 | `collect` and `check` ran for `test_memory_contract` and `test_memory_registry` |
| F28-017 | [Claims with a condition](#claims-with-a-condition) |
| F28-018 | [pointers.md](pointers.md) says that a low address counts as possible |
| F28-019, F28-021, F28-024, F28-040, F28-042 | Corrected in `region_pointer.py`, `region_graph.py`, `region_memory.py` and `region_load.py` |
| F28-020, F28-058 | Each production class has the isolation marker |
| F28-023 | A rule for constant memory: `constant_forward`, `constant_moved` |
| F28-025 | No search starts if an access has no model, and the reason names the effect |
| F28-026, F28-030, F28-034, F28-041 | The shared limits |
| F28-027 | No defect: `test_region_mutants.py` passes. It uses `extra_store` only as an input |
| F28-028, F28-059 | `fill`, and `MemoryProgram.not_refines_through`. The interface row has the exact rest |
| F28-029, F28-038, F28-047 | Fixed by the stages C and Ccore, and the pairs are proved. A pair that still has no proof is in [stores.md](stores.md) |
| F28-031 | A write on each path to the exit is sufficient |
| F28-032, F28-044 | `path-facts` and `function-memory` are `AVAILABLE` |
| F28-033 | `choice_join` is refuted |
| F28-037, F28-050 | `dead` and `fadeBytes`: `poison_*` |
| F28-039 | The condition of a branch is a value on its edge |
| F28-043, F28-048 | The gate reads the summary line of `unittest` |
| F28-049, F28-051 | No defect. The [open limits](#open-limits) have the reason for each |
| F28-052 | An object above the address width has no verdict |
| F28-053, F28-056 | [summary.md](summary.md) and [bulk.md](bulk.md) say so, and the report row names the condition of a copy |
| F28-055 | `free_cases.py` has each frozen length with a proof and a refutation |
| F28-057, F28-062 | Corrected in `region_bulk.py`, `region_memory.py` and `check.py` |
| F28-060 | An exclusion in the ledger (`ptradd-inbounds`) |
| F28-061 | `test_free.Statement` |
| F28-063 | `fills_exchanged` is proved. `split_copy` is an open limit |
| F28-064 | `join_copy` is proved |
| F28-065 | The interface row `float-sites-in-memory`, with Phase 2.9 as the owner |
| F28-066 | `test_memory_acceptance.Lanes` |
| F28-067 | `overlap`: `overlap_known`, `overlap_down`, `overlap_path` |
| F28-068 | No defect of the source. The number of groups depends on the matrix, and this record gives none |
| F28-069 | Fixed by Release: `test_memory_acceptance.Cache` has the isolation marker, and the check also sees `region_replay.strict` without a call |
| F28-070 | Fixed by Release: `shared_each_path` in `load_cases.py` and `path_condition` in `memory_context_cases.py`, each with a refutation |
| F28-071 | Fixed by Release: the report row and the contract name the condition of constant memory (`test_free.Values`) |
| F28-072 | Fixed by Release: the renderer refuses a refutation that must enumerate more than 14 free bits. No test needs a time limit |
| F28-073 | Fixed by Release: [record.py](record.py) compares this record with the gate, and `test_memory_record.py` shows that it finds a difference |
| F28-074 | Fixed by Release: the message names the two registers that share storage |
| F28-075 | Fixed by Release: the search tests the copy first, so the answer is `partly-undefined-copy` (`unsure_copy_other`, `join_copy_unsure_other`) |
| F28-076 | Fixed by Release: each production pair of the pointer, load, memory, bulk and contract tables declares its input registers. `test_memory_legal.py` gives each side to MachineVerifier |
| F28-077 | Fixed by Release: the search also tries a stored range and a loaded range that begin 1, 2, 4, 8 or 16 bytes apart, in both directions (`move_two_early`, `move_two_early_behind`) |
| F28-078 | Fixed by Release: a cited class or module needs `ok` for each test that was not skipped (`test_memory_record.Ledger`) |
| F28-079 | Fixed by Release: the load of the host changes only the times. A ratio that differs from the record is a note, and only a ratio above 1.5 stops the gate. No answer of the corpus names a time limit |
| F28-080 | Fixed by Release: `region_unread.certain` reads each block that all paths to a return go through (`choice_later`) |
| F28-081 | Fixed by Release: the long chains ran on the delivered checker ([performance](#performance)) |

This stage also repaired two tests of stage B. `test_memory_context.py` changed a proof, and strict replay refused it because of a digest,
before Lean read the proof. The helper now writes each digest again, and Lean refuses the proof.

## Commands

```sh
lake build
export LLC=<llc> GMIR_LLC=<llc> GMIR_LONG=1 PYTHONPATH=tests:region-core/tests
python3 -B -S tests/matrix.py jobs > .build/matrix.jobs
python3 -B -S tests/run_groups.py .build/matrix.jobs --logs .build/matrix --jobs 12 --serial='-heavy$'

# The Legalizer workloads: make the inputs, run the product, read the results.
python3 docs/phase28/workloads.py inputs .build/workloads --llc <llc>
python3 docs/phase28/workloads.py run .build/workloads
python3 docs/phase28/workloads.py read .build/workloads

# The history and the performance. <base> is a build of c7b6d980 in another directory.
python3 docs/phase26/measure.py corpus <base> <corpus> .build/corpus-old
python3 docs/phase26/measure.py corpus . <corpus> .build/corpus-new --replay
python3 docs/phase26/report.py corpus .build/corpus-old .build/corpus-new --check --inputs <corpus>
python3 docs/phase26/measure.py perf <base> .build/perf-old
python3 docs/phase26/measure.py perf . .build/perf-new
python3 docs/phase26/report.py perf .build/perf-old .build/perf-new

# This record and the ledger against the runs. The two tables are the output of report.py.
python3 docs/phase28/record.py run docs/phase28/acceptance.md --corpus .build/corpus-new --corpus-table <corpus.md> \
  --perf-table <perf.md> --workloads .build/workloads
python3 docs/phase28/record.py ledger .build/matrix

# The long chains.
GMIR_FIXED_MACHINE=1 GMIR_BENCH_OUT=.build/chains.json python3 -B -S -m unittest test_region_alignment.FixedMachine
```
