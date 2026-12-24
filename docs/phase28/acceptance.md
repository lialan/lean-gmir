# Phase 2.8 acceptance record

Phase 2.8 gives sequential memory to the function theorem. This page is the entry of the phase. It has the identity of the runs, the
results, the open limits and the commands. It repeats no rule: the documents in the next table are the authority.

- The [ledger](../phase26/coverage.json) (key `memory`) has 62 acceptance items with 218 subcases. Each subcase is `PASS` and names
  its evidence. No subcase is `VERSION-INAPPLICABLE`, and nothing waits for a stage of Phase 2.8.
- The corpus has 224 function proofs, and the base of the phase had 130. No claim is lost, and none is contradicted.
- Strict replay accepts each function claim of the corpus and of the Legalizer workloads.
- CPU time against the base of the phase is between 0.98 and 1.06 times the old one for equal results.
- The claims are about one execution context, at most one wave, and no other agent changes the memory
  ([verification-scope.md](../verification-scope.md)). No claim here is a claim about concurrent execution.

The gate of stage D runs the complete regression matrix, the workloads, the corpus and the performance runs again on the delivered
source, and the stage has a commit only if this gate passes. Its log is `.build/phase28/D.gate.log`, which is not in the repository.

## Identity

| Item | Value |
| --- | --- |
| Base of the phase | `c7b6d980c8b2b49da5d8336c82a0f115148454dc` |
| Base of stage D | `bdcce72070eb1e716ffc404a453fe13e6eb709f5` |
| Checker digest | `b28a6000d2f9e760e6aa1893c07c2e06af5b087e982b5b97a5b8e6237f2ac7ec`. Each manifest of the runs below has it |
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

| Metric | Base of Phase 2.8 | Stage D |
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
| Small rewrite | 3 | 4.42 | 4.58 | 4.65 | 4.69 | 1.01 | 1594 | 1633 |
| Arithmetic with flags | 3 | 7.05 | 7.11 | 7.8 | 7.97 | 1.02 | 1618 | 1664 |
| Choices | 3 | 8.9 | 8.99 | 11.08 | 11.21 | 1.01 | 1619 | 1669 |
| Two results | 3 | 6.59 | 6.72 | 11.74 | 11.86 | 1.01 | 1703 | 1752 |
| Bit fields | 3 | 7.21 | 7.25 | 9.11 | 9.2 | 1.01 | 1720 | 1762 |
| Several blocks | 3 | 4.5 | 4.63 | 4.91 | 5.14 | 1.05 | 1603 | 1640 |
| Loop (`count_mask`) | 3 | 5.44 | 5.51 | 6.31 | 6.52 | 1.03 | 1622 | 1671 |
| 512 instructions | 3 | 42.96 | 45.39 | 104.68 | 110.6 | 1.06 | 3389 | 3565 |
| Local change, empty cache | 1 | 30.19 | 35.03 | 100.9 | 100.9 | 1.00 | 2456 | 2623 |
| Local change, warm cache | 3 | 9.59 | 9.7 | 8.29 | 8.69 | 1.05 | 2456 | 2638 |
| Strict replay: small rewrite | 1 | 2.34 | 2.3 | 2.53 | 2.47 | 0.98 | 1591 | 1633 |
| Strict replay: flags | 1 | 3.59 | 3.62 | 3.83 | 3.88 | 1.01 | 1607 | 1624 |
| Strict replay: choices | 1 | 4.05 | 4.02 | 4.8 | 4.78 | 1.00 | 1632 | 1667 |
| Strict replay: two results | 1 | 4.97 | 4.98 | 7.63 | 7.56 | 0.99 | 1690 | 1767 |
| Strict replay: bit fields | 1 | 4.63 | 4.8 | 5.31 | 5.47 | 1.03 | 1708 | 1758 |
| Strict replay: several blocks | 1 | 2.47 | 2.58 | 2.75 | 2.88 | 1.05 | 1597 | 1641 |
| Strict replay: loop | 1 | 2.82 | 2.99 | 3.36 | 3.54 | 1.05 | 1614 | 1663 |
| Strict replay: 512 instructions | 1 | 43.74 | 45.0 | 106.43 | 111.17 | 1.04 | 3376 | 3556 |

- Each result is `PROVED` or `ACCEPTED` with both revisions.
- Each workload ran alone, with both revisions at the same time.
- The corpus needs 873 s of CPU time and not 477 s: 94 more functions have a proof, and 15 more get to the search. About 92 s of it are
  the one check of the new library by `leanchecker`, in the first command. This check also has the largest peak, 3172 MB. The next one is
  1976 MB. The base has 2996 MB.
- The chains of 29, 209, 10,009 and 100,009 instructions are `PROVED` in both modes, on the same host with other jobs. The longest one needs
  364 s and 56.3 GB in one file, and 258 s and 50.3 GB in chunks (1 GB is 10^9 bytes).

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

# The long chains.
GMIR_FIXED_MACHINE=1 GMIR_BENCH_OUT=.build/chains.json python3 -B -S -m unittest test_region_alignment.FixedMachine
```
