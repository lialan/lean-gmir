# Deferred review findings of Phase 2.6

The reviews of Phase 2.6 recorded 62 findings that did not block their stage: 55 in the
stages A1 to D2, six in Integration and one in Release. This table has the result of each one. "Fixed"
means that the code, the test or the document changed. "Not a defect" means that the tool
gives no wrong result, and the last column has the evidence. "Moved" means that the user
moved the work to a later phase. No finding is open for Phase 2.6.

Without another file name, a test class is in
[test_phase26_fixes.py](../../tests/test_phase26_fixes.py).

| Finding | Subject | Result | Evidence |
| --- | --- | --- | --- |
| F26-001 | Library checks counted across replays | Fixed | `test_refinement.py`, stage A2 |
| F26-002 | `ir_tools.sh` could delete another directory | Fixed | `InstallScript` |
| F26-003 | Mode of `ir_tools.sh` | Fixed | Stage A2 |
| F26-004 | The target check compared the spelling | Fixed | `SameTarget` |
| F26-005 | Processes stayed after a Lean time limit | Fixed | `TimeLimit`; `worker.run_tree` |
| F26-006 | A patch in a mixed format could hide a path | Fixed | `MixedPatch` |
| F26-007 | Strict replay did not check the capture of a record without a contract | Fixed | `NoContract` |
| F26-008 | `test_live_extraction.py` did not run alone | Fixed | The matrix runs this module as its own jobs |
| F26-009 | No sample for a truncation of the fourth input | Fixed | `Samples.test_the_fourth_input` |
| F26-010 | The text about an unused division was too general | Fixed | Stage B3; [flags.md](flags.md#dependency-on-i04) and [divisions.md](divisions.md#results-that-changed) |
| F26-011 | No limit sample for a function with one input | Fixed | `Samples.test_the_only_input_is_a_shift_amount` |
| F26-012 | Exception for a shift in an unreachable block | Fixed | `Samples.test_an_unreachable_shift` |
| F26-013 | An LLVM helper uses the other width of a shift | Fixed | [shifts.md](shifts.md#a-range-test-in-llvm-that-uses-the-other-width) |
| F26-014 | Nested parallel jobs passed the limit | Fixed | `Schedule` runs the three parallel parts of the gate with the real tools; `Slots`; `tests/slots.py` |
| F26-015 | The reverse statement lost the division conditions | Fixed | `DivisionStatements` |
| F26-016 | The sampler did not separate UB from poison | Fixed | `Samples.test_a_hidden_trap` |
| F26-017 | One changed region in two blocks had no composition | Fixed | `RegionPorts` |
| F26-018 | The document and the vector rule differed | Fixed | `DivisionStatements.test_vectors_are_refused`, [reference.md](../reference.md#poison-flags) |
| F26-019 | The sampler paired values of different branches | Fixed | `BranchSamples` |
| F26-020 | Two ports with equal expressions had no composition | Fixed | `EqualOutputs` |
| F26-021 | The reference compared only a part of a return | Fixed | `Observation` in `test_flags.py` |
| F26-022 | An ordinary use and an `undef` use of one register lost their relation | Fixed | Stage C2 refuses the form (`implicit-def-undef-operand`); `REFUSED` in `test_choice_production.py` |
| F26-023 | `undef` operands of a PHI, a branch and a return | Fixed | `Import` in `test_region_choice.py`, [choices.md](choices.md#implicit_def) |
| F26-024 | The loop rule for repeated uses was too strict | Fixed | `Sharing` in `test_region_choice.py` |
| F26-025 | Fixtures with an illegal `COPY` width | Fixed | `Execution.test_legal_inputs` in `test_region_choice.py` |
| F26-026 | The gate summary did not show skipped tests | Fixed | `tests/matrix.py report` lists the number and the name of each one |
| F26-027 | Samples outside the range of `i1` | Fixed | Stage C2 |
| F26-028 | No refutation for a source with a 32-bit free choice | Not a defect | [Below](#findings-that-are-not-defects) |
| F26-029 | Four correct changes of control flow have no proof | Not a defect | [Below](#findings-that-are-not-defects) |
| F26-030 | No `--total` verdict for a function with a choice | Not a defect | [Below](#findings-that-are-not-defects) |
| F26-031 | The forgery test did not reach the Lean binding | Fixed | `Forgery` in `test_choice_production.py`: `lean=` names the evidence that the Lean checker rejects |
| F26-032 | Statements about choices did not use the proof cache | Fixed | `ProofReuse.test_planned_statements_use_the_proof_cache` |
| F26-033 | The document gave a too wide limit for refutations | Fixed | [choices.md](choices.md#proof-rules) counts the open choice bits |
| F26-034 | A 32-bit carry has no model | Not a defect | [Below](#findings-that-are-not-defects) |
| F26-035 | No total correctness for a branch on a carry | Fixed | `DefinedResults` |
| F26-036 | A changed region could not end at a physical register | Fixed | `PhysicalOutputs`; [below](#numbers-of-physical-registers) |
| F26-037 | The archive of the checker missed files | Fixed | `Package` |
| F26-038 | Fixtures had the wrong legalization property | Fixed | `Verifier` in `test_multi_result.py` |
| F26-039 | Two splits of one value shared a node | Fixed | `Importer.test_two_splits_of_one_value` |
| F26-040 | The coverage inventory and the cases differed | Fixed | `Inventory` in `test_coverage.py` compares both directions |
| F26-041 | Type of an `undef` operand with a floating-point type | Fixed | `Importer.test_an_undef_use_has_the_type_of_its_register` |
| F26-042 | Bit operations lost the fact that a value is defined | Fixed | `DefinedResults` |
| F26-043 | The text gave a too wide exhaustive check | Fixed | Stage D2; [bit-composition.md](bit-composition.md#evidence) |
| F26-044 | Counters of one batch contained an earlier batch | Fixed | `ProofReuse.test_a_batch_counts_its_own_processes` |
| F26-045 | A test of permissions depended on the user | Fixed | `Fake` in `test_library_cache.py` makes the call fail |
| F26-046 | `--gate-log` accepted a directory | Fixed | `Reuse` in `test_run_groups.py` |
| F26-047 | A damaged record could stop the runner | Fixed | `Reuse.test_a_damaged_record_is_not_reused` in `test_run_groups.py` |
| F26-048 | Two views of one entry register were two inputs, so an equivalent pair was `REFUTED` | Fixed | `RegisterOverlap`; [below](#overlapping-registers) |
| F26-049 | An offset in the wrong operand place was accepted | Fixed | `Importer.test_an_immediate_has_a_fixed_place` |
| F26-050 | A stored certificate could reuse a library check | Fixed | `ProofReuse.test_an_earlier_certificate_gets_a_real_check` |
| F26-051 | `gmir prove` lost the record of a reuse | Fixed | `ProofReuse.test_prove_reports_the_first_replay` |
| F26-052 | `import tests.region_fixtures` failed | Fixed | `Isolation` in `test_library_cache.py` |
| F26-053 | The audit of reusable groups missed a forgery test | Fixed | `Always` in `test_run_groups.py` |
| F26-054 | Three compiler tests did not find `llc` | Fixed | `region_fixtures.LLC` is the one place that finds it |
| F26-055 | An axiom test compared only a prefix | Fixed | `Rendered` in `test_bits.py` compares the full set |
| F26-056 | The corpus comparison accepted missing replay records | Fixed | `GateTools.test_a_missing_record_stops_the_comparison` |
| F26-057 | The parity test did not replay each output or compare the theorem of a refutation | Fixed | `test_entry_parity.py` |
| F26-058 | Memory and time of the register number check for very long functions | Moved | Phase 2.7, stage D, by a decision of the user on 2026-12-22. A performance limit; [measured](acceptance.md#performance). That stage [closed it](../phase27/acceptance.md#long-functions) |
| F26-059 | The corpus comparison ignored a failed command of the baseline | Fixed | `GateTools.test_a_missing_record_stops_the_comparison` |
| F26-060 | Parallel replays in one process share the counter of library checks | Not a defect | [Below](#findings-that-are-not-defects) |
| F26-061 | The text about choices gave limits that no longer exist | Fixed | [choices.md](choices.md#production) |
| F26-062 | A document gave a wrong path of the pinned LangRef | Fixed | [bit-composition.md](bit-composition.md#llvm-source). No other document has this path |

The review of the Release stage also had one finding that blocked the stage: the local
freeze statements gave each `G_FREEZE` of one `G_IMPLICIT_DEF` its own value, and
`ChoiceProgram` gives them one. The local statements now refuse such a definition.
[choices.md](choices.md#local-statements) has the rule and the list of all places that
give a meaning to an undefined value. The tests are `SharedDefinition` and
`test_split_freeze` in `test_cli.py`.

## Overlapping registers

This finding was a wrong `REFUTED`. One side read `$vgpr2_vgpr3`, and the other side
read `$vgpr2`. The common contract had one input for each name, so the entry state of
the counterexample gave two values to one register. Such an entry state does not exist.

`region_core/storage.py` gives the register units of each name. `target_gaps` of
`region_core/contract.py` compares the units of the entry registers of the two sides.
An overlap of two different names is `register-overlap`, and the function has no
verdict. If one of the two names has vector lanes, `check_views` (`region_vector.py`) stops the
pair earlier, with the reason `register-view`. At the exits, both sides must observe the same names in the same places. An
observed register that a side does not write is an entry register of this side, so the
same check includes it. The planner, the binding, the
refuter and strict replay read the same function on the same contract. So evidence
from an earlier tool fails strict replay
(`RegisterOverlap.test_evidence_of_the_earlier_rule_fails`).

## Numbers of physical registers

A kill set is a bit set, so the correction of F26-036 gives small numbers to physical
registers: they start at 2^20 and not at 2^40. The observer in the theorem uses the
same bound, `firstLocation` in `GMIR/Program.lean`: a return shows a location only if
its number is not below it. A different bound there would make the theorem silent
about the return register. Therefore each generated proof and refutation starts with
the statement `firstLocation = 1048576`, which the kernel checks.
`PhysicalOutputs.test_the_theorem_sees_the_return_register` and `pipeline_location` in
[RegionRename.lean](../../tests/RegionRename.lean) are the regression tests.

## Findings that are not defects

In the first four cases the status is `UNSUPPORTED` or `REGIONS_PROVED`. No verdict is
wrong, and strict replay accepts no claim for them. The last case is about a number in
the answer of strict replay.

- **F26-028.** A refutation must show that no source execution gives the target
  result. `allDoneB` enumerates the source choices, and the kernel evaluates it. For
  `c18_split` and `c19_branch` this needs 2^32 executions. The same wrong changes with
  narrow types are refuted, for example `c04_independent` and `c05_split`. So the
  required cases C18 and C19 have checked verdicts. A symbolic proof about all source
  executions is a new refutation method and not a correction of this one.
- **F26-029.** `c05_taken` and `c05_other` remove a branch, so the target has fewer
  blocks. `c06_hoisted` and `c06_use_hoisted` move a freeze out of a loop. The first
  two need a simulation in which the sides take different numbers of blocks. The other
  two need a relation that says that a register has a value. The composition supports
  neither, and it says so. The pairs stay in the test table `OPEN`, and the test fails
  if one gets a verdict.
- **F26-030.** `Program.Total` says that each source execution returns. It has no
  definition for a program with choices. `gmir diff --total` therefore stops with
  `nondeterministic-value`. The report does not use the partial theorem for a total
  request. [choices.md](choices.md#proof-rules) declares this scope.
- **F26-034.** The pin does not define bits 1 to 31 of a 32-bit carry.
  [multi-result.md](multi-result.md#limits) has the source lines. One of them makes the
  value a select between -1 and 0, and another reads only bit 0. A model with a fixed
  extension can thus give a wrong `PROVED`, and a model with free bits a wrong
  `REFUTED`. The status is `unmodeled-type`.
- **F26-060.** `libraryChecks` is the difference of a counter of the process before and
  after the replay. Two replays in parallel threads of one process thus count the checks
  of each other. Production has one caller, `gmir replay` in
  [cli.py](../../integration/cli.py), and it makes one replay in each process, so its
  number is exact. Several test classes replay in parallel threads, for example those of
  `test_entry_parity.py` and `test_legalizer.py`, and none of them reads the number.
  `GateTools.test_the_replay_counter_is_used_for_one_replay_at_a_time` fails if production
  gets another caller or if such a class reads it. No verdict depends on the number, and
  [refinement.md](refinement.md#library-audit) declares its scope.
