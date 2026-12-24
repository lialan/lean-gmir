# Phase 2.6 acceptance record

This is the entry page of Phase 2.6: the semantic foundation of the GMIR function
verdicts. It links each deliverable, and it has the regression, history and
performance results.

- No function claim of Phase 2.5 is lost: all 80 `PROVED` and 10 `REFUTED` functions
  of the corpus have the same verdict. There are 50 new function proofs.
- The gate of the Integration stage ran the 16 regression groups on the source of commit
  `71c34e5`: 300 jobs with 991 tests, no failure and no reused result. Four of the tests
  skipped themselves. The gate of the Release stage runs all of them again on the
  delivered source, because this stage changes the checker. The stage has a commit only
  if this gate passes.
- The eight P0 issues and the 77 acceptance cases have a [ledger](#deliverables) with
  their results. [deferred.md](deferred.md) has the 62 review findings: no finding is
  open for Phase 2.6, and one moved to Phase 2.7.
- 21 test modules, 11 single tests and one Lean file need another repository and were
  not run. The [list](#tests-that-were-not-run) has their names.
- The [open limits](#open-limits) are part of this record.

## Identity

| Item | Value |
| --- | --- |
| Baseline | `a704fd0c63369949e9a23ded543e273e39407c59`, the consolidated Phase 2.5 revision |
| Delivered change | `fa6ce1d6272fe07edb164d431e341ffcab2e110b` to the commit of the Release stage, which is the commit that has this text |
| Measured source | The delivered source. The runs were before the commit, so their records name its parent `71c34e50cb80d9248f8ef9e37d15adff5c554bba`, the commit of the Integration stage, with the mark `-dirty` |
| Checker digest | `02edd1bd9a2ce10ab0ad96eba15bad32bf857bbc379bb7bfa922884a6fb6baaa`. Each manifest of the corpus run and of the workloads has it, and the delivered source has it |
| Release stage | Changes one rule of the checker: a local statement refuses a `G_IMPLICIT_DEF` that several `G_FREEZE` read ([choices.md](choices.md#local-statements)). `frozen.py` has the rule, and a comment in `Freeze.lean` names it. The other changes are documents, `report.py`, one example and tests |
| LLVM model pin | `37a1706d0eac1774701a0a44d9fb4fa542f56fde` |
| Lean | `leanprover/lean4:v4.37.0`, no packages |
| Corpus | The 81 pairs of Phase 2.5 with 771 functions. `report.py` stops if an input hash, a triple or a data layout differs between the two runs |

The packages have these commits:

| Package | Commits |
| --- | --- |
| Phase 2.5, the consolidated pipeline | `3b47eca`, `035fb00`, `feabda2`, `a704fd0` |
| A | `10df00d`, `9f63b3e` |
| B | `7fb0104`, `0eccce6`, `8c976fb`, `1ce62bf` |
| C | `547bd3d`, `83dcaa6` |
| D | `4858ba1`, `2cb1a30` |
| Integration, and the corrections of the review findings | `71c34e5` |

## Deliverables

| Deliverable (spec section 15) | Place |
| --- | --- |
| Semantic specification and refinement contract | [refinement.md](refinement.md), then one document for each issue in the next table |
| Formal correctness properties | [refinement.md](refinement.md#theorems) |
| Semantic sources and assumptions | The column "Sources" of the next table |
| Consolidation of implementations | [Below](#one-meaning-for-each-operation) |
| Opcode coverage inventory | [coverage.json](coverage.json), checked by [test_coverage.py](../../tests/test_coverage.py) |
| Acceptance ledgers | [A01 to A10](refinement.md#cases-through-the-commands), [B01 to B28](package-b.md), [C01 to C19](choices.md#acceptance-cases), [D01 to D20](package-d.md) |
| Regression report | [Below](#regression-matrix) |
| Historical verdicts | [Below](#historical-verdicts), [verdict-changes.csv](verdict-changes.csv) |
| Performance | [Below](#performance) |
| Limits | [Below](#open-limits), and the section "Limits" of each document |
| Commands | [Below](#commands) |
| Review findings | [deferred.md](deferred.md) |

| Issue | Meaning | Sources and ambiguities | Limits |
| --- | --- | --- | --- |
| C02 refinement | [refinement.md](refinement.md#definition) | [LLVM sources](refinement.md#llvm-sources) | [Open](refinement.md#open-for-later-packages) |
| I01 flags | [flags.md](flags.md#model) | [LLVM source](flags.md#llvm-source) | [Limits](flags.md#limits) |
| I02 shifts | [shifts.md](shifts.md#model) | [LLVM source](shifts.md#llvm-source) | [Limits](shifts.md#limits) |
| I04 divisions | [divisions.md](divisions.md#classification) | [LLVM source](divisions.md#llvm-source) | [Limits](divisions.md#limits) |
| B01 control flow | [control.md](control.md#model) | [LLVM source](control.md#llvm-source) | [Limits](control.md#limits) |
| C01 choices | [choices.md](choices.md#model) | [Sources](choices.md#sources) | [Proof rules](choices.md#proof-rules) |
| M01 two results | [multi-result.md](multi-result.md#values) | [LLVM source](multi-result.md#llvm-source) | [Limits](multi-result.md#limits) |
| M02 bit fields | [bit-composition.md](bit-composition.md#values) | [LLVM source](bit-composition.md#llvm-source) | [Limits](bit-composition.md#limits) |

Each document names its independent check: a reference in Python that shares no code
with the pipeline, exhaustive widths where that is possible, and the comparison with
the Lean evaluator.

## One meaning for each operation

| Layer | Place | Authority |
| --- | --- | --- |
| Meaning | `Expr` and `Program` in `GMIR/`, and `ChoiceProgram` for functions with a free choice | The kernel evaluates it. Each function theorem and each refutation is about it |
| Import | `region_graph.py` with the declarations of `integration/families/` | Reads the snapshot. An operation without a family is `unmodeled-opcode` |
| Rendering | `region_program.py`, `region_choice.py` | Writes the Lean term. Lean prints the program back, and strict replay renders it again |
| Search | `region_semantics.py`, `proof.py` | Untrusted. It proposes proofs and counterexamples only |

`ChoiceProgram` is not a second meaning: a program without a choice site is a
`Program`, and `region_program.programs` selects the model by the sites. A
deterministic function thus has no cost from choices. A local statement with a
`G_FREEZE` uses `Freeze.Valid`, and it is refused if the two models can differ
([choices.md](choices.md#local-statements)).

Each command gives its functions to `regions.Batch`, so a new operation needs one Lean
meaning, one table entry and one rendering, and no change for a command. An error in
the untrusted search can hide a result, but it cannot make a verdict.

The consolidation in each package is in
[refinement.md](refinement.md#dependencies-and-reuse),
[flags.md](flags.md#production), [choices.md](choices.md#production),
[multi-result.md](multi-result.md#one-evaluation) and
[bit-composition.md](bit-composition.md#proofs). The call graph of
[Phase 2.5](../phase25/architecture.md) is unchanged. No retired path is back.

### Entry points

[test_entry_parity.py](../../tests/test_entry_parity.py) gives 13 pairs to each
command, and [test_legalizer.py](../../tests/test_legalizer.py) runs the real
legalizer of AMDGPU.

| Commands | What is equal | Result |
| --- | --- | --- |
| `diff`, `diff --forward`, `offline` | Semantic key, verdict, basis, theorem, contract and regional statements | Equal for all 13 pairs |
| `pass`, `diff`, `offline` with the output of a real combiner pass | The same fields | Equal for each changed function |
| `verify --pr`, `verify FILE` and the slice reader | Semantic key and verdict of the local statement, and the function verdict | Equal for 9 pairs |
| All commands above, 8 outputs | Strict replay of each output, and the verdicts of its claims | Accepted |

The comparison of the theorem includes the programs, and for a `REFUTED` pair it reads
`refutation.json`.

The local path has no verdict for the other 4 pairs: its text reader has no
`G_FREEZE` together with arithmetic and no merge on AMDGPU, and for one pair the search
has no proof. There is
no contradiction, and no option selects another meaning.

## Regression matrix

[matrix.py](../../tests/matrix.py) puts each test of the repository into exactly one
group. The commands for the groups 13 and 16 are [below](#commands).

| Group | Subject | Where | Tests that ran in the gate of Integration |
| --- | --- | --- | --- |
| 1 | Lean builds and proof audits | `lake build`, `leanchecker` on all three libraries, 14 Lean files, `tests/TrustProbe.lean`, `integration/reflection.sh`, the audits | 59 |
| 2 | Verification pipeline | `test_cli.py` (complete), `test_pipeline.py`, `test_regions.py` and others | 436 |
| 3 | Region composition | `test_region_compose.py`, `test_region_repairs.py`, `test_region_choice.py` | 52 |
| 4 | Semantic alignment | `test_region_alignment.py`, `test_region_realign.py`, `test_autoalign.py` | 30, and 1 skipped |
| 5 | Relation discovery | `test_region_discovery.py`, `test_relfind.py` | 38, and 3 skipped |
| 6 | CFG and PHI | `test_cfg.py`, `test_dominance.py`, `test_control.py` | 14 |
| 7 | Real `count_mask` loop | `test_region_baseline.py` and the tests of this loop in other files | 19 |
| 8 | Loop mutations | `test_region_loop_mutants.py`, `test_region_mutants.py` | 8 |
| 9 | Incremental verification | `test_region_incremental.py`, `test_region_chunks.py` | 8 |
| 10 | Strict replay and tampering | `test_region_replay.py`, `test_region_hardening.py`, `test_forgery.py`, `test_hardening.py` | 70 |
| 11 | Isolated RegionCore | `test_region_isolated_core.py`, `test_region_core_exe.py` and the suite of `region-core` | 37 |
| 12 | P0 acceptance cases | The tests of the packages A to D, the parity test and the findings test | 188 |
| 13 | AMDGPU corpus | `measure.py corpus` with a strict replay of each output | 81 pairs and 81 replays |
| 14 | Integer legalizer | `test_legalizer.py`: 25 functions on `gfx900` and `gfx1250` | 2 |
| 15 | Other targets | The tests for AArch64, MIPS and RISC-V, and `test_live_pr.py` | 26 |
| 16 | Long chains | `test_region_alignment.FixedMachine`: 29, 209, 10,009 and 100,009 instructions, in two modes. `measure.py perf --only large`: 512 instructions, cold and warm | 8 chain rows, and 4 commands of `measure.py` |

The gate prints the number of jobs, tests and skipped tests of each group, and the
name of each skipped test. It fails if a group fails, if a claim of the baseline is
lost or if a strict replay fails. For 10 of the 81 corpus pairs each function is
`UNSUPPORTED`, so the output has no region evidence and strict replay refuses it with
that reason. `report.py` counts these outputs separately. It accepts this only if the
report has no claim and no manifest of the output has a contract. If a fixture has no
run, no report or no replay record, the comparison fails.

The gate starts at most 16 jobs at the same time. A job is one ordinary test group, one
command of a group that starts several commands, or one command of the corpus. Each one
holds a slot of [slots.py](../../tests/slots.py). `Schedule` in
[test_phase26_fixes.py](../../tests/test_phase26_fixes.py) runs the parallel parts of the
gate with the real tools and counts the jobs.

The numbers in the table are from the gate of the Integration stage on `71c34e5`. Its
log is `.build/phase26/Integration.gate.log` (SHA-256
`83ad7cf13fd3c9472b84c7cab5cda6d6f33b0a7f84221d6d64da8cee401c1d10`). The Release stage
adds four tests to group 12. Its gate runs the same groups on the delivered source, then
builds a clean export and replays the recorded evidence. Its log is
`.build/phase26/Release.gate.log`, and the log of each job is below
`.build/phase26/Integration-gate/` and `.build/phase26/Release-gate/`. These files are
not in the repository.

The legalizer functions have these results on both processors: 9 `PROVED`, 7
unchanged, and 9 without a verdict. Eight of the last ones are operations on `i8`.
The legalizer extends their operands with `G_ANYEXT` and masks the result, and the
search has no proof for arithmetic between the free bits and the mask.

### Tests that were not run

`tests/matrix.py` names them in `CONSUMER`. They need the checkout `.consumer` of
`gisel-egraph-synth`, or the compiler plugin that is made from it. Its setup makes
another Git repository, which this stage must not do. They were also not run for
Phase 2.5. They test the rule synthesizer and not the function verdicts.
`bash integration/check.sh` runs them after `bash integration/setup.sh`.

- 21 modules: `test_borrow`, `test_choices`, `test_choice_windows`, `test_dominance`,
  `test_fact_implication`, `test_inventory`, `test_joint`, `test_joint_check`,
  `test_mibench`, `test_oracle_boundary`, `test_ordinary`, `test_ordinary_check`,
  `test_predicates`, `test_readback`, `test_recipes`, `test_results`,
  `test_roundtrips`, `test_setup`, `test_siblings`, `test_synthesis`, `test_vectors`.
- 11 tests in `test_discovery`, `test_logic_audit`, `test_pilot` and `test_recheck`.
- `tests/Veir.lean`, which needs the VeIR checkout of `bash integration/veir.sh`.

Three tests of `test_region_discovery.py` always skip themselves: RD03, RD04 and RD05.
They need values for each lane, another plan for loops and a memory model, which the
pipeline does not have. This is the same in Phase 2.5. Each other test that a variable
or a tool switches on runs in the gate.

## Historical verdicts

Both runs use [measure.py](measure.py) and the same 81 pairs. The old run is a clean
build of `a704fd0`.

| Metric | Phase 2.5 | Phase 2.6 |
| --- | --- | --- |
| Total functions discovered | 771 | 771 |
| Functions with GMIR changes | 580 | 580 |
| Function-level `PROVED` | 80 | 130 |
| Function-level `REFUTED` | 10 | 10 |
| Local-only results | 9 | 10 |
| `UNKNOWN` | 13 | 12 |
| `UNSUPPORTED` | 468 | 418 |
| `UNSUPPORTED`: capture failures | 2 | 0 |
| `UNSUPPORTED`: semantic modeling failures | 466 | 418 |
| Proof search failures (`UNKNOWN` and `REGIONS_PROVED`) | 13 | 13 |
| Strict replays that failed | not run | 0 |
| Strict replays that accepted the output | not run | 71 |
| Outputs without a claim and without evidence to replay | not run | 10 |
| Verdicts that need an investigation | | 0 |

[verdict-changes.csv](verdict-changes.csv) has one row for each function with another
verdict or reason. The changes have these classes:

| Class (spec section 11) | Functions | Explanation |
| --- | --- | --- |
| New coverage, not a class of the specification: no claim in the old run | 54 | 50 functions get a proof, 1 gets a regional result and 3 change from `UNSUPPORTED` to `UNKNOWN` |
| Corrected semantic model | 0 | |
| Previously hidden unsupported behavior | 2 | `test_f32_sub_mul` in `combine-fma-unmerge-values`: `unmodeled-opcode` became `register-overlap`. `test_unmerge_values` in `regbankcombiner-ignore-copies-crash`: `unmodeled-multi-result` became `unowned-node` |
| Corrected proof acceptance | 0 | |
| Newly discovered compiler issue | 0 | |
| Implementation regression | 0 | |
| Unresolved investigation | 0 | |

The other 13 rows of the file are `UNSUPPORTED` in both runs with a more exact reason. No
function changed from `PROVED` or `REFUTED` to another verdict.

### Claims that Phase 2.5 gave up

[migration.csv](../phase25/migration.csv) lists 66 claims that only the retired path
had. Their present state:

| Lost claim | Now | Functions |
| --- | --- | --- |
| Function proof (49) | `PROVED` as a function theorem | 20 |
| | `unmodeled-opcode`, floating point and vectors | 16 |
| | `register-alias`: a function reads and returns two views of one register | 7 |
| | `unmodeled-type`, vectors | 5 |
| | `REGIONS_PROVED` | 1 |
| Counterexample (2) | `unmodeled-opcode`, `unmodeled-target-opcode` | 2 |
| Slice proof (15) | `REGIONS_REFUTED`: an extending load has a free result in the local statement | 9 |
| | `UNSUPPORTED`: memory, choices or no observed output | 6 |

The present regional refutations say nothing about the function, so they are no
evidence of a compiler issue. No row is a contradiction of two function claims.

### Open items of Phase 2.5

The [record of Phase 2.5](../phase25/acceptance.md#open-items) left nine items. Their
present state:

| Item | State | Evidence |
| --- | --- | --- |
| 1 Committed source | Closed | The gate ran the complete matrix, the corpus and the isolated RegionCore build on the source of `71c34e5`, and the Release gate runs them on the delivered source |
| 2 Lost claims (U04) | Open for the owner | [The table above](#claims-that-phase-25-gave-up): 20 of the 49 function proofs are back. No record has a personal approval of the other losses |
| 3 Requests of more commands (U02) | Closed, except for the keys of `review` | [Entry points](#entry-points) compares 13 pairs, the output of a real pass and live requests. `review` gives its pairs to the same batch and gets function theorems (`test_report` in `test_gisel.py`), but no test compares its semantic keys |
| 4 Tampering and `--strict-ci` (U05, U07, U09) | Partly open | Strict replay accepts the 8 outputs of [entry points](#entry-points). The tests forge the evidence of `diff` and `offline`. All commands write one format, and one function reads it. No test forges the output of `pass`, `review` or a live request, or runs `--strict-ci` with them |
| 5 All tests of `test_cli.py` | Closed | Group 2 runs the complete module |
| 6 RD03, RD04, RD05 (U06) | Open | They need a memory model, values for each lane and another plan for loops |
| 7 Reachability from each command (U10) | Partly open | `test_entry_points` in `test_pipeline.py` checks the route of each command in the source, and that only four files start a proof search. It is not an exhaustive check |
| 8 Timing on a quiet host (U11) | Partly open | Three runs for each workload and the CPU times, but the host was not quiet |
| 9 Two invalid example files | Explained | `narrow-shl-nsw.mir` and `value-tracking.mir` are inputs of `review` and `analyze`, and not of `verify` ([reference.md](../reference.md)) |

None of the open items describes a wrong verdict. They are missing evidence, declared
limits or a decision of the owner.

## Performance

[measure.py](measure.py) ran each workload with both trees. The runs of Phase 2.6 are from
the final checker, and strict replay with this checker accepts the evidence of each
workload. They are later than the runs of Phase 2.5. The host has 32 cores and also ran
other jobs: the load was between 34 and 93 for Phase 2.5 and between 25 and 51 for Phase
2.6. So the wall times are not exact, and the CPU times are the better comparison. The
wall time is the best of the runs, and the CPU time is the median. A ratio is given only
for equal results. The peak is the largest process and not a sum.

| Workload | Runs | Wall 2.5, s | Wall 2.6, s | Ratio | CPU 2.5, s | CPU 2.6, s | Ratio | Peak 2.5, MB | Peak 2.6, MB | Result 2.5 | Result 2.6 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Small straight-line rewrite | 3 | 75.8 | 58.16 | 0.77 | 125.85 | 126.5 | 1.01 | 4967 | 4279 | PROVED | PROVED |
| Arithmetic with flags | 3 | 50.28 | 49.48 | - | 117.2 | 128.81 | - | 4370 | 4433 | REGIONS_PROVED | PROVED |
| Nondeterministic choices | 3 | 54.71 | 101.51 | - | 123.11 | 252.37 | - | 4810 | 4337 | UNSUPPORTED | PROVED |
| Two results | 3 | 0.22 | 50.42 | - | 0.18 | 132.64 | - | 95 | 4489 | UNSUPPORTED | PROVED |
| Bit fields | 3 | 0.22 | 60.98 | - | 0.16 | 133.16 | - | 95 | 4255 | UNSUPPORTED | PROVED |
| Several basic blocks | 3 | 39.42 | 47.8 | 1.21 | 110.42 | 125.56 | 1.14 | 4822 | 4358 | PROVED | PROVED |
| Loop (`count_mask`) | 3 | 38.11 | 55.22 | 1.45 | 109.75 | 128.04 | 1.17 | 4680 | 4628 | PROVED | PROVED |
| Large deterministic program, 512 instructions | 3 | 107.67 | 97.11 | 0.90 | 223.75 | 246.31 | 1.10 | 4503 | 4327 | PROVED | PROVED |
| Incremental, empty cache | 1 | 85.94 | 60.46 | 0.70 | 219.21 | 234.66 | 1.07 | 4301 | 4157 | PROVED | PROVED |
| Incremental, warm cache | 3 | 29.16 | 24.19 | 0.83 | 60.43 | 64.67 | 1.07 | 4274 | 4358 | PROVED | PROVED |
| Strict replay: small straight-line rewrite | 1 | 34.78 | 27.71 | 0.80 | 57.18 | 60.89 | 1.06 | 4361 | 4343 | ACCEPTED | ACCEPTED |
| Strict replay: arithmetic with flags | 1 | 21.97 | 31.36 | - | 54.94 | 64.82 | - | 4449 | 4252 | ACCEPTED | ACCEPTED |
| Strict replay: nondeterministic choices | 1 | 27.97 | 28.44 | - | 57.65 | 65.33 | - | 4874 | 4123 | ACCEPTED | ACCEPTED |
| Strict replay: two results | 1 | 0.22 | 27.92 | - | 0.16 | 69.7 | - | 95 | 4076 | ACCEPTED | ACCEPTED |
| Strict replay: bit fields | 1 | 0.21 | 34.17 | - | 0.15 | 67.2 | - | 95 | 4482 | ACCEPTED | ACCEPTED |
| Strict replay: several basic blocks | 1 | 19.62 | 29.07 | 1.48 | 56.7 | 62.51 | 1.10 | 4252 | 4115 | ACCEPTED | ACCEPTED |
| Strict replay: loop (`count_mask`) | 1 | 23.03 | 26.05 | 1.13 | 57.53 | 61.74 | 1.07 | 4293 | 4070 | ACCEPTED | ACCEPTED |
| Strict replay: large deterministic program, 512 instructions | 1 | 89.66 | 63.92 | 0.71 | 167.47 | 183.85 | 1.10 | 4337 | 4077 | ACCEPTED | ACCEPTED |

- **Deterministic programs have no cost from choices.** Their CPU time is between
  1 % and 17 % higher. Most of it is the check of the library, which each command runs once and
  which has more theorems now: a strict replay of the small workload is this check and
  little more. It needs 57 s and then 61 s of CPU time.
- **The flags workload** had no function proof in Phase 2.5, so it also does more work.
- **Choices, two results and bit fields** had no function verdict before. For the last
  two, Phase 2.5 stopped at the import. There is thus no regression to measure, and the
  new times are the reference.
- **Corpus.** The sum of the CPU times of the 81 commands is 3,977 s and then 5,192 s. The
  second run had two Lean threads for each process and the first one the default of four, so
  the two sums are not exactly comparable. With four threads, the checker of `71c34e5` needed
  6,307 s for the same results. The
  number of Lean processes grows from 150 to 228, because more functions get to the
  proof search, and 91 instead of 61 commands or rounds check the library.
- **Two material regressions.** The first one is in the next table. For the second one,
  `combine-shift-imm-chain-shlsat` needs 438 s instead of
  55 s, but only 105 s instead of 131 s of CPU time. Phase 2.5 rejected `sshlsat_i64` and
  `ushlsat_i64` at the import. Now they have a model, and their 64-bit
  high products use the Lean limit of 90 s four times. Both stay
  `UNKNOWN`. The limit bounds this cost, and no result of the file is lost.

Long chains, `test_region_alignment.FixedMachine`, one run of each tree. All rows are
`PROVED`. This table and the next one are from the source of `71c34e5`. The change of the
Release stage is only in the reader of local freeze statements, which these runs do not
use. The gate runs the chains again:

| Instructions | Mode | Lean 2.5, s | Lean 2.6, s | CPU 2.5, s | CPU 2.6, s | Peak 2.5, GB | Peak 2.6, GB |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 29 | single | 1.0 | 1.6 | 104.1 | 126.9 | 4.5 | 4.5 |
| 29 | chunks | 2.8 | 6.0 | 110.0 | 130.7 | 4.5 | 4.5 |
| 209 | single | 1.2 | 2.3 | 106.7 | 129.9 | 4.5 | 4.3 |
| 209 | chunks | 2.7 | 3.8 | 107.8 | 123.7 | 4.4 | 4.4 |
| 10,009 | single | 20.3 | 34.3 | 140.7 | 169.2 | 4.4 | 6.0 |
| 10,009 | chunks | 14.3 | 22.2 | 145.5 | 165.1 | 4.7 | 5.4 |
| 100,009 | single | 170.0 | 313.8 | 405.6 | 566.6 | 8.1 | 49.6 |
| 100,009 | chunks | 64.6 | 173.9 | 456.3 | 602.0 | 4.5 | 43.5 |

Phase 2.5 trusted Python for the register numbers of the target. Now the kernel
checks them ([refinement.md](refinement.md#one-proposition-for-each-pair)), and this is the
additional cost. Its first version was quadratic: with 100,009 instructions both modes
passed the limit of 600 s, so this stage replaced the table. The remaining cost is
linear in time and in memory. The memory is the cost of one kernel check of all
instructions (`readsOK`). A division of this check into one theorem for each chunk
would remove most of it. The user moved this work to Phase 2.7, stage D (F26-058 in
[deferred.md](deferred.md)). It changes no verdict.

Functions with many blocks, [diamonds.py](diamonds.py), one Lean check of the function
theorem. The time is the smaller CPU time of two runs. The load was between 33 and 44:

| Diamonds | Blocks | CPU 2.5, s | CPU 2.6, s | Ratio |
| --- | --- | --- | --- | --- |
| 25 | 76 | 8.7 | 8.7 | 1.00 |
| 50 | 151 | 16.4 | 18.2 | 1.11 |
| 100 | 301 | 35.4 | 41.9 | 1.18 |
| 200 | 601 | 87.3 | 118.6 | 1.36 |

From 50 to 100 diamonds the cost grows by 2.2 in Phase 2.5 and by 2.3 in Phase 2.6.
`test_a_hundred_diamonds_scale_linearly` permits 3. It compares CPU times now: the wall
time of the busy gate host gave 3.2 for the same proofs. From 100 to 200 diamonds the cost
grows by 2.5 and by 2.8, so neither version is linear in the number of blocks. In Phase
2.6 the largest single addition is the kernel check of the register numbers (theorem
`top`): the Lean profiler gives 6 s for 100 diamonds and 26 s for 200.

## Open limits

- **Functions with hundreds of blocks.** The [table](#performance) shows that the cost of
  the function theorem grows faster than the number of blocks. This changes no verdict
  below the time limit of 600 s.
- **Memory of very long functions.** The proof of 100,009 instructions needs the memory
  that the [table](#performance) shows. Phase 2.7, stage D, [removed](../phase27/acceptance.md#long-functions)
  this limit and the previous one.
- **Memory, floating point, vectors and most target instructions** have no function
  model. These are non-goals of this phase (spec section 14). `no observable output`
  (167 functions) and `unmodeled-opcode` (170) are the most frequent reasons in the
  corpus.
- **Free bits below arithmetic.** An operation on `i8` that the legalizer widens has
  no proof if arithmetic is between the extension and the mask.
- **Overlapping registers.** A function that reads or returns two views of one
  register has no verdict (`register-alias`, `register-overlap`). Since Phase 2.8, a function
  that reads one view before the first write and returns another view is an exception
  ([loads.md](../phase28/loads.md#two-names-of-one-register)).
- **Control flow.** The two sides need the same number of blocks, except for blocks
  without instructions that the alignment removes.
- **Wide free choices.** A refutation enumerates the open choice bits of the source.
- **`--total`** has no verdict for a function with a choice.
- **`undef` that several places read.** The pin does not say if they read one value.
  The pipeline makes no claim for such functions.
- **32-bit carries** have no model, because the pin does not define their upper bits.
- **Silent divergence** is defined in this contract. A refutation that needs this
  assumption says so in its evidence.
- The GMIR documents of LLVM define no refinement. The rules come from LLVM IR, as
  [refinement.md](refinement.md#llvm-sources) explains.

## Commands

```sh
lake build
lake env leanchecker GMIR RegionCore AMDGCN

# The groups 1 to 12, 14 and 15. LLC is an llc with the AMDGPU target. Without GMIR_LLC,
# GMIR_LONG and llvm-tblgen on PATH, some tests skip themselves.
export LLC=<llc> GMIR_LLC=<llc> GMIR_LONG=1 PYTHONPATH=tests:region-core/tests
python3 -B -S tests/matrix.py jobs > .build/matrix.jobs
python3 -B -S tests/run_groups.py .build/matrix.jobs --logs .build/matrix --jobs 12 --serial='-heavy$'
python3 -B -S tests/matrix.py report .build/matrix
# Two more checks of group 1.
bash integration/reflection.sh
lake env lean tests/TrustProbe.lean

# Group 13. The corpus has one directory for each before.mir and after.mir pair.
# <baseline> is a build of a704fd0 in another directory.
python3 docs/phase26/measure.py corpus <baseline> <corpus> .build/corpus-old
python3 docs/phase26/measure.py corpus . <corpus> .build/corpus-new --replay
python3 docs/phase26/report.py corpus .build/corpus-old .build/corpus-new --check --csv .build/changes.csv

# Group 16.
GMIR_FIXED_MACHINE=1 GMIR_BENCH_OUT=.build/chains.json python3 -B -S -m unittest test_region_alignment.FixedMachine
python3 docs/phase26/measure.py perf . .build/chain --only large

# Performance.
python3 docs/phase26/measure.py perf <baseline> .build/perf-old
python3 docs/phase26/measure.py perf . .build/perf-new
python3 docs/phase26/report.py perf .build/perf-old .build/perf-new
python3 docs/phase26/diamonds.py <baseline> 25 50 100 200
python3 docs/phase26/diamonds.py . 25 50 100 200

# Replay of the evidence of any command.
.lake/build/bin/gmir replay --evidence <output> --strict
```

The raw evidence of the runs in this record is in `.build/phase26/matrix/` of the
stage checkout: `base-corpus`, `perf/old` and `ab-old` (the slow fixture) from Phase 2.5,
`head-corpus-3`, `perf-final` and `ab-final` from the final checker, `chains-old.json` and
`chains-new.json`. The directories `head-corpus-1`, `head-corpus-2`, `perf-final-c289`,
`ab-final-c289`, `perf/new` and `ab-new` are from earlier checkers. Strict replay refuses their evidence, and this record does not use them. Each output directory has the
snapshots, the certificates and the timing record.
