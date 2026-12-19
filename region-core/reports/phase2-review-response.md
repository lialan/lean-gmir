# Phase 2: response to the review of 2026-12-19

The review examined commit `9acc2c1`. This report lists each finding, the change
that answers it, the regression tests, and what stays open. Commits are on `main`.

## 2.1 A legacy result marked a new request as proved

**Change** (`638d634`, `65fec76`).

- The older whole-function path proves one statement: the default conclusion,
  forward, checked by the kernel. `Case.merge` lets it decide a row only when
  the command asked for that statement.
- With `--total` a legacy result does not decide the row. The row keeps the
  status of the region path and the reason `legacy-conclusion-mismatch`.
- With `--compiled` a legacy `PROVED` does not decide the row
  (`legacy-compiled-transport`).
- Each row has `basis`: `function-theorem`, `function-refutation`,
  `legacy-rewrite`, `regions` or null. The row keeps the legacy result apart in
  `legacy` (`status`, `conclusion`, `direction`, `decides`, `withheld`).
- `run.json` has `basis`, `conclusion` and `legacy` for each function. The
  totals have `basisCounts`.
- Strict replay of an output directory checks each claim of `run.json`:
  a decisive status needs a basis, the conclusion must be the one of the
  contract, a `function-theorem` claim must equal the replayed function result,
  and a `legacy-rewrite` claim is replayed. Replay builds the legacy rewrite
  again from the snapshots of the function, so a certificate and a rewrite of
  another function are refused.
- With `--total` a function counterexample now has the theorem
  `¬ Program.Total old new (DefinedOn inputs)` (`503cb0e`). The kernel checks
  that the entry state is admissible.

**Tests.** `tests/test_region_report.py` (7 tests, real `gmir diff` runs on
straight-line inputs that use both paths): missing semantics, valid kernel
proof, compiled mode, time limit, legacy `REFUTED` with `--total`, 14 forged
`run.json` files and the forged legacy pair. `tests/RegionTotal.lean`
(`RefuteTotal`).

**Open.** The legacy rewrite is built by Python from the snapshots. Replay
builds it again with the same code, so that code stays in the trusted base.

## 2.2 Automatic alignment (RD04) and feedback after a failed composition (RD06)

**Change.**

1. *Abstract search without hints* (`65fec76`).
   `region_core/discovery/autoalign.py` reads only the control flow of two
   abstract programs. It proposes `sync` (1:1), then `stop-2` (the smaller loop
   goes round two times for one round of the larger loop), then phased inner
   cuts, then `stop-3`. A proposal that the relation discoverer cannot close is
   a recoverable failure. Lean checks the found solution. Each round records its
   proposal, its failure and the digest of the fixed contract.
   The discoverer now refuses a relation when the old run of a sampled input
   returns and the alignment pairs no run with it. Before, a relation that held
   only for the input 0 was reported as found (Lean refused it).
2. *One-sided block order* (`ff047cc`). `GMIR/Relabel.lean` proves that a
   program with its blocks in another order returns the same observations. The
   composer finds the block map, the proof runs against the new side in the
   block order of the old side, and the kernel checks the map
   (`Composition/v1` revision 2, field `blockOrder`).
3. *Feedback from the composer* (`166e6a7`). When the composition of a plan
   fails, the batch asks the planner for a wider region (the composer names the
   context pairs) or for the next plan of the aligner. Only new local
   statements are proved. The bounds are `maxExpansions` and `maxAlignments`.
   The report row has `alignmentRounds`. When no round gives the theorem, the
   first plan and its local evidence come back.

**Tests.**

- `region-core/tests/test_autoalign.py` (12 tests). Plain and masked loop:
  `sync` fails, `stop-2` is found, Lean accepts (`CHECKED`). Negative cases:
  lost guard, missed event, proposal without the tail, proposal in which both
  sides wait, proposal that names a missing block, round budget with local
  evidence kept, Lean refuses a changed relation.
- `tests/test_region_compose.py::test_a_block_map_is_checked_by_lean`,
  `tests/test_region_discovery.py::test_RD02_one_sided_block_order_is_proved_with_a_checked_block_map`,
  `tests/RegionRelabel.lean` (4 refused block maps).
- `tests/test_region_realign.py` (3 tests).

**Open.**

- The automatic 1:1 to 2:1 search is complete for the abstract IR of `relfind`.
  The generic aligner (`region_core.alignment.align`) still raises
  `RegionError` on the abstract graphs of `test_phases.py`, and the real GMIR
  pair `rd04_unrolled` stays `UNSUPPORTED`. The review names the real pair as an
  extension.
- No natural input was found for which a later round of the composer feedback
  gives the theorem. The real case `inter` (a shared instruction between the
  members of a region on one side only) is retried and stays `REGIONS_PROVED`:
  the composer needs the two sides in one instruction order. The successful
  round is tested with a composer that refuses the first plan
  (`test_after_a_refused_plan_the_next_plan_gives_the_theorem`). The second
  plan, its local proofs, its theorem and the strict replay are real.
- Unequal step counts in real GMIR are not composed.

## 2.3 Relation records and the proof that was used

**Change** (`83a59e4`). A checked loop duty has an `evidence` record
(`RelationSet/v1` revision 5): its source (`composition.gamma`,
`composition.blocks`, `composition.kill`, `composition.termination` or
`composition.synchronous-steps`), the blocks, and a digest of that part of the
checked composition. A gap that the search met and the theorem closed moves
from `gaps` to `closedGaps`. With `--total` the progress duty points to the rank
certificate and `missing-rank` is a closed gap. Strict replay computes each
record again.

**Tests.** `tests/test_region_compose.py::test_each_loop_duty_names_the_evidence_that_resolves_it`:
both conclusions, seven forged records with all digests computed again, and a
function without the theorem (no evidence, `missing-rank` stays in `gaps`).

**Open.** The record names the part of the composition that the theorem used.
It does not name a separate Lean lemma for each duty: one theorem covers the
seven duties.

## 2.4 Incremental acceptance matrix

**Change** (`d2e07e6`, `12cdb0c`, `b43b9a0`, `1ba87a9`). Measured tables are in
`phase2-incremental.md`.

- *32 independent regions, 32 distinct statements*
  (`tests/test_region_incremental.py`). The test first checks the dependency
  structure from the evidence. Measured:

  | Run | Proof cache hits / misses | Local searches | Lean modules built / reused |
  |---|---|---|---|
  | Cold | 0 / 32 | 32 | 57 / 0 |
  | Unchanged | 32 / 0 | 0 | 1 / 56 |
  | One fragment replaced | 31 / 1 | 1 | 3 / 54 |

  The three built modules after the edit are the top module, the new local
  case and the one chunk that imports it. Strict replay accepts each output
  with both caches unreadable.
- *One upstream region with three consumers.* When the upstream mask changes on
  both sides, the row is `PROVED` with 1 new search and 3 of 14 modules built.
  The three consumers are **not** checked again. Their local statements have no
  input assumption, so the new value range of the upstream region does not
  change them. Only the top module checks the composition again. The review
  expected the consumers to be invalidated. The measured reuse is sound for
  this statement form, and the test asserts it. When the upstream region is
  wrong on the new side, the row is `REFUTED` and the report names the upstream
  region.
- *Stage times of the warm rerun* (100,009 instructions, chunk mode, median of
  3). Wall 63.0 s, of which parse 13.8 s, local proving 14.6 s (13.4 s to 13.8 s
  is the one library check, with 0 searches) and composition 17.3 s (3.3 s in
  the Lean function check). New stages `capture_ms`, `records_ms` and
  `evidence_ms` (1.4 s). 4.6 s has no stage: about 0.8 s inside `main` and
  about 3.8 s between the return of `main` and the end of the process. That
  last part was not measured further.
- *Forced success for the four chain lengths.* `test_region_alignment.py`
  class `FixedMachine` runs with `GMIR_FIXED_MACHINE=1` and requires `PROVED`
  for 29, 209, 10,009 and 100,009 instructions in both modes. One run under a
  load average of 4 to 10: all 8 rows `PROVED`. The longest chain needed
  219.4 s and 8,129 MB in single-file mode, and 123.3 s and 4,555 MB in chunk
  mode.

**Open.** No time or memory limit is asserted: the user sets the limit
(plan 4.2 item 5), and the times depend on the load of the machine. The
invalidation range when the chain length changes, the longest dependency path
and the time of each node are not measured.

## Section 3: six wrong versions of the real loop

`tests/test_region_loop_mutants.py` (`1a8e392`). Each mutant is a small text
edit of the real `after.mir`. Results, the same in the default mode and with
`--total`:

| Mutant | Row | Basis | Kernel input |
|---|---|---|---|
| A accumulator starts at 1 | `REFUTED` | `function-refutation` | n = 0 |
| B zero test inverted | `REFUTED` | `function-refutation` | n = 1 |
| C mask 15 changed to 14 | `REFUTED` | `function-refutation` | n = 1 |
| D PHI back edge uses the old value | `REFUTED` | `function-refutation` | n = 1 |
| E counter update adds 0 | `REGIONS_REFUTED` | `regions` | none |
| F exit reads the counter | `REFUTED` | `function-refutation` | n = 1 |

Mutant E does not stop. A run that reaches the step limit is not used as a
counterexample, and no proof of non-termination is made, so the row is open.
Strict replay accepts each output and gives the same function result.

## Section 4: public package alone

`region-core/scripts/isolated_core_build.py` copies only `RegionCore` and the
toolchain file to an empty directory, builds it, runs `leanchecker`, and runs
the five Lean test files that import only `RegionCore`. Record:
`phase2-isolated-core.md`. External Lake packages: none.
Test: `tests/test_region_isolated_core.py`.

## Not answered here

- Real assembly, EXEC semantics and general memory loops stay in the later
  phases, as the review says.
- The p95 time limits of Phase 3 are not measured.
- The review found no GitHub Actions run for the two commits. This repository
  has no workflow for these suites. The runs are local, and their logs are
  below `~/gmir/p2-logs/`.
