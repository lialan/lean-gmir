# Phase 2 acceptance ledger (rows S01–S25 and RD01–RD08)

This file maps each acceptance row of `~/gmir/02-region-simulation.md` (sections 3.9 and 8) to the record that replays it.
Each row has one of four states:

- **met**: the row has a test or a report that replays it, and the test passes.
- **met, abstract**: the row is proved for abstract machines in Lean, and the GMIR pipeline does not use that shape.
- **partial**: a part of the row has a record. The missing part is named.
- **open**: no record.

Commands are in the last section. The run of 2026-12-19 is in `~/gmir/p2-logs/final3/summary.txt`.

## Trust boundary

- A function row is `PROVED` only if the Lean kernel checked `GMIR.Program.Refines old new` or `GMIR.Program.Total old new (DefinedOn inputs)`. The theorem depends on `propext`, `Classical.choice` and `Quot.sound` only.
- A function row is `REFUTED` at function level only if the kernel checked `¬ GMIR.Program.Refines old new` from one concrete entry state.
- Trusted Python: the MIR reader, the capture, the graph projection, `integration/region_program.py` (it renders the two programs and the theorem statement), and strict replay. Lean prints both programs again and replay compares them with the graphs.
- Not trusted: alignment, relation discovery, the composer (`region_compose.py`), the rank proposal (`region_rank.py`), `relfind.py`. A wrong proposal fails in Lean.
- `--compiled` uses `native_decide`. Its rows never become `PROVED`.

## Rows S01–S25

| Row | State | Record |
|---|---|---|
| S01 | met | `tests/RegionComposition.lean` A, B (chain, diamond, one-sided steps); `tests/RegionLoop.lean` a; `tests/test_region_compose.py::test_straight_line_branch_and_loop_are_proved`. Each pipeline theorem is in `function.json` and `proof-plan.json`. |
| S02 | met | The 100,009-instruction chain is `PROVED` by the kernel in the default mode (`GMIR_LONG=1`, `test_region_alignment.py::test_long_inputs`). Incremental mode: `GMIR_CHUNK_CACHE` (`integration/region_chunks.py`) builds the same theorem as `.olean` modules with a content-addressed cache; the top module and the axiom audit run every time; strict replay never reads the cache. `tests/test_region_chunks.py` (6 tests): repeat run, unchanged prefix, 1 of 32 regions changed, tampered or wrong cache, replay without the cache, `--compiled`. Four times on the 100,009-instruction chain, wall seconds warm median, chunk mode against single file (`phase2-incremental.md`): first proof 104 / 183, repeat 59 / 183, after an edit 69 / 183, strict replay 175 / 175. Peak RSS 4.4 GB against 7.7 GB (replay 7.8 GB). The time limit of section 4.2 item 5 is for the owner to set. |
| S03 | met | `tests/RegionComposition.lean` D; `tests/test_region_compose.py::test_the_composer_is_not_trusted`; `tests/test_region_lean_binding.py`. |
| S04 | met | `count_mask` from real dumps: default theorem and `--total` theorem, both with strict replay. `test_region_compose.py::test_the_total_conclusion_needs_old_side_termination`, `test_region_discovery.py::test_RD02_*`, `tests/RegionTotal.lean` (zero iterations and three iterations). The invariant and the counter are found by the pipeline. |
| S05 | met, abstract | `tests/RegionLoop.lean` b (fused 2-to-1), c (Phase 1 handwritten shape), d (lost tail refuted). In the GMIR pipeline a 2-to-1 pair stays below `PROVED` (`test_RD04_two_to_one_unrolled_loop_is_not_a_function_proof`): the composer needs the same block count on both sides. `irreducible-loop` is reported by Phase 1 (`tests/test_regions.py`). |
| S06 | met | `tests/test_region_replay.py` (16 tests), `tests/test_region_mutants.py`, `test_region_compose.py::test_a_certificate_of_another_region_is_rejected`, `::test_replay_rejects_a_forged_function_proof`. |
| S07 | met | `docs/google-reuse.md` (small task 2.0, run on 2026-12-19): upstream snapshot `d0650dd` cloned, toolchain 4.36.0, import closure of `V4RelBridge.lean` (396 files), a cut-down copy of the loop rule compiled under 4.37.0, and the same `count_mask` statement proved in two decompositions (`tests/RegionLoop.lean` test a; `docs/google-reuse/CountMaskB.lean`) with time, memory and axioms. Decision: no upstream code, the loop rule is a design reference. `phase2-reuse-decision.md` has the layer table. `RegionCore` imports no `GMIR` module; `lake-manifest.json` has no package. Not done: a build on 4.36.0, a licence review. |
| S08 | met | `region-core/scripts/handover.py` builds the package: schemas, `RegionCore` sources, entry theorems, two adapters on `RegionCore.returns_of_lockstep` (GMIR programs, the two-slot machine of `tests/RegionMutableSlots.lean`), and five evidence bundles with exact conclusions (`PROVED` default, `PROVED` total, kernel `REFUTED`, regions only, forged and rejected). Each bundle is replayed from the package. One run: `phase2-handover.md`. |
| S09 | met, abstract | `tests/RegionRelation.lean` "Decrement against increment"; `region-core/tests/test_relfind.py` RD02 (n=1 counterexample, renamed slots). |
| S10 | met, abstract | `tests/RegionRelation.lean` "A cached slot with a fallback re-read"; `tests/RegionDiscoveryGiven.lean` RD05 (20 against 10). GMIR has no memory model, so the pipeline does not see this shape. |
| S11 | met | One cut-point theorem serves two state representations (`GMIR.Program` and the abstract machines). Replay rejects a changed profile, conclusion or observation (`test_region_replay.py::test_complete_reseal`, `::test_contract_and_coverage`) and a changed progress commitment (`::test_progress_commitment`: a forged and resealed arc where one side stands still). |
| S12 | met | `lake build RegionCore`, `lake env leanchecker RegionCore`; `RegionCore` does not import `GMIR`. |
| S13 | met | `tests/RegionMutableSlots.lean` (decrement before the accumulation, same slot at entry and exit, sequential PHI update), `tests/RegionLoop.lean` d. |
| S14 | met, abstract | `tests/RegionMutableSlots.lean` B03, B05/B06, B08. `tests/RegionGaps.lean`: B07 (the covered part is proved, the cut obligation is refuted for every rank, the wrong program is refuted), a wrong nondeterministic branch (`nd_wrong_rejected`, `nd_no_cutObligation`), and the wrong B08 variant. Limit: `RegionCore` has no syntactic coverage predicate, so an uncovered path that is correct is not rejected by a Lean statement; the Phase 1 coverage check does that (`coverage.status`). |
| S15 | met | RD01–RD08: see below. The package of S08 holds `RegionCore`, the GMIR adapter, a version manifest and a B01–B08 table; `tests/RegionGaps.lean` has that table with a positive and a negative Lean record for each of B01–B08. Alignment and discovery are separate Python modules (`region_core/alignment`, `region_core/discovery`), listed by digest. Build without hardware: the repository has the executable `gmir-core` (`MainCore.lean`, worker in `GMIR/Worker.lean`) with no `AMDGCN` import; `tests/test_region_core_exe.py` proves and replays `count_mask` with it. `region-core/scripts/no_hardware_build.py` (report `phase2-no-hardware.md`) copies the tree, deletes `AMDGCN.lean`, `Main.lean` and 29 GMIR modules (12 target modules, 17 experiments) and changes no other source line; the copy builds in 37 s and gets `PROVED` with strict replay for `count_mask` (default and `--total`) and a kernel `REFUTED`. |
| S16 | met | `tests/test_region_lean_binding.py`: no Python binding check runs. Lean rejects F1, F2, F3, F5, F8, F12. The trusted renderer rejects F4, F6, F7 before Lean, because the proposal no longer fits the program. Through the whole pipeline the kernel proves `¬ Refines` for F2, F3, F4, F7; F6 ends `UNSUPPORTED may-trap`. F9–F11: Phase 1 regressions in `tests/test_region_repairs.py` and `tests/test_region_hardening.py`. |
| S17 | met | The forged cases use `edit` + `reseal` (every digest sealed again): `test_region_compose.py`, `test_region_discovery.py` RD07/RD08, `test_region_replay.py::test_complete_reseal`. |
| S18 | met | `test_region_compose.py::test_only_the_theorem_resolves_the_plan`, `::test_trust_note_and_files_go_together`, `::test_a_refuted_region_is_never_a_function_proof`. |
| S19 | met | Revisions raised in this phase: `ComparisonContract` 3 (typed `admissible`), `EvidenceManifest` 3, `ProofPlan` 4, `RelationSet` 4 (closed `relation`, required `domain`). `region-core/tests/test_schema.py` runs four negative cases for each schema, and an earlier revision is rejected. Fixtures are generated by the tests. |
| S20 | met | `region-core/reports/phase2-corpus.md`: 90 composed functions, 80 `PROVED` (77 in the full run, 3 flagged shifts in a later run of their file), 10 `REFUTED` with a kernel-confirmed counterexample, triage of the 20 refuted rows, loop census. |
| S21 | met | Default is kernel only; the 100,009-instruction chain passes in it. `--compiled` never proves: `test_region_compose.py::test_compiled_mode_never_proves`. Past the budget: `::test_past_the_budget_the_kernel_mode_reports_unknown`. |
| S22 | met | `test_region_compose.py::test_the_total_conclusion_needs_old_side_termination`; `tests/RegionTotal.lean` C (three regressions: both sides diverge, equal terminating programs, poison input). |
| S23 | met | `test_region_compose.py::test_a_hundred_diamonds_scale_linearly` (`GMIR_LONG=1`): 50 and 100 diamonds, ratio at most 3, one relation for each join. |
| S24 | met | `tests/RegionComposition.lean` C; monotonicity lemma for each supported opcode in `GMIR/Mono.lean`. |
| S25 | met | `region-core/reports/phase2-transport.md` and `region-core/scripts/transport_probe.py`: three schemes, three numbers each. The numbers come from commit `707be19`. Kernel-only is selected. |

## Rows RD01–RD08

Two halves are reported apart, as section 3.9 asks.
"Given": the relation is written by hand and Lean checks it (`tests/RegionDiscoveryGiven.lean`).
"Found": no relation is given (`region-core/tests/test_relfind.py` on abstract programs, with the generated `tests/RegionDiscovery.lean`; `tests/test_region_discovery.py` on GMIR).

| Row | Given | Found, abstract | Found, GMIR pipeline |
|---|---|---|---|
| RD01 | met | met | met: one consumer, two consumers in order and reordered are `PROVED`; low bits for both consumers is `REFUTED` by the kernel |
| RD02 | met | met | met: `count_mask` default and `--total`; renamed registers, `G_ADD -1` against `G_SUB 1`, block order changed on both sides. Block order changed on one side only: proved with a block map that the kernel checks (`GMIR/Relabel.lean`, `test_RD02_one_sided_block_order_is_proved_with_a_checked_block_map`) |
| RD03 | met | met | not modeled: GMIR has no per-lane masked write (test is skipped with that reason) |
| RD04 | met (the phased form has no event log) | met, both forms; numbers in `~/gmir/p2-work/rd04.json`. Without hints: `region_core/discovery/autoalign.py` goes from 1:1 to 2:1 and Lean checks the result (`region-core/tests/test_autoalign.py`) | not modeled: a 2-to-1 pair is not proved end to end |
| RD05 | met | hinted only, counted apart | not modeled: no memory |
| RD06 | no Lean content | met | met: four failure kinds, each from its own cause. A failed composition goes back to the planner (`tests/test_region_realign.py`); no natural input was found for which a later round gives the theorem |
| RD07 | met | met | met: ten forged bundles, nine rejected by Lean, one by the binding check |
| RD08 | no Lean content | met | met: strict replay with the search modules blocked; a dropped step or relation fails |

## Measured

Run of 2026-12-19 on the code of this commit. Other Lean jobs ran on the machine, so times are upper bounds.

| Input | Result | Lean time | Wall time | Peak memory |
|---|---|---|---|---|
| chain, 100,009 instructions on each side (`gen_chain.py 50000`), kernel only | `PROVED`, three standard axioms | 150 s | 3 min 46 s | 7.9 GB |
| 50 and 100 diamonds in a row (`GMIR_LONG=1`) | `PROVED`, ratio at most 3 | test passes in 164 s | | |
| `count_mask`, default and `--total` | `PROVED` | about 1 s each | | |

Suite results of the same run: `region_discovery` 18 tests (3 skipped: shapes that GMIR does not model), `region_lean_binding` 4, `region_compose` 13 (the scale test runs with `GMIR_LONG=1`), `regions` 12, `region_replay` 16, `region_alignment` 12, `region_baseline` 5, `region_capture` 17, `region_mutants` 2, `region_repairs` 12, `region_hardening` 17, `region-core/tests` 98.
Seven Lean test files compile with standard axioms only.

Later run, commit `ecd6d47` (2026-12-19):

- `GMIR_LONG=1 python3 -B -S -m unittest discover -s tests -p 'test_region*.py' -v`: 130 tests, OK, 3 skipped (shapes that GMIR does not model), 2,007 s. Log: `~/gmir/p2-logs/suites-ecd6d47.log`.
- `bash integration/check.sh --core`: exit 0. Log: `~/gmir/p2-logs/check-core-ecd6d47.log`. It needs the `.consumer` checkout of `integration/setup.sh`.
- `lake env leanchecker GMIR`, `lake env leanchecker RegionCore`: exit 0. The eight `tests/Region*.lean` files and `tests/Trust.lean`: exit 0. `region-core/tests`: 98 tests, OK. Log: `~/gmir/p2-logs/quick-0d5192d.log` (`tests/RegionComposition.lean` failed there on one stale example and passes from `f42043a`).

Full command list of plan section 8, commit `d900a6c` (2026-12-19). Each command gave exit code 0. Summary: `~/gmir/p2-logs/ci-d900a6c/summary.txt`; one log for each command in that directory.

- `lake build`, `lake env leanchecker GMIR`, `lake env leanchecker RegionCore`.
- `lake env lean` on `tests/Trust.lean`, `tests/WordSym.lean` and the eight `tests/Region*.lean` files.
- `python3 -B -S -m unittest discover -s region-core/tests -p 'test_*.py'`.
- `GMIR_LONG=1 python3 -B -S -m unittest discover -s tests -p 'test_region*.py' -v`: 139 tests, OK, 3 skipped, 2,284 s.
- `python3 -B -S -m unittest discover -s tests -p 'test_live*.py' -v`: 28 tests, OK.
- `bash integration/check.sh --core`.

Command list after the review changes, code of commit `0a4bbda` (2026-12-19). Summary: `~/gmir/p2-logs/ci-0a4bbda/summary.txt`.

- Exit code 0: `lake build`, both `leanchecker` commands, `lake env lean` on `tests/Trust.lean`, `tests/WordSym.lean` and nine `tests/Region*.lean` files (with the new `RegionRelabel.lean`), the region-core tests (110), the live suites (28 tests).
- `GMIR_LONG=1 ... -p 'test_region*.py'`: 162 tests, 1 error, 4 skipped. The error was `test_RD06_composer_failure_name_is_kept`: it read the failure of the one-sided block order, which is proved now. The test was changed in the next commit, and `test_region_discovery.py` then passed alone (18 tests, 3 skipped).
- `bash integration/check.sh --core` stopped at that same test. It was not run to its end after the test change.

## Review of 2026-12-19

A review of commit `9acc2c1` found four priority items and gaps in the negative
tests and the package record. The changes, tests and open points are in
`phase2-review-response.md`. Rows S02, S04, S05, RD04 and RD06 above are to be
read together with that report.

## Open items

4. S05, RD03, RD04, RD05 in the GMIR pipeline: 2-to-1 alignment, lane masks and memory are proved for abstract machines only. The plan asks for the abstract form here (section 6.4: the fused shape is an abstract unit test, RD04 uses the frozen alignment of `region-core/tests/test_phases.py`; RD03: an abstract lane model; section 3.6: a writable slot model). A 2-to-1 pair of real GMIR functions stays below `PROVED`.
7. Model limits of the function theorem: instruction flags on an opcode that is not a shift, a division that reads the output of a changed region, a function observed through a virtual register with different names on the two sides, a region whose members are interleaved with shared code in a different order on the two sides (`tests/test_region_realign.py`).

## Commands

```
. ~/gmir/bin/env.sh
lake build && lake env leanchecker GMIR && lake env leanchecker RegionCore
for f in RegionComposition RegionLoop RegionRelation RegionMutableSlots RegionTotal RegionDiscovery RegionDiscoveryGiven; do
  lake env lean tests/$f.lean; done
for s in region_discovery region_lean_binding region_compose regions region_replay region_alignment \
         region_baseline region_capture region_mutants region_repairs region_hardening; do
  python3 -S -m unittest discover -s tests -p "test_$s.py"; done
python3 -S -m unittest discover -s region-core/tests -p 'test_*.py'
GMIR_LONG=1 python3 -S -m unittest discover -s tests -p test_region_alignment.py -k test_long_inputs
GMIR_LONG=1 python3 -S -m unittest discover -s tests -p test_region_compose.py -k hundred_diamonds
```
