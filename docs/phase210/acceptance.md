# Phase 2.10 acceptance

**CI pending.** The [plan](plan.md) and [ledger](ledger.json) give the expected results for 85 original rows. The owner denotes the stage responsible for the check. Stage D integrates the rows, including preparation work, with no remaining cross-stage prerequisites. A result requires the GitHub matrix and its artifacts. Historical observations in the design documents refer to earlier builds.

The stage starts at `6f1170f002f2f1355b6d59e023e335e020602462`. The comparison product is `5edee96e850e054964a4fd222a1f4f6e7f57a612`, the accepted parent of the first Phase 2.10 stage. The [object list](baseline.json) fixes the Lean, adapter and RegionCore sources independently of the name of the published branch. CI extracts those Git objects in a temporary directory, builds that product with the same toolchain and checks its claims with its own strict replay. A missing object fails the comparison. The planning snapshot has no role in it.

## Reproduction in the CI environment

The [workflow](../../.github/workflows/ci.yml) builds Lean 4.37.0 and runs the source audit and every group of [the matrix](../../tests/matrix.py). The tests use the workflow's pinned LLVM builds, including `37a1706d0eac1774701a0a44d9fb4fa542f56fde` for the gfx1250 captures and `57ec09d1ec11c77d7bc14fa10a38539094a93e78` for the FP fixtures. The separate ISA check uses lean-rj-isa `df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5` and lean-rj-arith `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`. Neither is a package dependency.

With the workflow's compiler, source and bridge paths and an empty output directory, the following commands select the D comparisons and check a captured result.

```bash
export PYTHONPATH=tests:region-core/tests
python3.13 -B -S -m unittest -v test_profile_acceptance
.lake/build/bin/gmir replay --strict --evidence .build/phase20/ci/history/after/out/parent/out
```

Download the `phase210-<shard>` artifacts. Their paths below are relative to `.build/phase20/ci/`. A failed job can still upload partial output.

* `history/inputs` retains the commands and bytes of each side. Its index binds the target, compiler and snapshots of each registered Legalizer workload. It includes the three gfx1250 stores at alignments 1, 2 and 4. Each must have a [packing proof](packing.md) with full function scope and matching strict replay. The other inputs include all 81 archived AMDGPU pairs, both historical shift captures, FP conversion, memory controls and the count-mask loop.
* `history/{before,after}/out/<job>` holds stdout, stderr, exit status and the product directory. The latter includes the report, snapshots and per-function evidence. Look under `out/evidence` for capture, profiles, contract, proof or refutation and certificates. The sibling `<job>.replay` records the independent check. The reader checks claim identity before comparing the two products.
* `history/functions.json` pairs every function by job and name and records status, proposition, contract hashes and reasons. `workload-changes.json` records changed Legalizer rows, with the old missing physical slots for withdrawn store witnesses. `workloads.json` gives observed counts. Preserve the frozen inventory even when a function receives no verdict.
* `batch-{a,b,c}` holds the Phase 2.7 inputs, captures and comparisons against the saved case tables. The migration maps the old directed statement to its entry-restricted counterpart and permits a different checked witness. It checks the case identities, direction, scope, status, theorem, and the recorded wrong vector lanes. The matrix checks the independent tests and theorems. [Historical witnesses](withdrawn.md) explains the previous assignments.

A generic physical input supplies arbitrary defined bits shared until the next definition. An omitted assignment formerly meant poison. Withdrawal of such an assignment requires a fresh proof or a fresh legal refutation to make a claim. An unresolved withdrawal is UNKNOWN. The parent `ushlsat_and_2` must be REFUTED, the fixed pair NO_GMIR_CHANGE and the ordinary shift control PROVED. The FP pair expects a refutation for `twice_bf16` and a proof for `trip_f32_f64`. The loop must be PROVED. Memory claims assume one sequential execution context with no other agent changing bytes read or observing intermediate states. Global and LDS locations need no privacy assumption.

## Timing

The same runner measures both builds on identical files for the parent, fix, FP, loop and memory controls. The wider corpus supplies correctness comparisons. The timed runs use one job and one composer, the same Lean thread count, separate initially empty proof and chunk caches, then the same inputs with their own warm caches. The content-based library check applies to both builds. `history/environment.json` records machine and dependency identities. Per-function budgets must match. The timed repeat must preserve the corresponding function statuses.

Read `history/performance.json` for each cold and warm comparison. Times are milliseconds. Total is elapsed diff plus strict replay. Proof search and composition include Lean time. Elaboration and library time are nested counters and must not be added again. Hit rate is hits divided by hits plus misses, or null for no requests. Above 5% total growth, the report identifies the largest stage and job, all job deltas, changes in Lean and library work, and additional misses. Retain entry and profile isolation even if it reduces reuse. Inspect the corresponding timing files if startup or runtime noise dominates. No measured regression or speedup is asserted before CI.

## Resolved deferred findings

The following identifies the implementation or scope evidence for review. Runtime outcomes are pending CI.

| Findings | Evidence and resolution |
| --- | --- |
| F20-001, F20-002, F20-010, F20-043 | The default library builds the bridge and packing dependencies. The matrix runs the add, edge, store and ISA proofs. [Machine design](machine.md) describes the imports. |
| F20-003, F20-004, F20-005, F20-006, F20-008 | The selected adapter derives the COPY bindings and rejects unsupported operands. The expression bridge, generalized ISA agreement, emitted word and register, memory and SCC counterexamples are in the machine tests. |
| F20-007, F20-009, F20-011, F20-026, F20-041 | One ledger with original plan IDs and explicit owners. The matrix checks the inventory and evidence paths. Row 69 distinguishes GMIR packing from the machine frame. |
| F20-012, F20-013, F20-014, F20-040, F20-042 | CI reproduces the pinned stores, checks all five replacement witnesses, retains both products and derives counts from reports. |
| F20-015, F20-035, F20-036, F20-037 | The family rule binds actual lane definitions, order, masks and commuted operands. Packing.refines checks address space, complete programs and pure suffixes. The LDS pair and swapped-lane control exercise the boundaries. |
| F20-016, F20-017, F20-023, F20-027, F20-052, F20-054, F20-055 | Stage diagnostics retain unsupported selected functions, the request and its gap. The graph adapter translates representation errors. Selected tests cover pass, offline, dumps and incompatible diff targets. Only selected function rows extend supported share. |
| F20-018, F20-019, F20-034, F20-047, F20-060 | Profile-specific in-memory answers and stored premises separate domains. Mixed requests retain the earlier verification mode and direction counts. Missing chunk premises have a diagnostic. The named premise record repeats key inputs for inspection. The comparison measures reuse. |
| F20-020, F20-022, F20-024, F20-025, F20-057 | The pinned profile and selected tests reseal semantic fields, versions, mappings, machine profiles and observations. A legacy contract retains its old meaning and cannot replay as v2. |
| F20-021, F20-028, F20-029, F20-032 | The v2 schema includes readExtent. The cache test checks the memory model version. Entry assumptions and Lean echoes bind the reconstructed physical input set. The adapter checks declared live-ins and tracked dumps. Untracked legacy dumps without lists use reads before definition. |
| F20-030, F20-031, F20-033 | The batch reader checks the proposition migration. FP memory with partial operations has no registered composition lemma and is refused. Range, total, FP and placement tests change the entry evidence. |
| F20-038, F20-039 | The memory reader validates steps before dispatch. The workload reader limits name-specific expectations to legalize-store. |
| F20-044, F20-045, F20-046, F20-048, F20-058, F20-059 | [Edge checks](edges.md) cover equal destinations, deleted memory transfers, dead arms, predecessor duties, terminator mismatch and two cuts of the same production pair. |
| F20-049 | RegionEdgeContract checks partial EXEC transfer in Lean. The selected production tests check the full Wave32 add, including inactive writes. No production multi-block ISA importer is claimed. |
| F20-050, F20-051, F20-053, F20-056 | Selected code binds the SSA result and its consuming copy. Return-only cells belong to the incoming frame. Theorems cover renaming, commutation and flagged source refinement. The axiom audit includes `Selected.sourceStep`. |
