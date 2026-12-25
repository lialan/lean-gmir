# Phase 2.10 acceptance

**Release decision — CI pending.** The stage base is `b75e91491d372d02c764a08359be61226512d390`.
The Release changes account for all twelve Phase 2.10 entries in the supplied findings snapshot.
No matrix, strict replay campaign, historical comparison or performance result is inferred from an earlier review or a build.
See the [Chinese summary](summary.zh-CN.md), [CLI](../reference.md#directed-mir-comparisons) and [resolutions](#resolved-deferred-findings).

## Audit boundary

This audit covers the eight Phase 2.10 changes integrated into the Release base.
It uses the original assignment with SHA-256 `62ad3a1ab9be45a7cc6c61b1eeb2c92a46b77e6842b5886a6ae75c38c6c206d2`.
The [plan index](plan.md) and [ledger](ledger.json) preserve the original order of all 57 table data rows and 28 checkboxes.
Each `audit` field describes the static check or limitation for that ID.
The 27 `checked` and 58 `integrated` states describe earlier work. Neither state records a passing Release run.

| Stage | Integrated commit | Review scope |
| --- | --- | --- |
| Machine | `38b6bbd` | Entry coverage, concretization, active and inactive Wave32 lanes, register and memory frame, isolated ISA and rename proofs |
| Pack | `4153147` | Little-endian byte and lane observations, unrestricted bit-vector identity, alignment and footprint lemmas, raw fixtures |
| A | `e828a9d` | Stage flags, profile resolution, v2 contracts, cache domains and raw replay |
| B | `46559b6` | Shared physical inputs, restricted theorems and legal witnesses for integer, choice, FP, memory and joint programs |
| C | `dd7bbe5` | Complete store functions, old witness rejection and six packing controls |
| F | `25b332b` | Selected SSA importer, directed add comparison, false lowerings and independent reconstruction |
| E | `6f1170f` | Guarded transfers, simultaneous PHIs, loop duties, premises and proof reuse |
| D | `b75e914` | Integration, ledger consolidation, tampering, historical comparison, timing and matrix registration |

D started at `6f1170f002f2f1355b6d59e023e335e020602462`.
D's historical comparison uses `5edee96e850e054964a4fd222a1f4f6e7f57a612`, the parent of the first phase change.
The [object list](baseline.json) identifies that comparison product independently of branch names.
CI reconstructs the pinned sources with [profile_baseline.py](../../tests/profile_baseline.py), caches the incremental Lake build by identity and toolchain, and checks the earlier claims with that product's own strict replay.
A missing object fails the comparison.

## Expected evidence

For every memory access below, `memory-interference:no-other-agent` means no other agent changes memory read by this function or observes any intermediate state.
This is a condition on sequential execution, including global and LDS accesses. Neither address space is assumed private.
At most one AMDGPU wave participates. LLVM vector elements and hardware EXEC lanes have separate meanings.

| Plan lines | What the evidence must establish |
| --- | --- |
| 15–20, 43–47, 55–57, 65–71 | [Profiles](profiles.md) fix semantics before proof search. GMIR SSA to GMIR SSA uses `gmir-v1` with the sequential memory model where applicable. GMIR to selected SSA and selected SSA to selected SSA use `gmir-to-machine` and `machine`, both forward only. |
| 79–88, 146–149 | Recover stage, target, ABI, mapping, premise, model and ordered observations from both snapshots. Compare the complete v2 contract and reject v1. A changed budget or cut cannot change the proposition. |
| 159–165, 171–176 | [Entry](entry-contract.md) uses the union of inputs. Every ordinary physical live-in has arbitrary defined bits shared until its next definition. A virtual input or a cut adds no such premise. Prove nonemptiness and witness legality for the same domain. See F20-070. |
| 190–194, 209–212, 216–222 | [Packing](packing.md) preserves defined bytes, addresses, permissions, frame and original alignment. Require three new function proofs, one proof for early lane freezes and five legal refutations, each replayed. An omitted physical element invalidates the old witness. |
| 240–243 | [Edges](edges.md) preserve the full function statement across cuts. The two-add partial EXEC transfer is a Lean theorem. The selected importer handles one block. |
| 268–271 | [Selected add](machine.md) maps a 32-bit GMIR add to an unclamped add with implicit EXEC. Check the inactive destination, live outputs, control and memory. Require a rename proof and refutations for the wrong operand, inactive write, SCC clobber and wrong output. |
| 277–283 | Recompute profiles and reject resealed substitutions. A solver model needs a kernel-checked violation. Timeout, exhausted search or a rejected candidate leaves other strategies available. Missing semantics gives a reason. |
| 321–326 | Keep both products' outputs, per-function changes, isolation checks and comparable timings. The [formal discovery inventory](../zero-fuzzing.md) identifies the proof rules, structural facts and exact symbolic constraints. Named regressions and general Lean lemmas supply the byte, overflow and mask checks without sampling. |

A function claim requires the directed theorem or its checked negation under the reconstructed contract.
In each evidence directory compare `profile.old.json` and `profile.new.json` with `contract.json`.
Read `source`, `target`, `direction`, `entryPolicy`, `entry.inputs`, `admissible`, `observations`, `events` and the memory or frame policy.
Match `contractHash`, the programs and theorem in `function.json` or `refutation.json` to the manifest and strict replay output.
A local certificate, an unreachable witness or a withdrawn refutation cannot settle the function.

The selected decoder accepts the register forms of `V_ADD_U32_e32` and zero-clamp `V_ADD_U32_e64` with COPYs and `SI_RETURN`.
It models at most one restricted `V_WRITELANE_B32` or `S_CMP_EQ_U32` suffix.
For lowering, the selected add may retain the source no-wrap flags when the register mapping agrees.
It refuses selected subtraction, carry forms, unmatched flags, flagged selected-to-selected comparisons, unsupported modifiers, selected FP and memory operations, missing mappings and unknown implicit effects.
Volatile, atomic, fence, barrier and unknown memory effects cannot support function claims.
Phase 3 targets full instruction selection. Phase 4 targets assembly import, post-RA physical dataflow, aliases and larger machine comparisons.
Neither phase is part of this release.

## Reproduction in the CI environment

The [workflow](../../.github/workflows/ci.yml) builds the project with Lean 4.37.0 and runs the source audit and every group of [the matrix](../../tests/matrix.py). The tests use the workflow's pinned LLVM builds, including `37a1706d0eac1774701a0a44d9fb4fa542f56fde` for the gfx1250 captures and `57ec09d1ec11c77d7bc14fa10a38539094a93e78` for the FP fixtures. The separate ISA check uses lean-rj-isa `df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5` and lean-rj-arith `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`. Neither is a package dependency.

With the workflow's compiler, source and bridge paths and an empty output directory, the following commands select the D comparisons and check a captured result.

```bash
export PYTHONPATH=tests:region-core/tests
python3.13 -B tests/profile_baseline.py
python3.13 -B -S -m unittest -v test_profile_acceptance
.lake/build/bin/gmir replay --strict --evidence .build/phase20/ci/timing/after/out/parent/out
```

The frozen comparison covers 17 Legalizer workloads with 701 function rows and 81 historical AMDGPU pairs.
The Phase 2.7 [A](../phase27/batch-a.json), [B](../phase27/batch-b.json) and [C](../phase27/batch-c.json) records contain 147, 1,265 and 768 cases respectively.
These are input counts. These populations include rows without function claims and should be reported separately.

Download the `phase210-<shard>` artifacts. Their paths below are relative to `.build/phase20/ci/`. A failed job can still upload partial output.

* `history/inputs` retains the commands and bytes of each side. Its index binds the target, compiler and snapshots of each registered Legalizer workload. It includes the three gfx1250 stores at alignments 1, 2 and 4. Each must have a [packing proof](packing.md) with full function scope and matching strict replay. `corpus/inputs` contains the 81 archived AMDGPU pairs. `timing/inputs` contains both historical shift captures, FP conversion, memory controls and the count-mask loop.
* In each of `history/`, `corpus/` and `timing/`, `{before,after}/out/<job>` holds stdout, stderr, exit status and the product directory. The latter includes the report, snapshots and per-function evidence. Look under `out/evidence` for capture, profiles, contract, proof or refutation and certificates. The sibling `<job>.replay` records the independent check. The reader checks claim identity before comparing the two products.
* Each `functions.json` records job rejections with exit code and stderr and pairs every function by job and name and records status, proposition, contract hashes and reasons. `history/workload-changes.json` records changed Legalizer rows. The missing physical slots appear in `history/functions.json`. `history/workloads.json` gives observed counts. Preserve the frozen inventory even when a function receives no verdict.
* `batch-{a,b,c}` holds the Phase 2.7 inputs, captures and comparisons against the saved case tables. The migration maps the old directed statement to its entry-restricted counterpart and permits a different checked witness. It checks the case identities, direction, scope, status, theorem, and the recorded wrong vector lanes. The matrix checks the independent tests and theorems. The [historical witness inventory](withdrawn.md) explains the previous assignments.

A generic physical input supplies arbitrary defined bits shared until the next definition. An omitted assignment formerly meant poison. Withdrawal of such an assignment requires a fresh proof or a fresh legal refutation to make a claim. An unresolved withdrawal is UNKNOWN. The parent `ushlsat_and_2` must be REFUTED, the fixed pair NO_GMIR_CHANGE and the ordinary shift control PROVED. The FP pair expects a refutation for `twice_bf16` and a proof for `trip_f32_f64`. The loop must be PROVED. Memory claims assume one sequential execution context with no other agent changing bytes read or observing intermediate states. Global and LDS locations need no privacy assumption.

## Timing

The same runner measures both builds on identical files for the parent, fix, FP, loop and memory controls. The wider corpus supplies correctness comparisons. The timed runs use one job and one composer, the same Lean thread count, separate initially empty proof and chunk caches, then the same inputs with their own warm caches. The content-based library check applies to both builds. `timing/environment.json` records machine and dependency identities. Per-function budgets must match. The timed repeat must preserve the corresponding function statuses.

Read `timing/performance.json` for each cold and warm comparison. Times are milliseconds. Total is elapsed diff plus strict replay. Proof search and composition include Lean time. Elaboration and library time are nested counters and must not be added again. Hit rate is hits divided by hits plus misses, or null for no requests. Above 5% total growth, the report identifies the largest stage and job, all job deltas, changes in Lean and library work, and additional misses. Retain entry and profile isolation even if it reduces reuse. Inspect the corresponding timing files if startup or runtime noise dominates. No measured regression or speedup is asserted before CI.

## Resolved deferred findings

The collector snapshot (SHA-256 `ebe3b797f0536400ff951211dfcc7f817118ea8a54a7f1d8cd32d1ef0df4311e`) has twelve OPEN headings. The collector owns the snapshot. The ledger reconciles all twelve against this patch and D. Runtime checks remain CI pending.

| ID | Resolution and evidence |
| --- | --- |
| F20-070 | [Physical origins](../../region-core/python/region_core/contract.py#L146) exclude only the synthetic object namespace. The [universal separation theorem](../../GMIR/Above.lean) covers all completions of the partial witness. [Rendering](../../integration/region_program.py#L1175) fills only hardware parameters for the legal entry proof. [Aperture regressions](../../tests/test_objects.py#L300) reject a chosen value and a difference that depends on it. |
| F20-065 | [Entry reconstruction](../../integration/region_replay.py#L52) recognizes target reservations including the stack pointer and strips declaration lane masks before storage comparison. [Entry tests](../../tests/test_entry_contract.py) retain the rejection of absent ordinary declarations. |
| F20-069 | [Selected decoding](../../integration/families/_selected.py) requires matching flags and operand mapping for retained annotations. [Pinned captures](../../tests/test_selected.py#L138) cover all three flag sets, mismatch and resealed evidence. [retainFlags](../../GMIR/Machine/Selected.lean#L211) binds both guards and the concrete lowering. |
| F20-063 | [flaggedStep and flaggedSource_eq](../../GMIR/Machine/Selected.lean#L142) connect the actual flagged GMIR program to the transformer used in both lowering proofs. |
| F20-062 | [transitions](../../tests/test_profile_acceptance.py#L139) records the function or report reason for a lost verdict. An unexplained loss fails. The [workload reader](../phase28/workloads.py#L279) preserves the special checks on the three packed stores. |
| F20-072 | [Comparisons](../../tests/test_profile_acceptance.py#L251) checks one-sided and two-sided rejection, missing diagnostics and absent claim evidence. Strict capture validation precedes comparison. |
| F20-061 | The [workflow](../../.github/workflows/ci.yml#L77) supplies one baseline build. The [matrix](../../tests/matrix.py#L117) schedules History, Corpus and Timing separately. Each retains both products and their raw outputs. |
| F20-064 | [decoded](../../tests/machine/IsaBridge.lean) proves the locked class, checked operands and binary body for all e32 VGPR fields. The lowering theorem needs no external decode premise. |
| F20-066 | [Entry](../../tests/test_entry_contract.py) checks incomplete declarations on untracked legal MIR. [Edge](../../tests/test_edge_contract.py) checks both guard slots on equal targets in a production proof and rejects tampering. |
| F20-068 | [directions](../../integration/gisel.py#L546) deduplicates by rewrite text for both MIR and [live PR reporting](../../integration/live_pr.py#L394). The entry test still requires two separate proof computations for different policies. |
| F20-067 | D recorded the rename, commutation and flag theorems in the [selected inventory](../zero-fuzzing.md#phase-210-f). Release adds the retained-flag theorem. |
| F20-071 | The [entry inventory](../zero-fuzzing.md#phase-210-b) explains the structural derivation of origins for both projections and the universal aperture check. |

Two earlier CI failures have focused repairs. The [search fixture](../../tests/test_region_search.py) and other direct callers share [the projection helper](../../tests/test_symbolic.py#L34), including the memory and placement components of the product contract. The [scheduler regression](../../tests/test_phase26_fixes.py#L588) waits for four occupied slots and overlap of the two parallel tools, with bounded diagnostics. It still checks the observed maximum.

D recorded the following resolutions. Runtime outcomes are CI pending.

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
