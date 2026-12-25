# Phase 2.11 acceptance

**CI pending.** The tables below track implementation coverage and CI state separately. The [Stage A freeze](cases.json) supplies the expectations. Each stage record supplies the current state and all supporting checks. A primary check may cover several cases. The stage links give the remaining checks.

| Revision | SHA | Complete CI run number, counts and failures |
| --- | --- | --- |
| Phase start | `94e40790e6559ec59116a99195c927a2c3d48e32` | CI pending |
| Stage G before | `8a45cdeafeb8d5e80ca1b552cb8bd02537f0fb50` | CI pending |
| After | Pending driver commit | CI pending |

The Stage G tree has 132 additions, 73 modifications and no deletions relative to the recorded planning tree at `e75b06c68ef09ecc7bbc88ac3f641b5fe5d5294d`. These include the Phase 2.11 freeze and stages B–F, corpus work and CI repairs. Only the accepted trunk supplies the stage baseline.
The [architecture](architecture.md) covers the worked example, trust boundary, [migration](migration.md) and [next opcode](semantic-extensions.md#adding-a-pure-operation).

## Outstanding evidence

The two widths each require the 15 directed function cases in F01–F15, with both proof and refutation, independent strict replay and the F17 minimum. The renamed copies in F18 carry no extra credit. Counts of function proofs and refutations, strict replay failures, cache isolation, all twelve tampering outcomes, and light and heavy regression results are **CI pending**. No acceptance credit comes from a local theorem, sample, build, preflight or diagnostic.

## Historical comparisons

The ordinary matrix includes `g02-test_phase211-corpus-heavy` (81 archived AMDGPU pairs, 771 functions) and `g02-test_phase211-legalizer-heavy` (17 pinned workloads, 701 functions). Each job rebuilds the [two pinned products](baseline.json) and compares each with the checkout. Both comparisons share the same input bytes, runner, compiler, Lean toolchain and direction.

The private trunk objects are not all reachable on main. [Source reconstruction](../../tests/profile_baseline.py) exports only the listed product paths from public history. For the phase start, [phase-start.patch](phase-start.patch) restores the import order in `00e56e1`. For Stage G, [stage-g.patch](stage-g.patch) removes a duplicate import and restores the trunk version of `integration/regions.py` from `726d4e2`. Both patches apply only to the historical build directories. Before Lake runs, the builder recomputes every blob and tree ID, including executable modes, and checks the original trunk pins. An unavailable source or any mismatch stops the comparison. The light matrix check `test_phase211.Comparisons.test_public_sources` also exercises mismatched blob and tree identities.

The CI step summary links measurements to a run. Download its `phase211-<shard>` artifact and extract `phase211.tar.zst` to inspect the following files under each suite.

* `environment.json` records the CI commit, run number, attempt, pins and compiler digest. `inputs/jobs.json` names the commands. The Legalizer index binds the capture and function partitions.
* `summary.json` and `report.md` show PROVED, REFUTED, UNKNOWN, UNSUPPORTED, INVALID_INPUT, strict replay failures, verification and replay wall time, peak RSS and proof cache hit rate. All before and after values are **CI pending**. Other statuses stay separate in JSON. A rejected file contributes REJECTED rows for its input functions and a file-level diagnostic in `rejectedInputs`. It supplies no function verdict. If validation stopped before writing the index, the reader expects a missing-index rejection from replay.
* Each product has cold and warm `results.json` files and raw `out/` captures with stdout, stderr, exit codes, time files and evidence. Each input starts with separate proof and chunk caches and repeats once. Replay receives neither cache. The audited library follows the ordinary content check policy. Wall time sums per-command elapsed milliseconds across jobs, including parallel commands. Peak is the maximum GNU time RSS in KiB. Hit rate is hits divided by hits plus misses, or null with no requests.
* `before-{cold,warm}.json` and `phaseStart-{cold,warm}.json` retain both sides of every transition and timing deltas. For growth above 5% inspect the largest job increases and timing stages against raw `timing.jsonl`. The total durations of nested stages can overlap.

The 701 Legalizer functions include cases where one side is unavailable for comparison.
For example, the pinned Legalizer sets `failedISel` on `test_zextload_global_v2i16_from_2`.
The reader retains the status and reason with a null direction for an unattempted `UNSUPPORTED` or `NO_COMPARABLE_GMIR` row.
Such a row cannot contain any claim. Each queued comparison still requires `new_refines_old` and its own evidence index entry.

### Reviewing differences

**CI pending.** No paired run is available yet. [changes.json](changes.json) has a separate review table per baseline. For every verdict change, including changes between inconclusive results, supply a `reason` under the exact `job/function/new_refines_old/oldStatus/newStatus` key printed by CI. The summary includes the available diagnostics from both products. For each lost or new function claim explain the semantics and supply a `regression` with the full matrix test name. A withdrawn unsound claim needs a dedicated reproducer. The comparison fails on missing explanations, opposite claims, missing functions, new file rejections, cold/warm differences, unbound claims or replay failures. The matrix check verifies the named regression exists. The review table cannot influence proof search.

CI flags any increase above 5% in aggregate wall time or peak RSS. When the same metric exceeds that threshold in both cold and warm runs, CI requires review under `performance` in `changes.json`. Use the printed `suite/baseline/metric` key, a `reason` linked to the measured cause, the `disposition` and the maximum reviewed fractional increase `maxGrowth` (0.10 means 10%). A larger increase requires another review. Investigate single-mode alerts too before accepting performance.

## Resolved deferred findings

These are implementation dispositions. The listed regression checks await CI.

| ID | Change or evidence already present on the stage base |
| --- | --- |
| F24-001 | [Inventory](inventory.md) covers `region_capture.program` and `same_function`. `Requirements.test_original_endpoints` checks original identity. |
| F24-002 | `Contracts.test_provenance` keeps both origins through schema and region extraction and checks the original text digest and types for both steps. |
| F24-003 | `region_graph.derived` requires a retained unknown or event. `test_hidden_unknown` includes a nonempty dictionary with empty lists. |
| F24-004 | `test_selected.Production.test_unsupported` checks the GMIR stage diagnostic for both forced selected profiles. |
| F24-005 | `region_replay.Adapter` audits expanded graphs even without a local certificate or function claim. |
| F24-006 | `family.py` refuses single-step declarations. `Registry.test_model` exercises this rule. |
| F24-007 | `region_core.check` records library and expansion axioms. `test_strict_replay_without_certificates` requires both audits. |
| F24-008 | `test_retained_effects` uses a p3 address and checks the individual events, volatile bit, order, fence and refusal reasons. |
| F24-009 | `choices.minimum_separation` follows sign abstraction with exact symbolic signed comparison. `same_sign` distinguishes bounds zero and one. |
| F24-010 | `GMIR/ChoiceMinimum.lean` permits an unchanged simplification. `dead_min` splits a freeze with a dead minimum. Both new cases require function refutation and strict replay. |
| F24-011 | Both alignment rounds count fresh goals by profile and text. `test_dependency_keys` mixes an existing application with new domains. |
| F24-012 | `verify_batch` derives certificate paths from each rewrite path. `test_directed_directories` covers both direction options. |
| F24-013 | The [formal discovery inventory](../zero-fuzzing.md) names `Batch.prove_requests`, its structural keys and replay. |
| F24-014 | `Comparisons.test_claim_changes` requires an explanation in the summary even for changes between inconclusive statuses. |
| F24-015 | `Comparisons.test_sustained_increase` checks the required reason, disposition and growth limit for regressions in both cache states. |

## Results by stage

Regenerate from the records with `python3.13 -B docs/phase211/accept.py`. CI runs `python3.13 -B docs/phase211/accept.py --check .build/ci.jobs` on the unsplit job list before scheduling either light or heavy groups.

<!-- Generated by accept.py -->

| Stage | Base | CI | NOT RUN | PASS | FAIL | BLOCKED |
| --- | --- | --- | --- | --- | --- | --- |
| [B](results-B.json) | `7b4e3e34e86e1830777639bc9770ec030d608269` | CI pending | 15 | 0 | 0 | 0 |
| [C](results-C.json) | `2a9bd91c975d5d2a76cd3a60d68cdedf6fc8cf17` | CI pending | 15 | 0 | 0 | 0 |
| [D](results-D.json) | `93f7202bd86002482ff820fb35dd1721e402b06b` | CI pending | 17 | 0 | 0 | 0 |
| [E](results-E.json) | `bd7a9b73d8d875158133cec89b5272f2315e6b2a` | CI pending | 21 | 0 | 0 | 0 |
| [F](results-F.json) | `b407fd7a25816551351d7cf70f28f33d842b6569` | CI pending | 44 | 0 | 0 | 0 |
| [G](results-G.json) | `8a45cdeafeb8d5e80ca1b552cb8bd02537f0fb50` | CI pending | 22 | 0 | 0 | 0 |

### Stage B

| ID | Case | Expected | State | Primary check |
| --- | --- | --- | --- | --- |
| B01 | Generic-only GMIR with the AMDGPU model installed | RESOLVED | NOT RUN | `test_amdgpu_gmir.Requirements.test_original_endpoints` |
| B02 | Generic instructions and SMIN3 in one function | RESOLVED | NOT RUN | `test_amdgpu_gmir.Requirements.test_original_endpoints` |
| B03 | Resolve again after changing traversal order and repeating SMIN3 | IDENTICAL | NOT RUN | `test_amdgpu_gmir.Requirements.test_order_and_multiplicity` |
| B04 | Two declarations own the same opcode | REJECTED | NOT RUN | `test_amdgpu_gmir.Registry.test_ownership` |
| B05 | Unreviewed extension identifier | REJECTED | NOT RUN | `test_amdgpu_gmir.Registry.test_closed` |
| B06 | Unknown G_AMDGPU opcode with a live result | UNSUPPORTED | NOT RUN | `test_amdgpu_gmir.Requirements.test_unknown_live_target` |
| B07 | SMIN3 under a non-AMDGPU triple | REJECTED | NOT RUN | `test_amdgpu_gmir.Requirements.test_machine_requirements` |
| B08 | SMIN3 without required target information | REJECTED | NOT RUN | `test_amdgpu_gmir.Requirements.test_machine_requirements` |
| B09 | Registered operation without a checked interpretation or required capability | REJECTED | NOT RUN | `test_amdgpu_gmir.Requirements.test_no_generic_interpretation` |
| B10 | Legalized, bank-selected SSA with selected=false and SMIN3 | RESOLVED | NOT RUN | `test_amdgpu_gmir.Requirements.test_original_endpoints` |
| B11 | Non-SSA, failed ISel, missing flags or bank selection without legalization | REJECTED | NOT RUN | `test_amdgpu_gmir.Requirements.test_stage_validation` |
| B12 | CLI, environment or external plugin attempts to add semantics | REJECTED | NOT RUN | `test_amdgpu_gmir.Registry.test_closed` |
| B13 | Review amdgpu-gmir-v1 declaration | REQUIRED | NOT RUN | `test_amdgpu_gmir.Registry.test_model` |
| B14 | Change the proof strategy or budget | IDENTICAL | NOT RUN | `test_amdgpu_gmir.Requirements.test_search_independence` |
| B15 | SMIN3 with a missing required capability | UNSUPPORTED | NOT RUN | `test_amdgpu_gmir.Requirements.test_machine_requirements` |

### Stage C

| ID | Case | Expected | State | Primary check |
| --- | --- | --- | --- | --- |
| C01 | Generic to generic | RESOLVED | NOT RUN | `test_contract_v3.Contracts.test_endpoints` |
| C02 | Generic to mixed | RESOLVED | NOT RUN | `test_contract_v3.Contracts.test_endpoints` |
| C03 | Mixed to generic | RESOLVED | NOT RUN | `test_contract_v3.Contracts.test_endpoints` |
| C04 | Mixed to mixed | RESOLVED | NOT RUN | `test_contract_v3.Contracts.test_endpoints` |
| C05 | auto and explicit gmir-v1 on the same GMIR pair | IDENTICAL | NOT RUN | `test_contract_v3.Contracts.test_endpoints` |
| C06 | Legal GMIR add to selected add | PROVED | NOT RUN | `test_selected.Production.test_lowering` |
| C07 | Legal selected add temporary rename | PROVED | NOT RUN | `test_selected.Production.test_rename_and_wrong_output` |
| C08 | Incompatible machines across endpoints including CPU, features, ABI, layout or modes | REJECTED | NOT RUN | `test_contract_v3.Contracts.test_target_mismatch` |
| C09 | Remove a required extension on either side | REJECTED | NOT RUN | `test_contract_v3.Contracts.test_required_models` |
| C10 | Malformed, duplicate, noncanonical or contradictory dependency declarations | REJECTED | NOT RUN | `test_contract_v3.Contracts.test_declarations` |
| C11 | Strict replay of ComparisonContract/v2 as v3 | REPLAY_REJECTED | NOT RUN | `test_semantic_profiles.Profiles.test_all_entries_and_resealed_profiles` |
| C12 | Compare installed, required, local and whole-function dependencies | REQUIRED | NOT RUN | `test_contract_v3.Contracts.test_provenance` |
| C13 | GMIR base policies with and without memory | IDENTICAL | NOT RUN | `test_contract_v3.Contracts.test_endpoints` |
| C14 | GMIR-only comparison forced to a selected profile | REJECTED | NOT RUN | `test_selected.Production.test_unsupported` |
| C15 | Unknown target instruction hidden by identical text or normalization | NO_FUNCTION_CLAIM | NOT RUN | `test_contract_v3.Contracts.test_hidden_unknown` |

### Stage D

| ID | Case | Expected | State | Primary check |
| --- | --- | --- | --- | --- |
| D01-s16 | SMIN3 value including poison equals two signed minima over the same three reads | LEAN_CHECKED | NOT RUN | `test_smin3.Baseline.test_function_limit` |
| D01-s32 | SMIN3 value including poison equals two signed minima over the same three reads | LEAN_CHECKED | NOT RUN | `test_smin3.Baseline.test_function_limit` |
| D02 | Use generic signed minimum lemmas after checking the SMIN3 interpretation | REQUIRED | NOT RUN | `test_smin3_expansion.Boundaries.test_compiler` |
| D03 | Lower with an unsupported flag | UNSUPPORTED | NOT RUN | `test_amdgpu_gmir.Requirements.test_no_generic_interpretation` |
| D04 | Lower with an unexpected implicit read or definition | UNSUPPORTED | NOT RUN | `test_amdgpu_gmir.Requirements.test_no_generic_interpretation` |
| D05 | Match another target operation to an unrelated generic rule | REJECTED | NOT RUN | `test_smin3_expansion.Boundaries.test_wrong_rule` |
| D06 | Compare repeated, independent and frozen choices | REQUIRED | NOT RUN | `test_smin3_expansion.Production.test_choice_binding` |
| D07 | G_AMDGPU_FMED3 in GMIR | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_missing_models` |
| D08 | G_AMDGPU_CLAMP in GMIR | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_missing_models` |
| D09 | G_AMDGPU_FMIN3 in GMIR | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_missing_models` |
| D10 | G_AMDGPU_FMAX3 in GMIR | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_missing_models` |
| D11 | G_AMDGPU_READANYLANE in GMIR | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_missing_models` |
| D12 | BALLOT (llvm.amdgcn.ballot) in GMIR | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_missing_models` |
| D13 | G_AMDGPU_BUFFER_LOAD in GMIR | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_missing_models` |
| D14 | Volatile, atomic, fence, barrier or unknown memory effect on the path | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_retained_effects` |
| D15 | Trusted import boundary | REQUIRED | NOT RUN | `docs/phase211/checked-expansion.md#trusted-mir-import-boundary` |
| D16 | Other pure integer MIN3/MAX3, MED3, bit scan or multiply target opcode | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_missing_models` |

### Stage E

| ID | Case | Expected | State | Primary check |
| --- | --- | --- | --- | --- |
| E01 | Identical valid application requested again | REUSE | NOT RUN | `test_extension_reuse.Production.test_cache_modes` |
| E02 | Incompatible application of the same generic theorem | NO_REUSE | NOT RUN | `test_extension_reuse.Production.test_dependency_keys` |
| E03 | Compare cache enabled and disabled | IDENTICAL | NOT RUN | `test_extension_reuse.Production.test_cache_modes` |
| E04 | Compare isolated cold and warm runs | IDENTICAL | NOT RUN | `test_extension_reuse.Production.test_cache_modes` |
| E05 | Independent strict replay with proof and chunk caches absent | ACCEPTED | NOT RUN | `test_extension_reuse.Production.test_strict` |
| E06 | Selected MIR versus GMIR with identical value arithmetic | NO_REUSE | NOT RUN | `test_extension_reuse.Production.test_selected_isolation` |
| E07 | Trace theorem versus application identity | REQUIRED | NOT RUN | `test_extension_reuse.Production.test_binding` |
| E08 | Drop an extension from evidence and reseal every dependent file | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_omission` |
| E09 | Substitute generic evidence after normalization of SMIN3 | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_generic_substitution` |
| E-T01 | Inconsistent extension identifier | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| E-T02 | Inconsistent extension version | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| E-T03 | Inconsistent model digest | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| E-T04 | Inconsistent required operation set | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| E-T05 | Inconsistent CPU | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| E-T06 | Inconsistent wave size | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| E-T07 | Inconsistent target features | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| E-T08 | Inconsistent representation stage | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| E-T09 | Inconsistent original target opcode | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| E-T10 | Inconsistent semantic lowering identity | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| E-T11 | Inconsistent entry policy | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| E-T12 | Inconsistent observation policy | REPLAY_REJECTED | NOT RUN | `test_extension_reuse.Production.test_tampering` |

### Stage F

| ID | Case | Expected | State | Primary check |
| --- | --- | --- | --- | --- |
| F01-s16 | Nested signed minimum to signed MIN3 | PROVED | NOT RUN | `test_smin3.Baseline.test_function_limit` |
| F02-s16 | Reverse transformation | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F03-s16 | Permuted operands | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F04-s16 | Surrounding generic arithmetic | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F05-s16 | Incorrect operand substitution | REFUTED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F06-s16 | Incorrect signedness | REFUTED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F07-s16 | Poison-producing input | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F08-s16 | Independent undef uses | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F09-s16 | Shared frozen input | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F10-s16 | Multiple uses of one SSA definition | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F11-s16 | One undefined register read twice | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F12-s16 | One undefined register read twice with wrong bound | REFUTED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F13-s16 | Shared freeze incorrectly split | REFUTED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F14-s16 | Mixed to mixed commutation | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F15-s16 | Poison incorrectly introduced | REFUTED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F01-s32 | Nested signed minimum to signed MIN3 | PROVED | NOT RUN | `test_smin3.Baseline.test_function_limit` |
| F02-s32 | Reverse transformation | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F03-s32 | Permuted operands | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F04-s32 | Surrounding generic arithmetic | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F05-s32 | Incorrect operand substitution | REFUTED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F06-s32 | Incorrect signedness | REFUTED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F07-s32 | Poison-producing input | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F08-s32 | Independent undef uses | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F09-s32 | Shared frozen input | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F10-s32 | Multiple uses of one SSA definition | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F11-s32 | One undefined register read twice | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F12-s32 | One undefined register read twice with wrong bound | REFUTED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F13-s32 | Shared freeze incorrectly split | REFUTED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F14-s32 | Mixed to mixed commutation | PROVED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F15-s32 | Poison incorrectly introduced | REFUTED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F-B01 | Wrong architecture | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_refusals` |
| F-B02 | Unsupported CPU | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_refusals` |
| F-B03 | Unsupported wave configuration | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_refusals` |
| F-B04 | Unknown G_AMDGPU opcode | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_refusals` |
| F-B05 | Unsupported width | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_refusals` |
| F-B06 | Unsupported flags | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_refusals` |
| F-B07 | Unexpected implicit operands | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_refusals` |
| F-B08 | Missing target information | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_refusals` |
| F-B09 | Incorrect selected-stage declaration | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_refusals` |
| F-B10 | Missing compiler identity where required | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_capture_refusals` |
| F-B11 | Untrusted compiler identity where required | UNSUPPORTED | NOT RUN | `test_smin3_expansion.Boundaries.test_capture_refusals` |
| F16 | Real RegBankCombiner pair for each width | REQUIRED | NOT RUN | `test_smin3.Baseline.test_regbank_combiner` |
| F17 | Independent function claims | REQUIRED | NOT RUN | `test_smin3_expansion.Production.test_function_claims` |
| F18 | Rename functions and virtual registers in a proof and a refutation | IDENTICAL | NOT RUN | `test_smin3_expansion.Production.test_renamed` |

### Stage G

| ID | Case | Expected | State | Primary check |
| --- | --- | --- | --- | --- |
| G01 | lake build | REQUIRED | NOT RUN | `lean / lake build` |
| G02 | tests/no_fuzzing.py | REQUIRED | NOT RUN | `gate / tests/no_fuzzing.py` |
| G03 | test_families | REQUIRED | NOT RUN | `test_families` |
| G04 | test_semantic_profiles | REQUIRED | NOT RUN | `test_semantic_profiles` |
| G05 | test_region_alignment.Evaluator | REQUIRED | NOT RUN | `test_region_alignment.Evaluator` |
| G06 | Dedicated semantic extensions | REQUIRED | NOT RUN | `test_amdgpu_gmir` |
| G07 | Dedicated v3 contract | REQUIRED | NOT RUN | `test_contract_v3` |
| G08 | Target dependency tracking | REQUIRED | NOT RUN | `test_contract_v3.Contracts.test_provenance` |
| G09 | Target-specific semantic lowering | REQUIRED | NOT RUN | `test_smin3_expansion.Boundaries` |
| G10 | Mixed GMIR | REQUIRED | NOT RUN | `test_smin3_expansion.Production` |
| G11 | Cache isolation | REQUIRED | NOT RUN | `test_extension_reuse.Production.test_cache_modes` |
| G12 | Replay tampering | REQUIRED | NOT RUN | `test_extension_reuse.Production.test_tampering` |
| G13 | AMDGPU MIN3 | REQUIRED | NOT RUN | `test_smin3` |
| G14 | Full applicable light matrix | REQUIRED | NOT RUN | `test / all light groups` |
| G15 | Full applicable heavy matrix | REQUIRED | NOT RUN | `test / all heavy groups` |
| G16 | Register every new test in the CI matrix | REQUIRED | NOT RUN | `test / docs/phase211/accept.py --check` |
| G17 | Historical AMDGPU corpus | COMPARE | NOT RUN | `test_phase211.Corpus.test_historical_pairs` |
| G18 | Historical AMDGPU Legalizer workloads | COMPARE | NOT RUN | `test_phase211.Legalizer.test_workloads` |
| G19 | Historical proof and refutation retention | REQUIRED | NOT RUN | `test_phase211.Comparisons.test_claim_changes` |
| G20 | Soundness and replay | REQUIRED | NOT RUN | `test_extension_reuse.Production.test_strict` |
| G21 | Generic-only GMIR and both selected profiles | REQUIRED | NOT RUN | `test_selected.Production` |
| G22 | Paired performance and coverage | COMPARE | NOT RUN | `test / paired cold and warm reports` |
