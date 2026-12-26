# Pre-ISel verification acceptance

**H fails acceptance. Release is BLOCKED.** All four coverage targets were missed.
The post-Close benchmark, merge and [source audit](https://github.com/lialan/lean-gmir/actions/runs/51815135920/job/160218305690) passed.
The regression matrix passed 15 of 16 shards. [Test (2) failed](https://github.com/lialan/lean-gmir/actions/runs/51815135920/job/160218305828).
The 1,613 accepted function replays are observations of the measured product.
They cannot certify the local trunk or clear the open MIR identity and evidence review.

[Release ledger](results-H.json) · [Full metrics](metrics-H.tsv) · [Every function](functions-H.tsv) · [Limitations and reproduction](limitations.md) · [Rebuild the tables](report-H.md)

## Which product was measured

| Role | Commit | Evidence |
| --- | --- | --- |
| H trunk baseline | `797097b7a93b1dbb93abddc0884b7fa47f0edfa3` | Accepted local Close tree `611625a874ff7b9ff41d1191f7992d80840e493a`. Matching CI table and performance deltas **CI pending**. |
| Stage A pre-extension product | `faded12fe4f2ccd8439f9463619d4c1fb6f3ca89` | [Frozen identity](baseline.md). Both CI summaries give `identity.baseline=false`. Absolute before/after deltas **CI pending**. |
| Stage A inventory | `ac1f3b39502bcf491fcd8046c313b309c5101e0a` | The [ledger](coverage.json) fixes inputs, classifications, thresholds and retained obligations. |
| Post-G comparison | `d51f03aa62f0bcc9ec8349a75866403fa717583d` | [51797979425, attempt 1](https://github.com/lialan/lean-gmir/actions/runs/51797979425). Benchmark passed, workflow failed. |
| Post-Close measurement | `ae9f5c8f204cb16f5a9b40b9e4372ed2c43af6db` | [51815135920, attempt 1](https://github.com/lialan/lean-gmir/actions/runs/51815135920). All 16 parts and the merge passed. |
| Accepted Close publication | `9207b3c6cc4a4bc4195f27bea1d2c64583a1c03e` | Skipped CI. Its measured parent and this commit share tree `81fa567d67259ff4677af0b5e0b0843b3d035177`. All benchmark parts began after publication. |

All new numbers below refer to the measured parent. Post-G is the observed comparator.
Neither supplied table matches the H trunk or the Stage A product by checker and search digests.
The planning snapshot supplies no baseline. See `baselines`, `integratedCommits` and
`measurement` in the [release ledger](results-H.json) for separate source identities,
tool hashes, artifact digests and the original CI populations.
LLVM is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`, Lean is 4.37.0.
Both measurements use the same CI compiler binaries. The capture build has separate hashes.

The [freeze test](../../tests/test_preisel.py) pins every byte of the Stage A
`coverage.json`. The [H ledger](results-H.json) contains the complete release
version, including every frozen field except the two pending placeholders
for stages and measurements. [Verify and export it](report-H.md#assemble-the-release-ledger)
as `coverage.json` for run 51815135920, attempt 1. The export rechecks all
four shortfalls and the 31 opcode verdict or scope mismatches from the
repository tables. CI supplied the two source tables. H derived this report
offline. No H artifact has been published.

## Release criteria

PASS requires positive evidence. FAIL records a measured miss. BLOCKED records a missing prerequisite.
NOT RUN denotes an unexecuted check. A missing CI result earns no acceptance credit.

| Section 11 duty | State | Basis |
| --- | --- | --- |
| All mandatory packages pass | FAIL | B, expanded C, D and E miss mandatory results. A, F and G lack complete evidence. |
| 100% independent strict replay of new and retained claims | BLOCKED | Benchmark **PASS** for 1,613/1,613 including all 18 retained and all 66 additional decisions. No complete all-package claim and replay inventory for this release. |
| Zero loss under identical contracts | BLOCKED | No lost or reversed decision among 1,547 common claims. **Zero** common claims have equal contract hashes. Neither exact baseline has a matching table. |
| Zero incorrect proofs or refutations | BLOCKED | [24 proofs and 27 refutations](limitations.md#decisions-with-and-without-a-frozen-expectation) matched frozen expectations. Another 1,538 proofs and 24 refutations have no prescribed verdict. Strict replay alone cannot validate import. Repair `51713299854` is unpublished with MIR identity and evidence findings. |
| Zero fuzzing | BLOCKED | The [source and CLI subprocess audit](limitations.md#measured-workflow) passed on `ae9f5c8f`. The release candidate still needs its own audit against the [formal discovery inventory](../zero-fuzzing.md). |
| No unexplained regression | FAIL | Two load verdict changes and a sustained `legalizer/before/verifyPeakKiB` increase failed the Phase 2.11 comparison. |
| No new timeout or OOM on previously decided mandatory cases | BLOCKED | Both runs completed [all 100 comparisons with frozen expectations](limitations.md#costs-on-frozen-expectations), including the same 51 function decisions. The complete mandatory trunk comparison and repeated resource checks are missing. |
| Full CI and source audit pass | FAIL | The measured audit passed. One of 37 groups failed in regression shard 2. A passing candidate workflow is CI pending. |
| All known limitations with reproducers | BLOCKED | [Limitations](limitations.md) links the stage records, all 3,140 undecided changed rows, historical differences, the failed job and evidence gaps. The supplied runs do not establish completeness across the full matrix. |

### Evidence still required

* **Coverage fails under the current contract.** The four thresholds together
  require at least [2,207 additional primary decisions](limitations.md#what-still-prevents-release),
  including at least 1,692 currently UNSUPPORTED. At least 388 decisions must
  come from rows with no usable observation or a prohibited effect. At least
  [1,524](limitations.md#remaining-work-on-rows-with-observations) must come
  from rows with two printed observation lists. These separate bounds each
  allow the entire miss budget. Counting restricted rows and filtered
  `NO_GMIR_CHANGE` rows together, [at least 584 of 786](limitations.md#combined-effect-on-the-four-targets)
  need function decisions, including 488 of 531 integer rows. The observation
  rule requires a user decision. Even [48 bitwise comparisons](limitations.md#integer-target-and-the-observation-rule)
  without flags or effects exceed the entire integer allowance of 43 misses.
  Equal graphs need a checked function claim and corresponding strict replay
  before they can earn credit. Even outside those two groups, at least
  [621 decisions](limitations.md#single-block-changes-with-physical-outputs)
  are needed on single-block inputs with physical output copies and no
  target opcode or intrinsic.
  H retains all inputs, thresholds, refusals and full-function obligations.
* **Expanded C fails.** [Obligation results](limitations.md#expanded-opcode-obligations)
  cover 16 opcodes, 26 triplets and four companions. The first missed duty
  is G1-R at K=6107. Of the 43 duties outside the original CI check,
  12 meet their frozen outcomes and 31 fail. [By opcode](limitations.md#which-opcode-obligations-ci-enforces),
  nine have a real pass proof and eight meet every assigned outcome.
  SMIN3 has both real proofs but lacks both required refutations. Require
  the full list, the specified refusal levels, both operand extension facts,
  [separate MAD sum and carry checks](limitations.md#which-target-result-reaches-the-return),
  and a real pass proof for every opcode. The
  [local fixture check](report-H.md#reproduce-the-addendum-pass-inputs)
  reproduced all 12 real addendum pairs byte for byte. CI proved two of them.
  Only [three primary changes](limitations.md#addendum-operations-in-the-primary-benchmark)
  contain an addendum opcode and have recorded observations on both sides.
* **Regression fails.** [The two load changes and peak RSS increase](limitations.md#failed-regression-and-missing-evidence)
  require a reviewed resolution and a successful matrix on the candidate.
  The [local fixture comparison](report-H.md#compare-the-two-load-captures)
  matches all four machine function documents but finds a different Wave32
  attribute in the embedded IR. The actual Phase 2.11 CI inputs remain unconfirmed.
  The separate MIR identity and evidence repair has no accepted result here.
* **Comparable measurements are blocked.** CI must identify the trunk baseline
  and candidate by revision, checker and search digests. On identical inputs
  compare full v3 contracts, entry conditions, observations, extension and
  proof dependencies. Bind each retained or new claim to its strict replay.
  Record at least three independent same-machine runs under the same budgets,
  with uncached, cold and warm results, hits and misses by key, elapsed time,
  timeouts and OOMs. No aggregate or printed assumption establishes identity.
  Require a successful source audit and complete matrix on that same candidate.
  The [current CI collection](limitations.md#what-a-repeat-of-the-benchmark-can-measure)
  provides one uncached observation per row on one revision.

## Frozen populations

| Population | Total | Changed, unfiltered | Unchanged | Invalid | Noncomparable | Integer | Fixed vector | Exact FP | Ordinary memory and pointer |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| gfx1250 primary | 5299 | 4098 | 1137 | 6 | 58 | 2171 | 1419 | 643 | 954 |
| ↳ LLVM | 5284 | 4086 | 1134 | 6 | 58 | 2171 | 1407 | 639 | 942 |
| ↳ Kernels | 15 | 12 | 3 | 0 | 0 | 0 | 12 | 4 | 12 |
| History | 771 | 516 | 254 | 0 | 1 | 234 | 124 | 165 | 109 |
| Opcode cases | 78 | 72 | 0 | 0 | 6 | 60 | 9 | 12 | 0 |
| Opcode companions | 4 | 4 | 0 | 0 | 0 | 1 | 0 | 3 | 0 |
| Opcode misses | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| Opcode upstream | 89 | 61 | 28 | 0 | 0 | 47 | 10 | 14 | 0 |

Divide function PROVED plus function REFUTED with accepted strict replay by
the frozen changed denominator in each column. Always publish the unfiltered
rate alongside the filtered rates. A zero denominator has no rate. Count each
row once per applicable column. Keep UNKNOWN, UNSUPPORTED, INVALID_INPUT,
NO_GMIR_CHANGE, NO_COMPARABLE_GMIR, local results and failures visible.
A refusal can meet a boundary duty but contributes no decision. A decision
that contradicts a frozen expectation fails CI and earns no coverage credit.

All claims use [forward refinement](scope.md#claim-boundary) under ComparisonContract/v3,
`gmir-v1`, `gmir-entry-v2` and one sequential context of at most one wave.
Every access requires `memory-interference:no-other-agent`. The [assumption counts](limitations.md#reported-function-assumptions)
match all 281 post-G and 282 post-Close claims with printed memory operands.
K=138 is the only new proof with this assumption.
No other agent changes bytes read or observes intermediate states.
Global and LDS memory retain their visibility.
See [execution scope](../verification-scope.md). Neither concurrency nor LLVM pass correctness follows.

## Decisions and thresholds

Primary unfiltered coverage rose from 1,238/4,098 (30.21%) to **1,301/4,098 (31.75%)**.
All 63 additional primary decisions are proofs. Filter gains overlap.

| Primary filter | Post-G | Post-Close P + R | Post-Close filtered | Unfiltered | Target | Minimum | Shortfall | State |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Integer | 859/2,171 | 899 + 12 | 911/2,171 (41.96%) | 1,301/4,098 | 98% | 2,128 | 1,217 | FAIL |
| Fixed vector | 504/1,419 | 553 + 1 | 554/1,419 (39.04%) | 1,301/4,098 | 95% | 1,349 | 795 | FAIL |
| Exact FP | 116/643 | 108 + 8 | 116/643 (18.04%) | 1,301/4,098 | 90% | 579 | 463 | FAIL |
| Ordinary memory and pointer | 274/954 | 285 + 0 | 285/954 (29.87%) | 1,301/4,098 | 90% | 859 | 574 | FAIL |

| Population | Post-G unfiltered | Post-Close unfiltered | Integer | Fixed vector | Exact FP | Ordinary memory and pointer |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| LLVM | 1,238/4,086 | 1,301/4,086 | 911/2,171 | 554/1,407 | 116/639 | 285/942 |
| Kernels | 0/12 | 0/12 | — | 0/12 | 0/4 | 0/12 |
| History | 255/516 | 258/516 | 203/234 | 53/124 | 12/165 | 45/109 |
| Opcode cases | 30/72 | 30/72 | 22/60 | 0/9 | 8/12 | — |
| Companions | 3/4 | 3/4 | 0/1 | — | 3/3 | — |
| Misses | 0/2 | 0/2 | — | — | 0/2 | — |
| Upstream | 21/61 | 21/61 | 11/47 | 7/10 | 10/14 | — |
| Phase 2.7 Legalizer | 369/820 | 421/820 | 408/768 | 210/404 | 3/4 | 10/46 |
| Phase 2.8 memory | 153/403 | 153/403 | — | 70/248 | — | 153/392 |

The four filter columns show post-Close decisions. Both runs have 108 proofs
and eight refutations on the 639 LLVM exact FP changes. The four additional
kernel changes in that filter remain undecided, giving 116/643 overall.

The last two rows are views of existing LLVM Legalizer inputs from the
[56-file](../phase27/workloads.py) and [17-file](../phase28/workloads.py) registries.
Their totals are 1,058 and 701 functions, including unchanged and noncomparable rows.
History keeps the 81 archived pairs on their recorded targets.
No population is added to the primary numerator.

### Primary by pass

P and R denote function PROVED and REFUTED. Local P/R denotes REGIONS_PROVED and REGIONS_REFUTED.
Invalid and same denote product INVALID_INPUT and NO_GMIR_CHANGE on structurally changed rows.
NO_COMPARABLE_GMIR and tool errors are zero throughout this table.

| Boundary | Post-G decisions | Post-Close unfiltered | P | R | UNKNOWN | UNSUPPORTED | Invalid | Local P/R | Same |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| amdgpu-prelegalizer-combiner | 183 | 186/317 | 172 | 14 | 30 | 100 | 0 | 0/1 | 0 |
| legalizer | 795 | 855/2,005 | 854 | 1 | 181 | 955 | 10 | 0/0 | 4 |
| amdgpu-postlegalizer-combiner | 115 | 115/202 | 111 | 4 | 11 | 76 | 0 | 0/0 | 0 |
| amdgpu-reg-bank-select | 0 | 0/20 | 0 | 0 | 0 | 8 | 0 | 0/0 | 12 |
| reg-bank-select | 23 | 23/223 | 23 | 0 | 11 | 157 | 1 | 0/1 | 30 |
| amdgpu-reg-bank-select,amdgpu-reg-bank-legalize | 92 | 92/1,189 | 91 | 1 | 42 | 861 | 6 | 12/7 | 169 |
| amdgpu-reg-bank-legalize | 7 | 7/38 | 7 | 0 | 6 | 16 | 0 | 0/3 | 6 |
| amdgpu-regbank-combiner | 22 | 22/72 | 22 | 0 | 0 | 50 | 0 | 0/0 | 0 |
| amdgpu-global-isel-divergence-lowering | 1 | 1/29 | 1 | 0 | 0 | 28 | 0 | 0/0 | 0 |
| legalizer,amdgpu-prelegalizer-combiner | 0 | 0/2 | 0 | 0 | 0 | 2 | 0 | 0/0 | 0 |
| localizer | 0 | 0/1 | 0 | 0 | 0 | 1 | 0 | 0/0 | 0 |
| **Primary** | **1,238** | **1,301/4,098** | **1,281** | **20** | **281** | **2,254** | **17** | **12/12** | **221** |

## Performance and replay

[Full results by pass, family, target opcode, shape and type](metrics-H.tsv) pair both runs
and give each nonempty filter beside the unfiltered denominator and numerator.
For each key the table also separates unchanged, invalid and noncomparable
inputs from changes, and reports costs for common and newly decided changes.
The [method](report-H.md) defines key membership, missing values and timing.
The [function table](functions-H.tsv) retains both command costs and the
contract hash of each function decision in each run. The [offline check](report-H.md#check-replay-costs-and-contract-hashes)
reconciles claim counts and replay times without the CI archives.
The 11,602 rows form 5,801 post-G and post-Close pairs with matching
denominators. These include 229 pass pairs, 2,269 family pairs, 328 target
opcode pairs, 2,797 type pairs, 111 shape pairs and 67 population totals
or subsets. Each count includes the applicable filters and structural groups.
Neither run measures `797097b7`. **All 5,801 trunk comparisons are CI pending.**

The following are per-command wall times in milliseconds and maximum RSS in KiB.
Sums span parallel workers. The median averages the middle pair and p95 uses nearest rank.

| Commands | Count | Sum | Median | p95 | Peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Post-G verify, primary changed | 4,098 | 25,414,190 | 380 | 11,460 | 11,348,768 |
| Post-Close verify, primary changed | 4,098 | 18,281,260 | 390 | 10,840 | 11,353,644 |
| Post-G replay, primary changed | 4,098 | 5,609,730 | 300 | 3,940 | 11,350,208 |
| Post-Close replay, primary changed | 4,098 | 5,901,410 | 300 | 3,900 | 11,352,840 |
| Post-G replay, primary claims only | 1,238 | 4,748,600 | 2,930 | 5,280 | 11,350,208 |
| Post-Close replay, primary claims only | 1,301 | 5,001,650 | 3,020 | 5,220 | 11,352,840 |
| Post-G verify, all rows | 6,243 | 28,889,980 | 360 | 9,040 | 11,348,768 |
| Post-Close verify, all rows | 6,243 | 20,993,760 | 350 | 8,990 | 11,353,644 |
| Post-G replay, all rows | 6,243 | 7,083,840 | 290 | 3,830 | 11,350,208 |
| Post-Close replay, all rows | 6,243 | 7,408,870 | 290 | 3,790 | 11,352,840 |
| Post-G replay, all claims only | 1,547 | 5,681,790 | 2,940 | 5,050 | 11,350,208 |
| Post-Close replay, all claims only | 1,613 | 5,958,940 | 3,020 | 5,060 | 11,352,840 |
| Post-Close verify, newly decided rows | 66 | 535,610 | 4,960 | 9,490 | 1,678,264 |

The 66 new proofs come from three groups. Each row below compares the same
inputs across runs. The last column counts strict replay of the new claims.
All times are sums in milliseconds.

| Population and pass | Post-G result | Post-Close proofs | Post-G verify | Post-Close verify | Post-Close replay |
| --- | --- | ---: | ---: | ---: | ---: |
| Primary Legalizer | UNSUPPORTED | 60 | 29,030 | 500,760 | 185,000 |
| Primary PreLegalizerCombiner | UNKNOWN | 3 | 461,910 | 16,400 | 8,920 |
| History PreLegalizerCombiner | UNKNOWN | 3 | 276,640 | 18,450 | 9,810 |

The 4,525 accepted replays comprise 1,613 function decisions, 1,398 rows
with ValueSlice scope and 1,514 rows with no reported scope.
All 1,718 rejected replays concern nonclaims.
Across populations 60 UNSUPPORTED and 6 UNKNOWN became PROVED.
The six former UNKNOWNs are shift-chain changes in LLVM and history.
Two UNSUPPORTED became UNKNOWN. No other verdict changed.
The [diagnostic comparison](limitations.md#changes-in-the-first-blocker)
also finds 58 changes to the first blocker without a verdict change.
Of the 66 new proofs, 65 previously replayed a ValueSlice. Only K=138
changed from rejected replay to accepted replay.
Across the 1,547 common decisions, including the 18 retained outcomes (7 P, 11 R),
the only differences in the merged rows are the contract hash and command costs.
All 1,547 contract hashes differ between runs. Within each run, six pairs of
decided rows have the same inputs at different pass boundaries. The 1,613
post-Close replays cover [1,607 distinct function contract hashes](limitations.md#contract-identity).
The tables preserve both input hashes, printed
observations, direction and reported assumptions, but omit the contract bodies.
For example K=5712 goes from `8c926f31…` to `43f0f332…`.
The [dependency breakdown](limitations.md#contract-identity) finds no registered
target operation on either side of 1,474 common decisions, including K=5712.
Even those contracts bind the installed registry and both target profiles.
Comparing the full contracts, observations, admissible entries and semantic dependencies
remains necessary before treating claims as identical.

The benchmark ran `--no-cache` once per row per product.
Cold and warm behavior, proof reuse rate, elapsed time of the parallel workflow
and three independent same-machine, same-budget timings are **CI pending**.
The common primary verification median rose from 4,755 to 4,985 ms and p95 from 12,350 to 12,920 ms.
The primary verification sum fell by 7,132,930 ms. **Twelve comparisons
that remained undecided account for the entire decrease** and offset an
increase of 30,630 ms on the other 4,086. These twelve took at least ten
minutes each after G. This is a descriptive cut on elapsed time only.
All rows remain in the reported costs and coverage.

| Primary changes | Rows | G verify ms | Close verify ms | G replay ms | Close replay ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Decided in both | 1,238 | 9,756,250 | 9,679,590 | 4,748,600 | 4,807,730 |
| Newly decided | 63 | 490,940 | 517,160 | 23,090 | 193,920 |
| Undecided in both | 2,797 | 15,167,000 | 8,084,510 | 838,040 | 899,760 |

These sums include replay attempts on nonclaims. See the [individual costs](limitations.md#long-verification-and-replay-commands)
and the [reconciliation](report-H.md#regenerate-the-two-tables).
No benchmark row reported a process timeout or OOM. Internal proof limits remain visible.
Neither a general speedup nor the cause of the separate Phase 2.11 failure follows.

## Package checks

| Package | State | Observed evidence and remaining duties |
| --- | --- | --- |
| [A](baseline.md) | BLOCKED | 6,243 IDs, sources, both input hashes, classes, expectations and measured verdicts reconcile. All nondecisions have a first blocker. CI for the frozen product and full capture reproduction remains unconfirmed. |
| [Bint](limitations-Bint.md), [Bvec](limitations-Bvec.md) | FAIL | Both thresholds missed. The historical `ushlsat_and_2` and its primary counterpart replayed REFUTED. All 15 retained shift outcomes match. See the [six origins](limitations.md#history-and-retained-outcomes). Full positive, negative flag, mask, saturation, poison, shared-choice and nonregression evidence remains required. |
| [C](limitations-C.md) | FAIL | Original CI check PASS for all 8 opcodes, 12 triplets and three shift companions. [Expanded cases](limitations.md#expanded-opcode-obligations) miss 22 core decisions, eight boundary scopes and `wide-P`. Isolation, bridges, composition, cache and tampering need complete matrix evidence. |
| [Dfp](limitations-Dfp.md), [Dround](limitations-Dround.md) | FAIL | Exact FP threshold missed. CI pending for complete operation pairs, forbidden FMA and signed-zero counterexamples, NaN, mode, denormal, rounding and flag controls and independent exact arithmetic checks. Approximate math remains separate. |
| [E](limitations-E.md) | FAIL | Memory threshold missed. K=3210–3212 preserve all three packed-store proofs with strict replay and explicit interference. CI pending for complete cross-region proofs, address, extension, byte, alignment, packing and mask mutants, object and alias obligations and effect refusal controls. |
| [F](results-F.json) | BLOCKED | The benchmark cannot confirm the named multi-region, branch, simultaneous PHI and loop pairs, predecessor, initialization, preservation, exit, cache, rejection and complete replay controls. |
| [G](results-G.json) | BLOCKED | [Assumptions](limitations-G.md) documented. CI pending for real folds and both signs for workitem X and static LDS size, unknown ID, EXEC, lane and convergence controls. |
| [Close](limitations-Close.md) | BLOCKED | The measured parent includes the Close changes. The local trunk lacks a matching CI measurement. |
| H | FAIL | All four thresholds and the expanded opcode check fail. The workflow has an unresolved regression. The [remaining evidence](#evidence-still-required) is required for release. |

Detailed stage obligations and earlier evidence remain in the [stage index](results-Close.json).
No earlier NOT RUN or CI pending field counts as a successful execution.
