# Phase 2.9 release evidence

**BLOCKED. CI pending.** The release condition is **READY FOR 2.10** only after all mandatory
subcases, forms, demonstrations, strict replays and Phase 2.9 findings are closed.
The [review register](#resolved-deferred-findings) maps each finding to its change in this patch.
The current CI results and strict replay fraction are pending. Workload and cost measurements
are incomplete. No later phase or publication is authorized by this record.

## Revision and scope

| Identity | Revision or source |
| --- | --- |
| Published main at the P0 replacement | `fb9ab88c438166e2331d4cbee427531ddc395bcb` |
| Accepted P0 import | `c7949c0dbbdaacf70419ba324362de8b2a9f11be` adds the CI workflow relative to that tree |
| [Phase 2.8 delivery](../phase28/acceptance.md) | `d38b839772fdbca164bf436d075e31f25f0144ea` |
| Phase 2.9 freeze base | `c7b6d980c8b2b49da5d8336c82a0f115148454dc` |
| D integration base | `78fa1a8f9cbdf6036d05abd098d2de3dc2ff97d7` |
| Release stage base | `46559b6a3a8346329d2f376d517ccc43d2e6aedf` |
| Candidate | That base plus the paths in `.build/phase29/Release.files`. The driver assigns the commit after review. |
| Checker dependencies | `3626e106866a892f33641fae49f10e962333fe0eaaa1e4d17bacf4cec4f281c1` from `integration/proof.py` |
| Tools | [Lean 4.37.0](../../lean-toolchain), commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, [Lake manifest](../../lake-manifest.json), Python 3.13 |
| LLVM and arithmetic | [Model and capture revisions](README.md#identity), [binary and input SHA-256](targets.json), [arithmetic audit](assets.md) |

The published P0 tree already contains floating-point work. The review therefore starts at the freeze as well as
comparing the published tree and the preceding release with the stage base.
The three comparisons include parallel work. The nine stage commits below identify the phase changes.
For each GitHub run, download `phase29-<run_id>-<run_attempt>` from the workflow.
Use `logs/jobs-<shard>`, the group logs, `claims/`, `measurements/` and the generated `ledger.json`
to identify the candidate, tests and results. A draft in the tree alone supplies no acceptance evidence.
`29D11.other_target` is archive only. The AArch64 pair has frozen identities and no execution claim.


| Package | Accepted trunk changes | IDs | Subcases | Evidence and scope |
| --- | --- | ---: | ---: | --- |
| G | `f5381fa` | 5 | 23 | [Freeze](README.md), formats and refusals, arithmetic prerequisites, history and sequential interface |
| A | `cc67864`, `3b64dd5` | 12 | 36 | [Bits and allowed NaNs](formats.md), [rounding and environment](environment.md) |
| B | `e7cbf3d`, `09865d8` | 13 | 49 | [Comparisons and arithmetic](arithmetic.md), [fusion, extrema and second uses](fused.md) |
| C | `aa691ff`, `007d8cf` | 15 | 58 | [Conversions](conversions.md), [flags and E](fastmath.md), branch facts |
| D | `df4afe4`, `565c938` | 13 | 50 | [Lanes and memory](vectors-memory.md), reference checks, pass captures, replay and regression |

The G, Acore, A, Bcore, B, Ccore, C and Dcore gate logs record successful groups on their respective revisions.
D's last log records 398 main groups and two of 147 heavy groups with no failures, then 145 unrun groups.
The CI-only decision supersedes that run. The later stage base includes versioned contracts and replay changes.
No archived checker identity below matches it.

## How to read the ledger

The [Phase 2.7 registry](../phase26/coverage.json) points through `floatingPoint` to the
[one ledger](ledger.json), [forms](forms.json), [capture inventory](captures.json) and production tables.
The static audit matched the assignment and `freeze.REQUIRED` in order for all 58 IDs and by name for all 216 subcases.
The original unittest references occur in the saved D job list. Release adds
[the pass and demonstration test](../../tests/test_float_release.py) to the floating-point family.
CI discovers the modules through [the matrix](../../tests/matrix.py). A skipped test supplies no evidence.

- `items` retains the original package status, expectation, kind and evidence for each subcase.
  G through C record 166 earlier passes. D retains 50 NOT RUN entries for the incomplete final run.
  `release.groups` gives the current result separately. CI pending covers each group and demonstration.
- `archiveCounts` reports observed function statuses for a subcase, including every linked control.
  Multiple cases can refer to one observation. Never sum these counts across cases.
  Each requested P or R has a matching historical function result and accepted replay, including the
  separate pass captures for 29D11. There are 176 such subcase and direction requirements.
  An expected refutation succeeds only with a reachable target behavior outside the full source set.
- For the historical join, use `accept.expected()` with the module and function, then use
  `release.archive.batches` for the directory, snapshot hashes in source and target order, elapsed seconds
  including strict replay and actual counts. The suffix distinguishes shards.
  Read `out/report.json` for triple, subtarget, reason, theorem, assumptions and witness,
  `out/evidence/*/manifest.json` for dependencies and `strict.json` for the independent result.
  The Release workspace also has the expanded join in `.build/phase29/Release-observations.json`.
  Its `refs` index the `rows` array. The original archive remains the source of the claims.
- `D-gate.jk2CMVDo/claims` is an earlier, unsuccessful regression. Its 57 indexed batches cover
  1,924 required keys with 895 PROVED, 725 REFUTED and 304 UNSUPPORTED.
  All 1,620 claims matched the saved strict verdict, theorem and witness. The refused
  `trip_to_empty_branch` has no evidence. Including auxiliary rows there were 973 proofs and
  776 refutations, all with accepted replay under the same earlier checker.
  The interrupted `D-gate.8q9bTX6u/claims` has 183 required keys and 289 total claims under
  `6733c4685ab50ce4ece053d16b18a9b993eb961c7ce2cda1a5bfd7017b03735a`.
  Neither run supplies a current replay percentage.
- The named production table requires 1,620 formal results and [targets.json](targets.json)
  specifies another 12 in separate invocations. Ten of those are AMDGPU results in the CI matrix.
  Two are retained AArch64 expectations outside the AMDGPU regression decision.
  Include every additional formal result, including the frame regressions, in the
  strict denominator, including any without a replay. The required fraction is 100%.
  No current numerator is available. The driver-only `D-ledger.json` target of
  [accept.py](accept.py) was never produced by the interrupted run.
- Of 866 frozen forms, 822 remain mandatory, 33 ambiguous, nine version-inapplicable with pin evidence
  and two deferred. The 7,470 legalizer records cover 830 forms on nine subtargets.
  D's `D-forms.log` records MachineVerifier, projection and Lean typing of the 822 programs.
  The earlier reports have P and R occurrences of all 32 opcodes. Neither count establishes
  a function theorem for every form or every flag and environment combination.
  Keep all `openForms` limitations visible. In particular, the widened bf16 paths with
  intermediate flushes still need a contract before any claim relying on those flushes.

## Section E and safety

[The boundary classifier](../../integration/float_boundary.py) and
[the flag contract](fastmath.md#approximate-operations-section-e) cover reciprocal, reciprocal square root,
exp2, log2, sin and cos, including the AMDGPU spellings.
Without a complete accuracy and input contract there is no numerical permission to prove a replacement.
The 38 E entries of `test_fastmath.Production.test_section_e` were all UNSUPPORTED in the indexed archive.
`test_region_fastmath.Boundary` checks the opcode partition, refusals and environment effects.
`test_float_env.Environment.test_strict_and_dynamic` covers strict and dynamic modes.
P0 removed the earlier generated inputs and search by trial. [Formal discovery](../zero-fuzzing.md)
records their replacements. The current evidence uses named regressions, theorems and checked finite domains.

The [historical pair](vectors-memory.md#the-historical-pair) has ambiguous `s16` lanes in both directions.
The old report assumed f16 and required `0x7c01` to become `0x7e01`. Retaining the original NaN is permitted.
With an explicit f16 or bf16 type the copy refines the round trip. Reversing the transformation admits
extra encodings. F01 retains the original refusal and the historical explanation.

[Sequential scope](../verification-scope.md) applies to every memory example here.
No other agent changes the bytes read or observes intermediate states.
The evidence identifies this condition as `memory-interference:no-other-agent`.
A single source execution must explain the observed registers, vector elements and final bytes together.
Address space alone gives no privacy. Volatile, atomic, barrier, fence and unknown effects prevent a verdict.

## Commands and evidence locations

Run commands from the relevant clone root. [CI](../../.github/workflows/ci.yml) builds the project, audits trust
and discovery, and runs the matrix in 16 shards with four workers per shard and two Lean threads.
Each shard runs its heavy groups serially. The inventory shard fetches the two pinned LLVM source revisions
and the arithmetic revision into temporary repositories. The Release handoff script exits immediately.
The local Release checks are `lake build`, the bridge command below and
`bash ../../verifykit/preflight.sh phase29 Release`. The logs are under `.build/phase29/Release-*.log`.
The preflight samples check the shared tools only. No second local D run is requested.

Each shard uploads `phase29-part-<shard>` even on failure. The final job requires all 16 successful
parts, compares their combined jobs with the full matrix list from shard zero, checks for each log
and requires the independent source audit. Each `compilers-<shard>` lists the SHA-256 digests of
the model and capture compilers in that order. The builds must agree across shards.
The CI artifact is named `phase29-<run_id>-<run_attempt>`. Extract it under
`.build/phase29-ci/` to follow the evidence paths. Its `ledger.json` joins the logs
and retained reports with [accept.py](accept.py). The join checks the checker identity,
the 1,924 named keys, the AMDGPU targets and demonstrations, coverage by opcode,
the outcome of each referenced test and the independent replay of every indexed claim.
It writes current group and subcase results, the commit and run identity, and the numerator
and denominator of strict replay. A missing mandatory record fails the join.
Use `observations` for individual theorems and inputs, `claims` for snapshots, manifests
and strict outputs, `measurements` for comparison and cost, and `logs/jobs` for the actual
test list. Preserve the artifact with the release. The checked-in ledger remains the
pre-CI record. A successful matrix still needs the release decision.

```sh
arith=/home/nod/lean-migration-4.37.0/lean-rj-arith
LEAN_PATH="$arith/.lake/build/lib/lean" lake env lean docs/phase29/ArithmeticBridge.lean
```

The following are the retained D commands and paths, for reproducing a specific comparison in the D archive.
The two compiler digests and all 21 frozen input file digests are in [targets.json](targets.json).
[Capture preparation](capture.py) records the exact LLVM invocations in `inputs/compiler.json` and the product
commands in `inputs/commands.json`. `D-env` sets the tools and thread limits. That run used up to 16 jobs.

```sh
source .build/phase29/D-env
d=$(mktemp -d .build/phase29/trip.XXXXXXXX)
.lake/build/bin/gmir diff .build/phase29/inputs/trip.before.mir .build/phase29/inputs/trip.after.mir --forward --output "$d/out"
.lake/build/bin/gmir replay --evidence "$d/out" --strict
```

The archived `demo-focus/{trip,mad,scalar,joined}` and `D-debug/{trip-wrong,mad-wrong}` outputs
have separate `.replay` directories. [The reader](results.py) checks both streams, exit status,
manifest, statement and input identity. Recorded times are in `.build/segments/{D-focus,D-debug}.capture`.
The gfx1100 combiner eliminated an extend and truncate pair and the legalizer split `G_FMAD`.
Both originals yielded PROVED. Negating the copy or subtracting the addend yielded REFUTED.
The separate AArch64 `arm-new` and `arm-wrong` captures with `new.again` and `wrong.again`
also have a proof and refutation respectively. Their bytes differ from the later frozen arm pair.
They supply no replay credit for those hashes. The regression scope is AMDGPU.

For 29D11, `test_float_release.Production.test_passes_and_demonstrations` checks the seeds and both sides of each pair
with `GMIR_LLC`. The compiler pinned by `GMIR_TEST_FLOAT_LLC` reproduces the actual pass
outputs and verifies both sides, including the mutants. The test compares the bytes to the frozen
hashes and the verdicts to the recorded expectations. It runs a separate strict replay for
each pair under library isolation and checks each function, theorem, input and assumption.
The AArch64 checks cover only the inventory. The same method covers all five demonstrations.

## Workload and cost

The 81 historical pairs under `/home/nod/gmir/p2-work/corpus5` match the input hashes of
D's `prior/corpus` reports from the preceding release run on `c7949c0-dirty`.
Each function counts once per pair. Among 771 functions there were 213 unchanged,
zero incomparable, zero capture or tool errors, and 558 changed.
The changed rows include 229 proofs, 13 refutations, 22 UNKNOWN, 292 UNSUPPORTED
and one each of REGIONS_PROVED and REGIONS_REFUTED. The function share was 242/558.
Of 198 changed rows with a mandatory FP opcode, six were proved, two refuted and 190 unsupported
(8/198). The other 360 changes are outside that narrower count.
These measurements describe the predecessor only. No candidate comparison or changed-verdict
list was produced by D. An empty denominator would be N/A.

The prior `perf/runs.json` gives 4.29 s wall time and 1,630,532 KiB peak RSS for `small-0`.
The [standalone arithmetic build](arith-build.json) took 23.7 s.
The dependency is used by the bridge only. Production adds no Lake package.
[Performance measurement](performance.py) specifies the small integer, cold, warm, partial edit and
strict replay cases. D stopped before the comparable candidate timings and peak RSS.
The archived demonstration times below include neither a controlled cache state nor a process RSS measurement.
No speedup or percentile follows from them.

`test_float_release.Production.test_workload_and_cost` runs in the serial part of the matrix.
The [compressed fixture](workload.json.xz) is XZ-compressed JSON. It contains the 162
unchanged LLVM AMDGPU snapshots from `corpus5`, their predecessor hashes and comparison
fields, the run counters and the small integer inputs. The separate `history` field preserves
the original 29D04 report. The vector tests check its hash, counterexample and both snapshot hashes.
The paths in the LLVM module
headers are literal capture bytes. No checkout at those paths is required.
The test checks the fixture digest, uses the existing measurement and comparison programs
and requires a strict replay for each output with evidence. See `measurements/changes.csv`
for the changes by function, `denominators.json` for both scopes and `perf/runs.json`
for seconds and peak KiB per command. CI also retains the build time and peak KiB in
`build.txt`. This measurement uses the ordinary CI build. The arithmetic bridge remains
outside the product build.

## Focused checks and demonstrations

`lake env lean tests/RegionFloatUnary.lean` enumerates exactly the members of
`List.finRange 65536`. Lean checks completeness and uniqueness. The executable audit
compares classification, negation and absolute value to a field decode. The focused run
found zero differences for each format. The counts follow LLVM FPClassTest bit order.

| Format | sNaN | qNaN | −inf | −normal | −subnormal | −0 | +0 | +subnormal | +normal | +inf |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| f16 | 1022 | 1024 | 1 | 30720 | 1023 | 1 | 1 | 1023 | 30720 | 1 |
| bf16 | 126 | 128 | 1 | 32512 | 127 | 1 | 1 | 127 | 32512 | 1 |

The retained `29D09.samples` key now refers to named regressions and checked rules under
[formal discovery](../zero-fuzzing.md). Binary and ternary coverage is finite and non-exhaustive.
[The independent oracle](../../tests/float_reference.py) uses exact rational arithmetic and
integer square-root comparisons, with ties to even at the destination precision.
`Reference.test_exact_finite_ledger` checks eight operation families by kernel reduction.
It excludes nonfinite operands and NaN results. Choice sets, NaN payloads, flags and
denormal modes have separate tests. No oracle result authorizes a production verdict.

All six function results in these five demonstrations matched the expected direction and strict replay
in the archived D captures. The scalar batch took 4 s for comparison and 5 s for replay.
The joined batch took 1 s and 2 s. Both used gfx1250 with `+wavefrontsize32`.
The memory pair reads two bytes from address space 1 in both programs under the interference assumption above.

| Pair and function | Archived function result and distinguishing observation |
| --- | --- |
| scalar, `fuse_witness` and `fuse_witness_without` | PROVED with contraction, REFUTED without. The product of `0x3f800001` and `0x3f7ffffe` plus −1 has fused residual `0xa8800000`. |
| scalar, `add_plus_zero_f32` | REFUTED. Adding +0 changes −0. |
| scalar, `trip_f16` | PROVED. A copy retains a permitted NaN encoding. |
| joined, `add_zero_lane_two` | REFUTED. Lane 2 alone changes from `0x00000000` to `0x80000000`. |
| joined, `fuse_load_f32_f16` | PROVED. An extending load preserves the narrow access and the resulting register. |

## Resolved deferred findings

The collector owns `.build/phase29/fixes.md`. The following dispositions refer to its Release snapshot.
The original register remains unchanged.

| ID | Change | Evidence |
| --- | --- | --- |
| F29-141 | The ordinary array query rejects frames before constructing an entry. The integer fallback constrains the source in `World`. The FP fallback now models unobserved frame bytes and permissions in `joint`. | `AddressEnd.test_frame_read_extent` requires the direct rejection and checks `off_path` and `float_tail` with `$vgpr6 = 0`. |
| F29-142 | A shared narrow access admits a returning witness only with the second obligation below. | `same_tail` is refuted and `same_tail_copy` proved. The `only_tail` pair separates the results only on the branch with the shared read. |
| F29-143 | The extent check uses the original source before lowering choices. [The symbolic check](../../GMIR/FPMemoryRefute.lean) covers every choice in each idle environment. | `float_tail` and `through_tail` have returning witnesses. The latter requires an intermediate proof for a 24-bit choice. |
| F29-144 | A dynamic byte offset and two alignments on the same frame each require a path avoiding the incomplete block. | `dynamic_tail` and `two_alignments` take the bypass. Forcing the latter into the source-only tail fails strict replay. |
| F29-145 | The load, form and resize tables require UNKNOWN for `wide_read_aligned`, `vector_new_range`, `merge_load_beyond` and `merge_load_hole`. | `test_flags.Pairs.test_verdicts_and_strict_replay` checks the row and strict claim and excludes function verdicts. The short-access controls retain their refutations. CI pending. |
| F29-146 | The bridge proof used a deprecated Lean name. | Replaced it with `ite_eq_right`. The bridge checks against `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914` with only `propext`, `Classical.choice` and `Quot.sound`. |
| F29-147 | Removed the stale D dependency in the float family. | The family and ledger now name the intermediate bf16 flush limitation. |
| F29-148 | Separated the general split and fusion limit from the four shared-choice refutations. | [Fused operations](fused.md) and `test_float_joined.Joined.test_repeated_fmad_source`. |
| F29-149 | The workflow generates a run-specific ledger with current counts. | `accept.py --ci .build/phase29-ci` after the matrix. CI pending. |
| F29-150 | The matrix now includes the workload and cost comparison with frozen inputs. | `test_float_release.Production.test_workload_and_cost` and the build measurement. CI pending. |
| F29-151 | The workflow archives the index and underlying evidence in one artifact. | [CI](../../.github/workflows/ci.yml) retains the data by run and attempt. CI pending. |
| F29-152 | Recorded the narrow `guarded_phi` gap in `openForms`. | `test_region_convert.Contexts.test_a_guarded_trip_has_no_wrong_verdict` checks `route-mismatch`. |

On this stage base the focused [frame method](../../tests/test_memory.py) produced eight refutations,
one proof and one UNKNOWN. Strict replay accepted the ten records and rejected the altered
source-only tail. The log is `.build/phase29/Release-merge2-frame.log`.
The integer search, its shared-tail retry and the FP search require defined physical live-ins.
Both the original and padded refutations use the same witness under `EntryContract.Holds`.
Each memory claim assumes no interference by another agent. The v2 schema on the stage base
already accepts `readExtent` for the alignment assumption.
The contract and proof of the original pair retain the declared object sizes.
Normally the additional kernel check requires all source executions to return with the
incomplete tail removed. For identical stated accesses with a returning target, the
checker can instead require a second refutation with the same witness and complete
aligned blocks. The Python layout check rejects overlapping padding and ranges beyond the private address
limit before generating the additional obligation. Lean does not check that layout filter. Lean checks the stated accesses, divisibility of the frame sizes and both refutations.
The original check prevents either execution from relying on the extra bytes.

## Findings and trust

Python remains responsible for parsing, profile and type selection, projection, binding
and reconstruction. Replay checks both program sides, the exact theorem and its dependencies.
The memory witness restrictions narrow admission before the Lean check. Solver models are
candidates only. The external root equivalence proof, LLVM pass runs and reference oracle
are independent checks. The product continues to use the same Lean arithmetic and sequential
memory implementations. The trust audit and content-identified library check run in the matrix.

The following numbers use the F29 prefix except where indicated. Earlier gate scripts
belong to their original stages. The table records the D dispositions. The CI workflow above defines the current checks.

| Findings | Disposition and reproduction |
| --- | --- |
| 007, 009, 010, 011, 012 | Inventory comparison test, corrected BF16 rounding expression, specific compiler failure, CPU-qualified exclusion and complete flag control in `test_float_inventory` and `float_captures`. |
| 008, 039, 042, 043, 056, 060, 078, 083, 084, 106, 113 | The required shared regression runner selects the complete matrix once, including range facts. The three Lean files run through the owning test classes. Slow groups use the shared runner's limits. |
| 036, 038, 041, 045, 050, 051 | Quoted environment attributes, numeric format checks, immediate positions, actual conversion environment, scalable rejection and conversion graph identity. See `test_float_env`, `test_region_convert`, `test_region_arith` and `test_float_modes`. |
| 044 | [ArithmeticBridge.lean](ArithmeticBridge.lean) proves equality for every input with the read-only revision `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`. |
| 054, 059, 061, 066, 070, 079 | Preserve division guards under NaN observation. Check refusal reasons, lowering per function and entry-block live-ins in the production tests. |
| 077, 080, 081, 085, 087, 088 | Third operand in `RegionResize.lean`, compiler-bound joins, both widened-branch refutations at 16777217, capture compiler identity, chain limits and exact replay inputs. |
| F28-082, 095, 096, 097, 098 | Address dependency worklist, registered reader case, checked historical counts (38 split into 31/4/3 and 62 of 409), local prior evidence and an AFN-specific reason. |
| 099 | The earlier Chinese delivery summary is an archived response. The repository keeps the English [Phase 2.8 evidence](../phase28/acceptance.md). |
| 103, 104, 105, 107, 108, 109 | See [memory forms](vectors-memory.md) and `test_float_joined`. The f64 to f16 store has one conversion on this target. The combiner folds two minimum subnormals to bit pattern 2. Unresolved intermediate flushing remains open. Flag permission is checked with memory and per format. |
| 110, 111, 112, 114 | Updated the format and memory limits. Two stores can distinguish split NaN choices. A shared NaN is also checked against the reference state. |
| W1, W2, W3 | Regression cases in `test_memory` cover insufficient read extent, caller attributes and an unproved flat-to-local aperture. |
| 102 | The four `shared_fmad` observations require function refutations and strict replay. See the argument below. |
| 126, 129, 137, 138 | `AddressEnd` checks the declared frame extent, a short object, a path avoiding the short load, a resealed witness taking that load and the aperture check on used and unused casts. `Reader` distinguishes scalar and vector pointer access attributes from function attributes. |
| 127, 133 | The preflight hook exercises all comparison and ledger readers with retained outputs. Generation and replay times are both required for captures. |
| 128, 130, 131 | The unary audit states the scope of the theorems. Unresolved choices carry individual site reasons, including integer conversions. `AddressEnd` has a heavy group. |
| 134, 135, 139 | `test_float_joined` checks resealed changes to the shared FMAD witness and the general solver after rejection of the bound. The source test states the universal bound. |
| 136 | `test_choice_reasons_by_site` keeps the flag label when a rewrite expression contains a colon. The program decoder still checks the expression grammar. |

### Shared source choice

For F29-102 the old instruction reads the same undefined register three times.
The product and the sum use the same choice within each lane.
[The bound](../../GMIR/FPSquare.lean) compares rounding the square with the
representable magnitude of the input. Completing the square gives an upper
bound of one half on the deficit of the rounded square relative to that magnitude,
plus one minimum normal for a possible flush. Rounding the sum cannot reach
a finite f32 value at or below −1. The proof also covers nonfinite inputs.
The checker reduces both programs at the returned observation for every permitted
environment and source choice. Independent registers and separate MIR reads can
choose zero and −1 separately. The negative controls also cover the reachable
shared result −0.25.

### Historical D runner

F29-132 and its duplicate F29-140 belong to the external verifykit runner, as do F29-056 and F29-084.
Its main list uses `--slots`. Its heavy list runs separately with the same job
limit but without that option. The Release handoff does not call this runner.
