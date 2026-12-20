# Phase 2.5 acceptance record

**Status: record of measurements on one source snapshot, which was not committed when it was measured. It is not an approval, and Phase 2.5 is not declared complete.**

- The unified corpus run keeps 80 function theorems and 10 function refutations from the original region pipeline.
- It loses every claim that only the legacy rewrite path decided: 49 function proofs, 2 counterexamples and 15 slice verdicts, of which 13 record a slice scope. The migration policy retires that path as a technical decision. No personal approval of these losses by the owner is recorded.
- All ten U06 suites pass: 78 tests, 7 of them skipped. Separate runs cover 4 of the 7 skips. The other 3 need features that the pipeline does not have.
- For one real compiler pair, `pass`, `offline` and `diff --forward` give the same function claim and the same region statements.
- A live run of PR 253730 proves 6 forward slices. Its verdict is `PARTIAL`. It does not establish that the PR is correct.
- Most timed workloads were slower than before. The runs do not show the cause.

Unmet requirements are in [Open items](#open-items).

## Source and evidence identity

| Item | Identity |
|---|---|
| Measured source | Base commit `3b47eca` plus the Phase 2.5 changes, uncommitted at that time. **No result here was measured on a commit that contains these changes.** |
| Original baseline | `fa6ce1d`, as given by the task and inventory. The old reports do not record it. |
| Snapshot manifests | `files.sha256`, `extra.sha256`, `cross.sha256` and `supplement.sha256` are identical. Each lists 734 files. SHA-256 of the manifest: `0408c9ed84935885bb63ed1d5d8f5ff69d6706c315ddd20812958e29233b05ef` |
| Live verifier | SHA-256 `ea0075673687fbd7860bfe715502378fb2b291e4f11e91174770f3bb576bf47d` |
| `llc` for compiler tests | SHA-256 `2c404c906bbdee1b01d51bd47396cf2019fd771e545d40458796f68a8a1de53f`, the same in `extra`, `cross`, `parity` and `fixed` |
| `tests/test_region_capture.py`, strengthened | SHA-256 `2fd9ea26673a86a6ffa4a43edef39b476988fc8c4df03263865d64e7708c405c` |
| `migration.csv` | SHA-256 `2889505f4a3724e7abf89373de1cacffd8d1ce2ddd796f82d9fee5ae4756c1b9` |
| `measure.py` | SHA-256 `d44a7883d8edd2dac88aa067cbecec44dc93b2e2d71ed6877af273f7c9c4303c` |

### Exact and intermediate source

When this report was updated, 732 of the 734 entries in the measured manifest matched the checkout. No production file differs from the manifest. The two mismatches are:

- `tests/test_region_capture.py`, which was strengthened after the manifest was made.
- `docs/phase25/architecture.md`, where only line 6 changed. A byte comparison with the original file finds no other difference:

  | Version | Line 6 | SHA-256 of the file |
  |---|---|---|
  | Manifest | `The empirical acceptance report is a separate document.` | `f3cc711a30d9eac62dfc88f0881e6b203410f514e89d01146149a64a32453edc` |
  | Checkout | `The [acceptance record](acceptance.md) has the measured results.` | `752eb25ddddc98f4981ae70961b9518d927a9317f2e959e136184ffa93d79db3` |

  The whole sentence was replaced. Thus removing only the link does not restore the manifest version.

| Runs | Source |
|---|---|
| U06, corpus, live, `extra`, `cross`, `supplement` | The 734-file manifest |
| `parity`, `coregate`, `fixed`, `cligate`, `strict` | `snapshots.txt` records that each snapshot matched the source before the strengthened test and the measured report files were added |
| `changed` | Its own 738-file manifest, `changed/files.sha256`, which `changed/verify.sh` checks before and after the tests. It includes the strengthened test and the new line 6 of `architecture.md` |
| Implementation gate | The gate log records no source hash |

Thus no run used exactly the updated checkout. The `changed` source is the closest: 737 of its 738 entries match, and only this report, `docs/phase25/acceptance.md`, differs. The `parity` log names the test but records no hash of the test file. The `parity` review ties that log to the new assertions.

### Fixture and patch identity

| Input | SHA-256 |
|---|---|
| Live `select-frint-nofp16.mir` (`94c182a6….input.mir`) | `94c182a6263b268b87c5dc0cbcb565dfaa84d4be7ce735c9fd89fd232ded6e2a` |
| Live `select-unmerge.mir` (`0fcaace7….input.mir`) | `0fcaace748dab12723960cdcb6c24e00bfa59fe04dcae204bb3db10499ab505e` |
| Live patch `253730.diff` | `af0cd570af6b5ffd7d665e61f0c26c484fd2863f515c73c4bebb587b6d0f28fb` |
| `AArch64InstructionSelector.cpp` on LLVM main, `extra/8dfdb87f055a9542056f5ec8812a1e9e94ee5de2.cpp` | `ea078e9f901dee2d60b4231127cd5422a7b758538fb62d2caeefaddb12b40603` |
| The same file in the patched tree, `extra/f93fbcca42d7f09e89807f71b051af386f7a68fc.cpp` | `a1a3aa63779433d569128186e4e38eeafae5e97d113fdcb442fddc90e1489bf8` |
| `tests/gmir/fixtures/24.0.0git/count-mask/before.mir` | `18d16ecdcc0eac05a4a8c5d2c272b55d2ee2b603e359ec7a634f9c39dc1c1907` |
| `tests/gmir/fixtures/24.0.0git/count-mask/after.mir` | `0cfa3f65e5a9ee0f62c397f173dde0f93f09f0b5a60acf4a42b03f8d35fe5eec` |
| Corpus, 81 pairs, digest defined below | `b3e21d7dc570991349beeb739641ab8128449ee7adbaa97c04367499eab5b3c1` |

The corpus digest is the SHA-256 of one line for each fixture, `<fixture> <before SHA-256> <after SHA-256>`, in code point order of the names, each with a final newline. The hashes come from `base.sha256` and `head.sha256` in each `report.json`. The original and the unified reports give the same digest:

```sh
python3 -I -S - <reports> <<'PY'
import hashlib, json, sys
from pathlib import Path
lines = []
for path in sorted(Path(sys.argv[1]).glob('*/report.json')):
    r = json.loads(path.read_text())
    lines.append(f"{path.parent.name} {r['base']['sha256']} {r['head']['sha256']}\n")
print(len(lines), hashlib.sha256(''.join(lines).encode()).hexdigest())
PY
```

### Evidence names

Evidence names in this report are relative to the evidence directories: `acceptance` (fresh U06, corpus and live runs), `records` (gate logs, reviews and the `extra`, `cross` and `supplement` runs), and `release` (the `parity`, `coregate`, `fixed`, `cligate`, `changed` and `strict` runs). These directories are not part of the source.

## Architecture before and after

```text
Before
  verify --pr, verify FILES ------> verify_batch (legacy rewrite proofs)
  validate, review, diff ---------> gisel.directions -> subprocess `gmir prove`
  pass, offline, diff --forward --> Batch -> regions, RegionCore ---+
                                          -> whole-function rewrite +-> Case.merge

After
  all verification commands
     --> input adapter --> regions.Batch --> Lean check
     --> one verdict policy --> evidence --> strict replay
```

Before the change, the default `diff` compared both directions through the legacy path. Only `diff --forward` used the region path. `verify --pr` with two compiler builds followed the same route as `review`.

The `retry` review read the source and confirmed that standalone, live PR and comparison requests use the shared `regions.Batch`. The `cross` review confirmed that `pass`, `offline` and `diff --forward` meet at `gisel.forward_row`.

A search of `integration` finds no `Case.merge`, `legacy-rewrite` basis or `--legacy` option. This is a name search, not a reachability proof. See [U10](#u10-scope-of-the-entry-point-check).

[architecture.md](architecture.md) has the full call graph, the trust boundary and the limitations.

## Acceptance by item

"Measured" means that the named evidence passed for this snapshot and the stated scope.

| Item | State | Evidence | Remaining gap |
|---|---|---|---|
| U01 Single entry point | Measured | `test_entry_points` passes; `retry` and `cross` reviews | None recorded for the reviewed commands |
| U02 Cross-entry consistency | Partial | `parity`, `test_directions_and_adapters` and `test_forward_statement_and_reverse_diagnostics` pass | One compiler pair; no comparison with `review` or live PR output; 170 corpus rows have no semantic key |
| U03 No legacy fallback | Measured | `test_missing_semantics` passes; no corpus row has a legacy basis | None recorded |
| U04 Capability migration | Measured, losses open | `migration.csv`, 771 rows | No recorded owner approval for 66 lost claims |
| U05 Conclusion integrity | Measured | [U05 map](#u05-conclusion-integrity) | The total-correctness forgeries use `diff` and the frozen `count-mask` evidence only |
| U06 Phase 2 preservation | Measured with gaps | Ten suites pass; 4 skips covered by other runs | 3 skips with no end-to-end coverage |
| U07 Evidence and replay | Partial | [U07 map](#u07-tampering); strict live replay accepts 6 claims | No mapped test tampers with `pass`, `review` or live PR output |
| U08 Autonomous PR | Measured, limited scope | Live run of PR 253730 | One PR, forward slices only |
| U09 Coverage and exit codes | Measured, limited scope | [U09 map](#u09-scopes-and-exit-codes); all eight exit codes observed from the CLI | `--strict-ci` was not run on a live PR, `review`, `pass` or `offline` |
| U10 Architecture retirement | Partial | Source review, name search and `test_entry_points` | No exhaustive reachability check |
| U11 Performance | Measured, inconclusive | One sample for each workload | Repeated runs on a quiet host |

## Tests

### U06 suites, fresh run

| Suite | Tests | Skipped |
|---|---:|---:|
| `test_region_compose` | 16 | 1 |
| `test_region_incremental` | 2 | 0 |
| `test_region_discovery` | 18 | 3 |
| `test_region_alignment` | 13 | 3 |
| `test_region_loop_mutants` | 6 | 0 |
| `test_region_isolated_core` | 2 | 0 |
| `test_region_realign` | 3 | 0 |
| `test_region_repairs` | 12 | 0 |
| `test_region_mutants` | 2 | 0 |
| `test_region_baseline` | 4 | 0 |
| **Total** | **78** | **7** |

A skip is not a pass. 71 tests passed in this run. Four skipped tests passed in other runs, so 75 of the 78 distinct tests have a passing log. The total above does not change.

| Skipped test | Reason in this run | Passing log elsewhere |
|---|---|---|
| `test_long_inputs`, `test_machine_loops` | `llc` not on `PATH` | `extra/compiler-tests.log` |
| `test_every_length_is_proved_in_both_modes` | Needs `GMIR_FIXED_MACHINE=1` and `llc` | `fixed/test.log` |
| `test_a_hundred_diamonds_scale_linearly` | Needs `GMIR_LONG=1` | `coregate/scale.log` |
| `test_RD03_per_lane_masked_writes` | No per-lane support in the region pipeline | None |
| `test_RD04_two_phase_alignment_end_to_end` | Not available in the pipeline | None |
| `test_RD05_slot_fallback` | No memory model | None |

The abstract RegionCore tests for RD03 to RD05 do not replace the three missing end-to-end results.

**Real `count_mask` loop.** The frozen compiler pair above has these results:

- Default conclusion: `PROVED`, scope `Function`, with strict replay (`test_region_compose`, `test_region_discovery`).
- Total conclusion: `PROVED` with `--total` (`test_RD02_total_conclusion_is_proved_with_a_found_counter`, `test_the_unmodified_pair_is_proved_in_both_modes`).
- Six wrong edits of the target are not proved in either mode. Lean refutes five. The sixth does not stop, and gives no function result.

This is one scalar 32-bit loop without memory access. The tests read saved compiler output. They do not show general loop support.

**Baseline suite: 4 tests, 5 before.** `git diff fa6ce1d -- tests/test_region_baseline.py` removes `test_whole_functions` and its helper. That test called the deleted `gisel.compare_pass`. It checked that the legacy path queued `chain_n10` and rejected `chain_n100` and `count_mask`. It recorded limits of the retired path and checked no region claim. The other 4 tests remain and pass.

### Implementation verifier gates

The ordered gate log records 113 tests, all passing with no skips:

| Suite | Tests | | Suite | Tests |
|---|---:|---|---|---:|
| `test_region_report` | 6 | | `test_regions` | 12 |
| `test_region_hardening` | 17 | | `test_live_pr` | 19 |
| `test_gisel` | 14 | | `test_live_extraction` | 14 |
| `test_region_replay` | 17 | | `test_pipeline` | 13 |
| `test_cli_automatic`, focused | 1 | | | |

The gate ran only `test_search_failures` from `test_cli_automatic`. The complete suite of 12 tests ran separately in `supplement` and passed.

### Additional independent runs

| Run | Result | What it adds |
|---|---|---|
| `extra`, strict live replay | 6 of 6 indexed claims accepted | Replay of the forward slice certificates. It is not evidence about the skipped C++ file. |
| `extra`, `llc` alignment | 2 tests pass | `test_long_inputs` and `test_machine_loops` on AMDGPU. Patched AArch64 code generation stays unverified. |
| `extra`, RegionCore suite `region-core/tests` | 110 tests pass | The abstract core only, not an end-to-end GMIR result |
| `cross` | 1 test passes | The earlier, weaker `test_three_entries_agree`. `parity` supersedes it. |
| `supplement` | 57 pass, 1 skipped | `test_region_capture` 17 (1 skipped), `test_region_lean_binding` 4, `test_slices` 16, `test_region_core_exe` 3, `test_cli_automatic` 12, `test_region_chunks` 6 |
| `supplement`, CFG and IR | 11 pass | `test_cfg` 4, `test_ir` 7 |
| `parity` | 1 test passes, 152.0 s | The strengthened `test_three_entries_agree` with the real `llc` |
| `coregate` | 9 Lean files, `leanchecker` and 1 scale test pass | Core theorems, axioms and the 100-diamond scale |
| `fixed` | 1 test passes, 679.9 s | 8 `PROVED` measurements: four chain lengths in two modes |
| `cligate` | 10 tests pass | A subset of `test_cli.py` |
| `changed` | 6 tests pass | Six other tests of `test_cli.py` |
| `strict` | 8 cases match | Every `--strict-ci` exit code from the CLI |

The one `supplement` skip is `test_three_entries_agree`, which needs `llc`. It is not one of the seven U06 skips. `cross` and `parity` are two runs of this one test and add no distinct test.

**`parity`.** The test runs `pass`, `offline` and `diff --forward` on `chain-n10`. The old version compared covered regions, entry and exits. The new version also requires, for all three commands:

- Exactly one indexed claim, for `long_chain`, with the same comparison, semantic key, direction, conclusion, basis and status in `report.json` and `run.json`.
- A `PROVED` forward claim with basis `function-theorem` and scope `Function`.
- At least one region. Each region has operations, outputs and a proved statement.
- Equal claims, statement keys and typed DAGs in region order.

It covers one straight-line function, the forward direction and the default conclusion. It does not compare raw snapshot bytes, because the commands store different provenance.

**`coregate`.** The nine files are `RegionComposition`, `RegionDiscovery`, `RegionDiscoveryGiven`, `RegionGaps`, `RegionLoop`, `RegionMutableSlots`, `RegionRelabel`, `RegionRelation` and `RegionTotal`. The scale test compares functions with 50 and 100 diamonds. Both must be `PROVED` with scope `Function`, with a region count equal to the diamond count. Lean time and composition size for 100 may be at most 3 times the values for 50. The log records the pass (259.6 s), not the two costs.

**`fixed`.** Each row is one cold run with empty caches:

| Instructions | Mode | Lean, s | Wall, s | CPU, s | Peak RSS, GB |
|---:|---|---:|---:|---:|---:|
| 29 | single | 0.88 | 46.51 | 85.55 | 2.90 |
| 29 | chunks | 2.60 | 46.67 | 84.98 | 3.02 |
| 209 | single | 1.08 | 45.55 | 83.51 | 3.00 |
| 209 | chunks | 2.79 | 47.44 | 86.11 | 3.02 |
| 10,009 | single | 15.66 | 63.99 | 107.92 | 2.90 |
| 10,009 | chunks | 11.20 | 58.88 | 110.48 | 3.04 |
| 100,009 | single | 145.75 | 234.76 | 339.85 | 8.17 |
| 100,009 | chunks | 48.11 | 134.70 | 350.86 | 2.99 |

All eight rows are `PROVED`. Every chunk run built all its modules and reused none, so this workload measures no edit and no cache reuse. It covers one generated straight-line chain family on one machine, with one sample for each row. Peak RSS is for the largest process, not the sum.

**`cligate` and `changed`.** `tests/test_cli.py` has 102 tests. The `cligate` run selected ten: `test_binding`, `test_expected_rewrite`, `test_export_and_kernel`, `test_forged_observation`, `test_product_congruence`, `test_refutation`, `test_shared_bitwise_proof`, `test_unknown`, `test_verify_files` and `test_verify_invalid`. The `changed` run selected six others: `test_wordsym_batch`, `test_wordsym_certificate`, `test_wordsym_guard_witnesses`, `test_fixed_proof_timeout_is_local`, `test_wordsym_diagnostics` and `test_inconclusive_bitwise`. Together, 16 distinct tests of the 102 have a passing log. **The full suite has no log in this evidence.**

`git diff fa6ce1d -- tests/test_cli.py` shows eight new or changed test methods: one new (`test_fixed_proof_timeout_is_local`) and seven changed. All eight have a passing log. Three are in `cligate`: `test_product_congruence`, `test_unknown` and `test_verify_files`. Five are in `changed`. The sixth `changed` test, `test_wordsym_certificate`, did not change. The diff also changes `wordsym_cases`, which is a helper and not a test. An earlier review reports that nine modified `test_cli` tests passed on an earlier source. It does not name them.

The isolated RegionCore record names commit `3b47eca` with `dirty: true` and Lean 4.37.0. A build from a clean commit that contains the changes is still needed.

### Edits and reuse

`test_region_incremental` checks counts, not time. Both tests pass:

| Case | Proof cache hits / misses | New searches | Modules and result |
|---|---:|---:|---|
| 32 independent regions, cold | 0 / 32 | 32 | All modules built |
| Same input, warm | 32 / 0 | 0 | Only `FnTop` built |
| One constant edited | 31 / 1 | 1 | `FnTop`, the new certificate module and its one chunk built |
| True change to a region with three consumers | 5 / 1 | 1 | Only the modules of that region and `FnTop` built |
| Wrong change to the same region | 5 / 1 | Not asserted | Function `REFUTED`; only the changed region is refuted |

After the one-constant edit, strict replay accepts all 32 regions with both caches unreadable. The inputs are synthetic single-block functions.

## Evidence maps

The acceptance brief with the original U05, U07 and U09 wording is not in the evidence directories. The rows below come from the test source and the passing logs. They do not claim to be the complete required list.

"CLI" means that the checked result comes from a `gmir` process. "In process" means that the test calls the Python checker directly, often on evidence that a `gmir` process wrote.

### U05: conclusion integrity

| Property | Test | Check | Log |
|---|---|---|---|
| A proof keeps its direction | `test_pipeline.test_directions_and_adapters` | CLI runs; forgeries in process | Gate |
| A local claim keeps basis, direction, conclusion, status and key | `test_pipeline.test_forward_statement_and_reverse_diagnostics` | In process; replay runs with search disabled | Gate |
| Total correctness is another theorem and needs a rank for the old function | `test_region_compose.test_the_total_conclusion_needs_old_side_termination` | CLI runs; 7 forgeries in process; Lean rejects a rank that does not decrease | U06 |
| F8: default evidence relabelled as total | The same test, on resealed `count-mask` evidence | In process | U06 |
| F8: label without a rank, or with a flat rank | `test_region_lean_binding.test_a_relabelled_conclusion` | In process, Lean | `supplement` |
| Each loop duty names the evidence that resolves it | `test_region_compose.test_each_loop_duty_names_the_evidence_that_resolves_it` | Default and total; 7 forged duty records in process | U06 |
| Kernel theorem, compiled evidence and local refutation stay apart | `test_region_report`: `test_kernel_proof`, `test_compiled_never_proves`, `test_local_refutation_is_not_a_function_refutation` | CLI run and CLI replay | Gate |

### U07: tampering

| Changed item | Test | Check | Log |
|---|---|---|---|
| Snapshot deleted, marked missing, or taken from another input | `test_region_replay.test_snapshots` | In process | Gate |
| Contract conclusion label, coverage | `test_region_replay.test_contract_and_coverage` | In process | Gate |
| Admissible domain, changed directly: the `admissible` condition of a total-correctness contract is emptied and the evidence is sealed again | `test_region_compose.test_the_total_conclusion_needs_old_side_termination`, case `domain` | In process; rejected at `contract.admissible` | U06 |
| Contract conclusion | `test_region_replay.test_cli_names_the_field` | CLI | Gate |
| One value in each bound file, and each file deleted | `test_region_replay.test_every_bound_file` | In process | Gate |
| Head revision or pass occurrence | `test_region_replay.test_identity` | In process | Gate |
| Region inputs, outputs, DAG, coverage | `test_region_replay.test_instance_bindings` | In process | Gate |
| Alignment steps and loop records | `test_region_replay`: `test_progress_commitment`, `test_loop_records` | In process | Gate |
| Every digest sealed again | `test_region_replay.test_complete_reseal` | In process | Gate |
| Certificate bytes; certificate borrowed from another statement | `test_region_replay`: `test_certificates`, `test_borrowed_certificate` | In process | Gate |
| Checker digest | `test_region_replay.test_checker_change_rejects` | In process | Gate |
| `run.json`: digest and status | `test_region_replay.test_run_index` | In process | Gate |
| `run.json`: basis, status, conclusion, direction, semantic key | `test_region_report.test_forged_index` | CLI | Gate |
| `run.json`: decided or changed function hidden | `test_pipeline.test_directions_and_adapters` | In process | Gate |
| Claim from an untrusted capture raised to `PROVED` | `test_pipeline.test_untrusted_capture_cannot_decide` | In process | Gate |
| Local statement manifest, 6 fields | `test_pipeline.test_forward_statement_and_reverse_diagnostics` | In process | Gate |
| Function proof, composition, termination facts | `test_region_compose`: `test_replay_rejects_a_forged_function_proof`, `test_the_total_conclusion_needs_old_side_termination` | In process | U06 |
| Compiled module cache: wrong module, changed text, wrong program | `test_region_chunks.test_a_tampered_or_wrong_cache_never_proves` | In process, Lean | `supplement` |
| Standalone certificate: bytes, rewrite, guard, dependencies, proof step, witness | `test_cli`: `test_binding`, `test_expected_rewrite`, `test_shared_bitwise_proof`, `test_refutation`, `test_export_and_kernel` | CLI | `cligate` |
| Forged observation of a refutation | `test_cli.test_forged_observation` | In process, Lean | `cligate` |

For most `test_region_replay` rows, the test also fails if a certificate reaches Lean. The binding check itself must reject the change. A mismatched cache entry is rebuilt, not rejected. A wrong module with a matching hash is rejected by Lean.

`test_contract_and_coverage` does not change the domain. It changes only the conclusion label, and replay reports the mismatch at `contract.admissible`.

The forged evidence in these rows has these sources:

- `offline` and `diff` output, changed after the run.
- `Batch.local` evidence, in `test_forward_statement_and_reverse_diagnostics`.
- Certificates from the `prove` command, in the CLI rows of `test_cli`.
- Direct calls in `test_forged_observation`: `proof.certify` builds Lean source from a false observation, with `proof.evaluate` patched, and `proof.kernel` rejects that source. This test uses no evidence directory and no replay command.

No mapped test forges the output of `pass`, `review`, `validate` or a live PR run.

### U09: scopes and exit codes

`strict/results.log` records eight CLI runs with `--strict-ci`. Expected and observed values match in all cases:

| Exit | Verdict | Command and input | Discovered / attempted | Coverage |
|---:|---|---|---:|---:|
| 0 | `PROVED` | `verify examples/add-zero.mir` | 1 / 1 | 1.0 |
| 1 | `TOOL_ERROR` | `verify` with a file that does not exist | No summary | None |
| 2 | `INVALID_INPUT` | `verify` with malformed text | 1 / 0 | 0.0 |
| 3 | `UNSUPPORTED` | `verify` with `G_LOAD` in place of `G_XOR` | 1 / 0 | 0.0 |
| 4 | `REFUTED` | `verify examples/weak.mir` | 1 / 1 | 1.0 |
| 5 | `UNKNOWN` | `verify` with a modified `examples/unknown.mir` | 1 / 1 | 1.0 |
| 6 | `PARTIAL` | `verify` with the inputs of exits 0 and 3 | 2 / 1 | 0.5 |
| 7 | `EMPTY` | `diff --forward` of `chain-n10/before.mir` with itself | 1 / 0 | 0.0 |

Coverage is attempted units divided by discovered units. It is not a share of proofs.

| Scope | Evidence | Check |
|---|---|---|
| Supplied rewrites | Exits 0 and 2 to 6 above | CLI |
| Requested comparison directions, no changed function | Exit 7 above; `test_pipeline.test_empty_scope`, both directions and forward only | CLI |
| No request, because arguments are missing | `test_pipeline.test_missing_arguments`: exit 2, no report | CLI |
| Changed tests and skipped files of a live PR | The U08 run: `PARTIAL`, 6 of 7, without `--strict-ci` | CLI |
| Patch without CodeGen tests | `test_pipeline.test_scope_of_adapters` | In process |
| Translation check that could not start | `test_pipeline.test_scope_of_adapters` | In process |
| Indexed claims of an evidence directory | Strict live replay: 6 claims | CLI |

`test_pipeline.test_strict_scope` checks 19 status combinations against the exit code table. It is a unit test of `verdict.summary` and starts no command.

### U10: scope of the entry point check

`test_entry_points` parses the Python source. It checks that:

- `cli.prove`, `verify.run_verification`, `live_pr.run`, `offline.run` and the `review`, `diff` and `validate` functions of `gisel` call the shared batch route and no search function directly.
- `Case.merge`, `gisel.verify`, `gisel.compare_pass` and `gisel.legacy_obligation` do not exist.
- Only `cli.py`, `proof.py`, `regions.py` and `verify.py` in `integration` contain a call to one of four search functions.

The check compares call names. It does not follow aliases or dynamic calls, and its route table does not list `pass`. The `cross` review and the `parity` run cover `pass`. Together with the call graph, this supports the retirement claim. It is not a proof that no other path exists.

### Superseded failures

| Earlier result | Superseding evidence |
|---|---|
| `test_gisel`: `test_report` failed | Gate log: 14 tests pass |
| `test_live_pr`: `test_shared_insert` failed | Gate log: 19 tests pass |
| `test_pipeline`: `test_strict_scope` failed (exit 2, expected 7) | Gate log: 13 tests pass, including `test_strict_scope` |
| `test_region_compose` log was cut off | Two complete runs: 16 tests, 1 skipped |
| `compare.py` could label kept claims as lost | Later `measurements` review found no blocking defect and reproduced the CSV |
| Weakened division guards that cannot be decoded | `retry` review: resolved, with regression tests |

## Historical corpus

### Comparison with the intermediate matrix

The supplied `compare.py` ran on the original and fresh corpus reports. It found 81 pairs and 771 functions, with matching recorded input hashes.

All 81 original and all 81 unified reports have `forwardOnly: true`. **The corpus therefore tests forward refinement with the default conclusion only.** It gives no result for the reverse direction, equivalence or total correctness.

**The regenerated `migration.csv` is byte-identical to the intermediate file.** There are no row differences to explain. Two other results did change:

- **Fixture verdicts.** The 771 function rows did not change, but the fixture summaries did:

  | Run | `PARTIAL` | `UNSUPPORTED` | `UNKNOWN` | `EMPTY` | `PROVED` | `REFUTED` |
  |---|---:|---:|---:|---:|---:|---:|
  | Intermediate | 50 | 23 | 0 | 4 | 3 | 1 |
  | Fresh | 18 | 51 | 4 | 4 | 3 | 1 |

  The intermediate run had 28 `PARTIAL` fixtures with no attempted unit. The fresh run has none.
- **Time.** See [U11](#u11-performance).

Both runs attempted 112 of 771 units (14.5%). Corpus coverage is therefore low, and most rows are not proofs.

### Migration matrix

Counts are rows, one for each fixture and function. [migration.csv](migration.csv) has every row. Its action column proposes work; it does not record a decision.

| Old | Unified | Rows | Meaning |
|---|---|---:|---|
| `PROVED` | `PROVED` | 80 | Same function theorem claim |
| `REFUTED` | `REFUTED` | 10 | Same function refutation claim |
| `PROVED` | `UNSUPPORTED` | 49 | Lost function proof |
| `REFUTED` | `UNSUPPORTED` | 2 | Lost counterexample |
| `SLICE_PROVED` | `REGIONS_REFUTED` | 9 | Lost slice proof; local counterexample now visible |
| `SLICE_PROVED` | `UNSUPPORTED` | 6 | Lost slice proof |
| `NO_GMIR_CHANGE` | `UNSUPPORTED` | 51 | No claim lost |
| `NO_GMIR_CHANGE` | `UNKNOWN` | 2 | No claim lost |
| `UNKNOWN` | `UNSUPPORTED` | 2 | Region now proved locally; function stays open |
| `UNSUPPORTED` | `UNSUPPORTED` | 358 | Existing gap |
| `NO_GMIR_CHANGE` | `NO_GMIR_CHANGE` | 191 | No claim in either run |
| `UNKNOWN` | `UNKNOWN` | 11 | Open goal |
| **Total** | | **771** | **121 status changes** |

**Technical decision and approval.** The [inventory](inventory.md) marks the whole-function fallback and `Case.merge` as `DELETE`, because no second engine may decide a function. Under this migration policy, claims that had only a legacy basis are retired until the region pipeline can prove them. This is a technical decision. It does not show that the owner approved each loss, and it does not show that the old claims were wrong.

All 66 rows with the old basis `legacy-rewrite` lost their claim. The old `PROVED` count of 129 mixed 80 composed function theorems with 49 accepted legacy certificates.

**Basis transitions: 67.** The other 704 rows keep their basis: 361 `null`, 253 `regions`, 80 `function-theorem` and 10 `function-refutation`. The CSV prints a `null` basis or scope as `none`.

| Old basis | Unified basis | Rows | Content |
|---|---|---:|---|
| `legacy-rewrite` | `regions` | 64 | 49 lost function proofs, 2 lost counterexamples, 13 lost slice proofs |
| `legacy-rewrite` | `null` | 2 | Lost slice proofs `combine-shifts/combine_ashr2` and `combine-shifts/combine_shl`; no region in either run |
| `null` | `regions` | 1 | `combine-sext-inreg/sext_inreg_s32_7_sext_from_s8`, from `NO_GMIR_CHANGE` to `UNSUPPORTED`; no claim lost |
| **Total** | | **67** | **66 lost claims and 1 new label** |

The basis `regions` is not a proof. It says that the row reports region results without a function theorem, function refutation or slice certificate. The 121 status changes are a larger set: 54 of those rows keep their basis.

**Scope transitions: 51.** The 49 lost function proofs and the 2 lost counterexamples change from `Function` to `ValueSlice`. No other row changes its scope.

### Lost function proofs: 49

| Primary gap | Rows | Fixtures |
|---|---:|---|
| `unmodeled-multi-result` | 21 | `combine-ashr-narrow` (4), `combine-lshr-narrow` (4), `combine-binop-s64-with-s32-mask` (7), `combine-or-s64-s32` (3), `postlegalizer-combiner-merge` (2), `postlegalizercombiner-sbfx` (1) |
| `unmodeled-opcode` | 19 | `combine-fabs-fneg` (4), `combine-or-redundant` (2), `combine-redundant-and` (2), `combine-sext-inreg` (1), `combine-shl-from-extend-narrow.postlegal` (1), `combine-shl-from-extend-narrow.prelegal` (1), `postlegalizer-combiner-buildvector-identities` (3), `postlegalizer-combiner-trunc-bitcast-buildvector` (5) |
| `register-alias` | 7 | `combine-shl-from-extend-narrow.postlegal` (3), `combine-shl-from-extend-narrow.prelegal` (1), `combine-trunc-shift` (1), `combine-zext-trunc` (2) |
| `unmodeled-type` | 1 | `combine-shl-from-extend-narrow.prelegal` |
| `nondeterministic-value` | 1 | `combine-trunc-shift` |

A function can have more than one gap. Closing the primary gap may not restore the proof. Ten of these rows keep a local region proof, which is not a function proof.

### Lost counterexamples: 2

Both old results had an accepted replay. Review them first.

| Function | Old witness | Old output, source to target | Unified gap |
|---|---|---|---|
| `combine-amdgpu-cvt-f32-ubyte/cvt_f32_ubyte1_zext_lshr_8` | `ffffffff` | `00000000` to `437f0000` | `unmodeled-target-opcode` |
| `prelegalizer-combiner-fptrunc_fpext/fptrunc_fpext_v2s16_to_v2s32_to_v2s16` | `<7c01, 0000>` | `<7e01, 0000>` to `<7c01, 0000>` | `unmodeled-opcode` |

This record does not decide whether either result is an LLVM defect. The unified pipeline no longer reports these differences.

### Lost slice proofs: 15

The number 15 counts old `SLICE_PROVED` verdicts. Only 13 of these rows record the scope `ValueSlice`. The old reports of `combine_ashr2` and `combine_shl` have a `null` scope and no region, so their verdict names no recorded slice. All 15 verdicts had the basis `legacy-rewrite`.

| Old scope | Unified status | Unified basis | Rows |
|---|---|---|---:|
| `ValueSlice` | `REGIONS_REFUTED` | `regions` | 9 |
| `ValueSlice` | `UNSUPPORTED` | `regions` | 4 |
| `null` | `UNSUPPORTED` | `null` | 2 |

- **Nine became `REGIONS_REFUTED`:** four `sextload` or `zextload` rows in `combine-sext-inreg` and five in `postlegalizercombiner-and`. The old reports held the same local counterexamples below the legacy verdict. A likely cause is that the region omits the range fact of the extending load; this was not confirmed. None is a function refutation.
- **Six became `UNSUPPORTED`:**
  - `nondeterministic-value`: `sext_inreg_s32_8_sext_from_s8`, `sext_inreg_s32_8_sext_from_s9`
  - No observable output: `combine_ashr2`, `combine_shl`
  - `memory-effect`: `zextload_from_inreg`
  - `volatile-effect`: `sext_inreg_i32_8_and_neg255`

### Semantic keys (U02)

601 of 771 rows have a semantic key. The other 170 all have the status `UNSUPPORTED`. They are part of the 468 `UNSUPPORTED` rows; the other 298 have a key.

| Reason | Rows | Where the pipeline stopped |
|---|---:|---|
| No observable output | 165 | Graphs and target profiles stored, no contract |
| Missing `target-cpu` | 2 | Capture stored, no graphs |
| Unmodeled return operand | 2 | Capture stored, no graphs |
| Undefined register | 1 | Capture stored, no graphs |

**No proof obligation was created for any of the 170 rows.** They have no contract, region, goal or function result, so there is no statement to identify. Each row is still indexed in `run.json` with a manifest and its reason. Two entry points can be compared on the status and reason of such a row, but not on a semantic key.

## U08: live PR run

```sh
.lake/build/bin/gmir verify --pr 253730 --output <live-output>
```

| Field | Value |
|---|---|
| LLVM main | `8dfdb87f055a9542056f5ec8812a1e9e94ee5de2` |
| PR head | `201b1654de0aa323ac2b7ba255ffee9ceddc0298` |
| PR base | `76d683d9b6fe3336185c87619233784376a562ae` |
| Merge base | `4f52292ea21ce0e80d64b23708a2d1e34cde7bd1` |
| Patched tree | `f93fbcca42d7f09e89807f71b051af386f7a68fc` |

The input, patch and C++ hashes are in [Fixture and patch identity](#fixture-and-patch-identity). This run replaces the intermediate live run, which used an older LLVM main and a different verifier.

- **Proved:** 6 `SLICE_PROVED` results with conclusion `rewrite_refinement` and basis `region-certificate`. The functions are `test_v4f16.rint`, `test_v4s16_unmerge`, `test_v8s8_unmerge`, `test_s64_to_4s16_unmerge`, `test_s32_to_4s8_unmerge` and `test_v8s8_to_4s16_unmerge`.
- **Compared programs:** generic MIR input against the patched FileCheck text. **No compiler output was verified**, so there is no compiler revision to record.
- **Scope:** lane extraction slices only. These are not function theorems.
- **Direction:** forward only. Reverse refinement and equivalence are `UNSUPPORTED`.
- **Skipped:** `AArch64InstructionSelector.cpp`. The C++ change is not verified.
- **Coverage:** 6 of 7 discovered units (85.7%). Overall verdict: `PARTIAL`.
- **Automation:** `passHints` is empty, so no PR-specific hint was used.

Strict replay accepted all 6 claims. Its own summary says `PROVED` with coverage 1.0 because its scope is "indexed claims". That is not a verdict on the PR.

## U11: performance

Each value is one sample in seconds. "After" is `supplement/timed`.

| Workload | Before | After | Change |
|---|---:|---:|---:|
| Small straight-line | 43.62 | 44.92 | +3.0% |
| Multiple functions | 44.80 | 71.41 | +59.4% |
| Branch | 41.63 | 93.21 | +123.9% |
| Loop | 41.43 | 105.78 | +155.3% |
| 512-region chain | 65.69 | 145.78 | +121.9% |
| Chain, cold cache | 52.95 | 93.17 | +76.0% |
| Chain, warm cache | 21.74 | 28.91 | +33.0% |
| Strict replay | 39.95 | 52.37 | +31.1% |
| Examples | 130.70 | 59.28 | -54.6% |

**Do not read these numbers as an intrinsic slowdown or speedup.** The after run was concurrent with other work, and there are no repeated samples. An intermediate run measured branch, loop and chain at 49.79, 47.51 and 75.22, which shows how much single samples vary. A regression is not excluded.

- **Multiple functions is not a like-for-like proof workload.** It changed from 3 `PROVED` and 2 `REFUTED` to 2 `PROVED`, 1 `REFUTED`, 1 `REGIONS_PROVED` and 1 `REGIONS_REFUTED`. These two lost claims are additional to the corpus losses.
- **Examples is not a successful workload.** Both timed runs returned exit code 2 with `INVALID_INPUT`. The unified `supplement` report has 116 discovered, 114 attempted (98.3%), 110 proved, 4 refuted and 2 invalid inputs:
  - Refuted, with accepted replay: `add-nuw.mir`, `ctlz-nonzero.mir`, `nan.mir` and `weak.mir`.
  - Invalid: `narrow-shl-nsw.mir` (`expected typed register, got # RUN: llc -mtriple`) and `value-tracking.mir` (`line 1 expected assignment or ret`).

  The evidence has no such breakdown for the original run. The cause of the shorter time was not measured.
- **Corpus:** the sum of fixture times was 2,266.23 s before and 2,400.49 s after (+5.9%). Five fixtures run at once, so these sums are not elapsed time.
- **Incremental verification:** cold and warm cache times are above. `test_region_incremental` checks [reuse after an edit](#edits-and-reuse) by counts. The `fixed` workload has only cold runs. No run measures the time of an edited program before and after the change.

## Reproduction

Run these from the root of the checkout. Output directories must not exist. The documentation passes did not rerun the builds, tests, live PR or benchmarks. `<llvm-bin>` is the directory of the `llc` with the digest above.

```sh
# Build
lake build

# U06: ten suites, 78 tests; without llc and the GMIR_* variables, 7 skips
for suite in region_compose region_incremental region_discovery region_alignment region_loop_mutants region_isolated_core region_realign region_repairs region_mutants region_baseline; do
  python3 -B -S -m unittest discover -s tests -p "test_$suite.py" -v
done

# RegionCore abstract suite, 110 tests (extra/core.log)
python3 -B -S -m unittest discover -s region-core/tests -p 'test_*.py' -v

# Gate suites, 112 tests. The focused test below is the other gate test.
for suite in region_report region_hardening gisel region_replay regions live_pr live_extraction pipeline; do
  python3 -B -S -m unittest discover -s tests -p "test_$suite.py" -v
done

# Gate, test_cli_automatic: one focused test only
python3 -B -S -m unittest discover -s tests -p 'test_cli_automatic.py' -k test_search_failures -v

# Supplement, test_cli_automatic: complete suite, 12 tests
python3 -B -S -m unittest discover -s tests -p 'test_cli_automatic.py' -v

# Other supplement suites, 57 tests
for suite in region_capture region_lean_binding slices region_core_exe region_chunks cfg ir; do
  python3 -B -S -m unittest discover -s tests -p "test_$suite.py" -v
done

# extra: two alignment checks with llc
PATH="<llvm-bin>:$PATH" python3 -B -S -m unittest discover -s tests -p 'test_region_alignment.py' -k Compiler -v

# parity (and cross, with the earlier test): pass, offline and diff --forward
PATH="<llvm-bin>:$PATH" python3 -B -S -m unittest discover -s tests -p 'test_region_capture.py' -k test_three_entries_agree -v

# fixed: four chain lengths in two modes
PATH="<llvm-bin>:$PATH" GMIR_FIXED_MACHINE=1 GMIR_BENCH_OUT=<results.json> \
  python3 -B -S -m unittest discover -s tests -p 'test_region_alignment.py' -k test_every_length_is_proved_in_both_modes -v

# coregate: nine Lean files, leanchecker and the scale test
for name in Composition Discovery DiscoveryGiven Gaps Loop MutableSlots Relabel Relation Total; do
  lake env lean "tests/Region$name.lean"
done
lake env leanchecker RegionCore
GMIR_LONG=1 python3 -B -S -m unittest discover -s tests -p 'test_region_compose.py' -k test_a_hundred_diamonds_scale_linearly -v

# cligate: ten tests of test_cli.py, one process each
for name in binding expected_rewrite export_and_kernel forged_observation product_congruence refutation shared_bitwise_proof unknown verify_files verify_invalid; do
  python3 -B -S -m unittest discover -s tests -p 'test_cli.py' -k "test_$name" -v
done

# changed: six other tests of test_cli.py, one process each
for name in wordsym_batch wordsym_certificate wordsym_guard_witnesses fixed_proof_timeout_is_local wordsym_diagnostics inconclusive_bitwise; do
  PATH="$PWD/.lake/build/bin:$PATH" LEAN_NUM_THREADS=2 PYTHONPATH="$PWD/tests:$PWD/integration:$PWD/region-core/python" \
    python3 -B -S -m unittest -v "test_cli.Commands.test_$name"
done

# Full test_cli.py, 102 tests: NOT run for this record
python3 -B -S -m unittest discover -s tests -p 'test_cli.py' -v

# strict: inputs, then one command for each exit code 0 to 7; <out> must exist
sed 's/G_XOR/G_LOAD/g' examples/xor.mir > <out>/unsupported.mir
printf missing > <out>/invalid.mir
sed '1s/$/, %a0:_(i8), %a1:_(i8), %a2:_(i8)\npre %x defined/' examples/unknown.mir > <out>/unknown.mir
same=tests/gmir/fixtures/24.0.0git/chain-n10/before.mir
.lake/build/bin/gmir verify examples/add-zero.mir --strict-ci --output <out>/0
.lake/build/bin/gmir verify <out>/absent.mir --strict-ci --output <out>/1
.lake/build/bin/gmir verify <out>/invalid.mir --strict-ci --output <out>/2
.lake/build/bin/gmir verify <out>/unsupported.mir --strict-ci --output <out>/3
.lake/build/bin/gmir verify examples/weak.mir --strict-ci --output <out>/4
.lake/build/bin/gmir verify <out>/unknown.mir --strict-ci --output <out>/5
.lake/build/bin/gmir verify examples/add-zero.mir <out>/unsupported.mir --strict-ci --output <out>/6
.lake/build/bin/gmir diff "$same" "$same" --forward --strict-ci --output <out>/7

# U08: live run and strict replay
.lake/build/bin/gmir verify --pr 253730 --output <live-output>
.lake/build/bin/gmir replay --evidence <live-output> --strict

# U11: representative workloads, cache, replay and examples
python3 docs/phase25/measure.py <new-output>

# U04: corpus run, with one directory for each before.mir and after.mir pair
python3 docs/phase25/measure.py <new-output> <corpus>

# U04: migration matrix
python3 docs/phase25/compare.py <original-reports> <unified-reports> > docs/phase25/migration.csv
```

Only `strict/verify.sh` and `changed/verify.sh` record their commands. The `strict` block above is the shell form of its script, which used `LEAN_NUM_THREADS=2`. The `changed` block runs the tests in sequence; its script ran up to four at the same time. The other logs do not record command lines. Those commands follow the test source, `region-core/README.md` and `integration/check.sh`. In an earlier documentation pass, unittest loaded the gate, supplement, RegionCore and compiler selections without running them, and the test counts matched the logs. The commands for `fixed`, `coregate`, `cligate`, `changed` and `strict` were not checked in that way.

## Open items

1. **Committed source.** Repeat the gates, the corpus and the isolated RegionCore build on a clean commit that contains the changes. Only the parts of `integration/check.sh` listed in this report have a log.
2. **U04.** The owner can accept or reject the retirement of the 66 corpus claims and the 2 claims in the multiple-functions workload. Start with the 2 counterexamples.
3. **U02.** Compare claims and semantic keys for more than one compiler pair, and for `review` and live PR requests.
4. **U05, U07 and U09.** Compare the [evidence maps](#evidence-maps) with the original brief. Tampering with `pass`, `review` and live PR output, and `--strict-ci` on those commands, have no mapped evidence.
5. **`test_cli.py`.** Run the full suite of 102 tests. 86 tests have no log in this evidence. All eight new or changed tests have a passing log.
6. **U06.** RD03, RD04 and RD05 have no end-to-end coverage, because the pipeline does not have the features.
7. **U10.** An exhaustive reachability check from every command was not done.
8. **U11.** Repeat the before and after runs on a quiet host, with several samples and a timed edit. Investigate branch, loop and chain first.
9. **Examples.** Fix the two invalid inputs or document them as expected.

Phase 3 features, such as a memory model or wider instruction coverage, are outside this phase and are not listed as blockers.
