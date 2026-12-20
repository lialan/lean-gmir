# Automatic proof progress

Task 01 starts at `9ab827ad576b4b2eb423d1106ef6cc11afead73e`. The observations below concern extracted GMIR values. They do not cover floating-point exceptions, the LLVM matcher, register assignment, instruction selection or an entire PR.

## How to use the checker

```sh
lake build
gmir prove examples/drop-nuw.mir --equiv --explain --certificate drop.gmir
gmir verify examples/add-zero.mir examples/drop-nuw.mir --equiv --output pairs
mkdir -p .build
for suite in pipeline cli_automatic live_pr lanes live_extraction regions; do
  python3 -S -m unittest discover -s tests -p "test_$suite.py"
done
```

Forward refinement remains the default for standalone inputs. Read the JSON status even on exit 0. With `--equiv`, a checked refutation in either direction disproves equivalence. Otherwise unsupported takes precedence over unknown, and both proofs are needed for equivalence. A forward proof remains valid when the reverse fails.

The bare `gmir verify --pr NUMBER` applies the live patch and uses the existing changed-test extraction. In the report, function status, slice prefixes and source counts describe the forward question. A forward proof is classified as `EQUIVALENCE` for a proved reverse, `FORWARD_REFINEMENT` for a refuted reverse, or `FORWARD_PROVED_REVERSE_UNKNOWN` or `FORWARD_PROVED_REVERSE_UNSUPPORTED` for inconclusive reverse checks. Inspect `classification`, `equivalence`, `forward` and `reverse` for a comparable rewrite. The two directions refer to the same envelope. `uniqueDirections` counts distinct input rewrites. `checkedDirections` counts checked directions after deduplication. Missing and unchanged comparisons contribute no checked directions.

## Extending the model

For another pure opcode, check the parser signature, operand and result widths, flags, and allowed layouts. Implement its typed evaluation equation, including poison, in the model and expose it to the decoder and evaluator. For example, a unary operation can return a strict bit-vector function. A new composition of that operation with a comparison and a cast enters the same candidate iterator without adding an optimization rule. Unfolding `Expr.eval` and `Op.eval` selects the equations for the actual output expressions. An opaque helper may need a reusable simplification equation to close the resulting goal. No new foundational lemma was added here.

Single and batch search share direct proofs, sample witnesses, specialization, WordSym, bitwise and fact tactics, then the bounded semantics tactic. It eliminates output membership, unfolds the guard and observations and splits each shared input once per output. Limits are 32 nodes, four inputs, 64 output/case combinations and 400,000 Lean heartbeats for the semantics theorem. A miss is inconclusive. Specialization also tries weaker guards. Some instructions, such as a division by a variable, decode only under their guard. A weaker guard that no longer decodes is recorded as `ineligible` and skipped. The same error under the original guard remains fatal. Pointwise scalable lifting uses `scalableValid_iff` after layout validation. There is no new mask or cross-lane model.

Version 1 forward certificates keep their original structure. Version 2 stores the original rewrite, typed bindings, layout, checker dependencies and directional records. Reversal swaps observations in order and rebuilds node indices in first-use order. Freeze choice maps are directional. Fixed projection models without reverse semantics report unsupported. A fresh process reconstructs and checks available evidence, including the transitive axiom audit, before publication. Missing evidence cannot establish a direction. The envelope contains neither timings nor search traces.

## Acceptance evidence

### Latest focused checks

Before the fix, `test_noisy_attempt_does_not_truncate_batch` reproduced a missing kernel report and `test_variants` found a stale UNKNOWN expectation. Seven focused tests passed on the existing build after the changes, including both regressions. The following counts are separate from the earlier matrix.

| Regression | Evidence |
| --- | --- |
| Batch diagnostics | The test substitutes 101 failing Lean examples for the first bitwise attempt. The swap then succeeds via semantics and the adjacent add-zero proof survives. Both forward proofs replayed with ACCEPTED. Only search disables Lean's file-wide error cap. Per-theorem heartbeats, process timeouts, required kernel reports and strict replay remain in force. |
| Duplicate input | The region remained REGION_PROVED. The legacy whole-function rewrite from adding a shared input to itself to shifting it left by one, followed by XOR, produced one forward semantics proof with ACCEPTED replay. |
| Stalled simplification | `test_inconclusive_bitwise` kept the nonzero-guarded forward goal UNKNOWN without a proof. Both neighboring add-zero directions replayed. |
| Live partial result | `test_partial_and_unchanged` recorded one accepted forward proof, UNKNOWN in reverse without a certificate and no proof for the unchanged function. |
| Search failures | `test_search_failures` exercised worker timeouts and an actual one-heartbeat limit, preserved the adjacent direct proof in search and rejected the transitive use of propext under a narrowed allowlist. |
| Partial evidence | `test_partial_and_budget` checked four equivalence queries with three accepted directional proofs, one accepted refutation and four open directions. Explicit replay preserved the forward proof with an open reverse. |
| Certificate integrity | `test_envelope` checked two equivalence queries with three accepted proofs and one accepted reverse refutation. All eight rehashed mutations listed below were rejected. |

### Guarded division

`gmir prove` with `--equiv` on `narrow-sdivrem.mir` and `narrow-udivrem.mir` used to exit 1 with `invalid GMIR DAG`. Each now keeps its accepted forward proof and reports an `UNKNOWN` reverse with an open semantics goal. `test_guarded_division_batch` runs both through the CLI with add zero and an unguarded division. Add zero keeps both proofs, the unguarded file is `UNSUPPORTED` with `unsupported divisor`, and strict replay accepts the three certificates. The reverse proofs remain open.

### Earlier focused checks

The previous focused run recorded 20 passing tests on the working tree based on `32184384`. It covered all 11 tests in `test_cli_automatic`, three CLI isolation and audit tests, five synthetic live tests and one legalizer extraction test. The export test also passed a second time. The clean build below is from that earlier run.

The follow-up reproduced three import errors when running WordSym tests as members of the tests package. The suite now imports the same generator both as a package and under discovery from the tests directory. Nine distinct tests passed on the existing build. All three WordSym tests passed in package mode, and the witness test also passed under discovery with site packages disabled. The other six tests rechecked the stalled simplification, the live inconclusive reverse, search failures, partial replay, the comparison matrix and the two-output composition.

Each count below is local to its row. Repeated queries exercise different interfaces and should not be added to the matrix totals.

| Check | Measured result |
| --- | --- |
| Build | Clean Lake build completed 275 jobs in the previous run. |
| WordSym refinement | Seven forward proofs replayed with refine-v1. Three forged applications to different rewrites failed Lean checking. |
| WordSym guard and witnesses | The guard batch replayed eight forward proofs. Five negative cases replayed as refutations. Evaluation confirmed each guard and observed output, including failure at output 1 for the missing second guard. |
| Add zero | Two checked proofs both standalone and in a mixed equivalence batch. |
| Drop nuw | Forward proof and reverse refutation at i8 255. The reverse observations were 00 and poison. The default command returned PROVED with accepted format 1 evidence. |
| f32 ogt/olt | Included in the scalar matrix with a true guard. Both standalone directions replayed. |
| ogt/olt and oge/ole, f16/f32/f64 | Six scalar and six scalable equivalences, 12 + 12 accepted directional proofs via semantics. Each scalable output uses factor 4 for every positive runtime scale. |
| Guards and poison | Comparing two i13 products by zero gave two semantics proofs under both definedness guards. Removing the guards gave two checked refutations with poison on opposite inputs. |
| Freeze | Two independent choices to one shared choice gave a proof forward and a checked split-choice counterexample in reverse. |
| Budget isolation | A five-input comparison was unknown in both directions alongside add zero. An XOR followed by dropping nuw retained one proof and an open reverse on explicit replay. Adding a second output with a new target nuw flag yielded a checked forward refutation and an open reverse. The aggregate was REFUTED. |
| Speculative goal isolation | With a nonzero input, a bitwise rewrite triggered a Lean simp failure. It now returns UNKNOWN while the two add-zero directions in the same batch replay. A one-heartbeat semantics tactic also exhausted its budget without hiding the adjacent proof. |
| Selection scope | A local live-path FPR extraction reported one checked forward slice and an unsupported reverse with no replay claim. |
| Fixed candidate timeout | Injected timeouts on a three-case batch and two individual candidates left add zero and a wave projection open. Both retained statements. Drop nuw still produced a forward proof in search. |
| Worker timeout | Simulated sample evaluation and WordSym timeouts each recorded a budget event. The next candidate was bitwise and the adjacent direct proof remained selected. This test checks dispatch only. |
| Renamed f32 uge/ule | Two accepted proofs with a renamed operand. |
| f32 ogt/ole | Two accepted refutations. Equal inputs produce 0 and 1 on output 0 in the forward direction. |
| Two observations | Changing only the target XOR constant from 29 to 31 after FCMP and ZEXT left output 0 at 0 on both sides. Output 1 gave 1d versus 1f forward and 1f versus 1d in reverse. Both witnesses replayed. |
| Single and batch | The unmodified two-output composition produced two semantics proofs per query. Both the positive and negative controls matched their standalone directional records in two batch orders. The positive file was also renamed. |
| Unsupported and invalid | G_LOAD returned UNSUPPORTED (exit 3). Malformed text returned INVALID_INPUT (exit 2). A wave projection kept the forward proof and reported an unsupported reverse. |
| Rehashed envelopes | Replay rejected eight changes covering removal, duplication, direction, guard, factor, axioms, checker digest and witness. The checker file table already includes proof.py. |
| Audit and export | Independent elaboration of the exported swap passed. The WordSym and semantics tests each rejected a transitive audit that excluded propext. |
| Synthetic live extraction | A changed identity and a separate FCMP followed by ZEXT each had two checked proofs. Both FCMP directions used semantics. Dropping nuw produced one checked proof and one checked reverse refutation with one forward PROVED in the count and the same register boundary. A separate partial result retained one forward proof with reverse UNKNOWN. An unchanged function added zero proofs. |

## Limits

The input limit counts declared inputs. Replay is fail-closed. A group that exceeds the Lean time limit is split, and a single proof that exceeds it aborts the command. P1 and P2 remain future work. Phase 3 gates remain unverified.

When main lacks a legalizer result, a synthetic dump test extracted one separate patched-compiler comparison at scalable factor 8. It kept the main comparison at NO_COMPARABLE_GMIR and the unchanged reference at NO_GMIR_CHANGE. This tests extraction only. The independent live PR and the full external gate were left to the supervisor.
