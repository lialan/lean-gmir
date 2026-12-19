# Automatic proof progress

Task 01 starts at `9ab827ad576b4b2eb423d1106ef6cc11afead73e`. The observations below concern extracted GMIR values. They do not cover floating-point exceptions, the LLVM matcher, register assignment, instruction selection or an entire PR.

## How to use the checker

```sh
lake build
gmir prove examples/drop-nuw.mir --equiv --explain --certificate drop.gmir
gmir verify examples/add-zero.mir examples/drop-nuw.mir --equiv --output pairs
mkdir -p .build
python3 -m unittest tests.test_cli_automatic tests.test_live_pr tests.test_lanes tests.test_live_extraction
```

Forward refinement remains the default for standalone inputs. Read the JSON status even on exit 0. With `--equiv`, a checked refutation in either direction disproves equivalence. Otherwise unsupported takes precedence over unknown, and both proofs are needed for equivalence. A forward proof remains valid when the reverse fails.

The bare `gmir verify --pr NUMBER` applies the live patch and uses the existing changed-test extraction. In the report, function status, slice prefixes and source counts describe the forward question. A forward proof is classified as `EQUIVALENCE` for a proved reverse, `FORWARD_REFINEMENT` for a refuted reverse, or `FORWARD_PROVED_REVERSE_UNKNOWN` or `FORWARD_PROVED_REVERSE_UNSUPPORTED` for inconclusive reverse checks. Inspect `classification`, `equivalence`, `forward` and `reverse` for a comparable rewrite. The two directions refer to the same envelope. The legacy unique count counts distinct input rewrites. `checkedDirections` counts checked directions after deduplication. Missing and unchanged comparisons contribute no checked directions.

## Extending the model

For another pure opcode, check the parser signature, operand and result widths, flags, and allowed layouts. Implement its typed evaluation equation, including poison, in the model and expose it to the decoder and evaluator. For example, a unary operation can return a strict bit-vector function. A new composition of that operation with a comparison and a cast enters the same candidate iterator without adding an optimization rule. Unfolding `Expr.eval` and `Op.eval` selects the equations for the actual output expressions. An opaque helper may need a reusable simplification equation to close the resulting goal. No new foundational lemma was added here.

Single and batch search share direct proofs, sample witnesses, specialization, WordSym, bitwise and fact tactics, then the bounded semantics tactic. It eliminates output membership, unfolds the guard and observations and splits each shared input once per output. Limits are 32 nodes, four inputs, 64 output/case combinations and 400,000 Lean heartbeats for the semantics theorem. A miss is inconclusive. Pointwise scalable lifting uses `scalableValid_iff` after layout validation. There is no new mask or cross-lane model.

Version 1 forward certificates keep their original structure. Version 2 stores the original rewrite, typed bindings, layout, checker dependencies and directional records. Reversal swaps observations in order and rebuilds node indices in first-use order. Freeze choice maps are directional. Fixed projection models without reverse semantics report unsupported. A fresh process reconstructs and checks available evidence, including the transitive axiom audit, before publication. Missing evidence cannot establish a direction. The envelope contains neither timings nor search traces.

## Acceptance evidence

Each count below is local to its row. Repeated queries exercise different interfaces and should not be added to the matrix totals.

| Check | Measured result |
| --- | --- |
| Build | Clean Lake build completed 275 jobs. |
| Add zero | Two checked proofs both standalone and in a mixed equivalence batch. |
| Drop nuw | Forward proof and reverse refutation at i8 255. The reverse observations were 00 and poison. The default command returned PROVED with accepted format 1 evidence. |
| f32 ogt/olt | Included in the scalar matrix with a true guard. Both standalone directions replayed. |
| ogt/olt and oge/ole, f16/f32/f64 | Six scalar and six scalable equivalences, 12 + 12 accepted directional proofs via semantics. Each scalable output uses factor 4 for every positive runtime scale. |
| Guards and poison | Comparing two i13 products by zero gave two semantics proofs under both definedness guards. Removing the guards gave two checked refutations with poison on opposite inputs. |
| Freeze | Two independent choices to one shared choice gave a proof forward and a checked split-choice counterexample in reverse. |
| Budget isolation | A five-input comparison was unknown in both directions alongside add zero. An XOR followed by dropping nuw retained one proof and an open reverse. |
| Speculative goal isolation | With a nonzero input, a bitwise rewrite triggered a Lean simp failure. It now returns UNKNOWN while the two add-zero directions in the same batch replay. A one-heartbeat semantics tactic also exhausted its budget without hiding the adjacent proof. |
| Selection scope | A local live-path FPR extraction reported one checked forward slice and an unsupported reverse with no replay claim. |
| Fixed candidate timeout | Injecting a process timeout on the batch and its first fixed candidate left the first goal open and the other proved. The axiom audit still rejected an unexpected axiom. |
| Renamed f32 uge/ule | Two accepted proofs with a renamed operand. |
| f32 ogt/ole | Two accepted refutations. Equal inputs produce 0 and 1 on output 0 in the forward direction. |
| Two observations | Changing one XOR operand from 29 to 31 after FCMP and ZEXT left output 0 equal and refuted output 1 in both directions. |
| Single and batch | The unmodified two-output composition produced two semantics proofs per query. The full directional records matched after renaming the file and reversing batch order. |
| Unsupported and invalid | G_LOAD returned UNSUPPORTED (exit 3). Malformed text returned INVALID_INPUT (exit 2). A wave projection kept the forward proof and reported an unsupported reverse. |
| Rehashed envelopes | Replay rejected eight changes covering removal, duplication, direction, guard, factor, axioms, checker digest and witness. The checker file table already includes proof.py. |
| Audit and export | Independent elaboration of the exported swap passed. The WordSym diagnostic test rejected an audit that excluded propext. |
| Synthetic live extraction | A changed identity and a separate FCMP followed by ZEXT each had two checked proofs. Both FCMP directions used semantics. Dropping nuw produced one checked proof and one checked reverse refutation with one forward PROVED in the count and the same register boundary. A separate partial result retained one forward proof with reverse UNKNOWN. An unchanged function added zero proofs. |

## Limits

The input limit counts declared inputs. Replay is fail-closed and a replay process timeout still aborts the group. P1 and P2 remain future work. Phase 3 gates remain unverified. On a separate run against three live patches, the baseline did not compare functions that only the patched legalizer could handle outside fixed-point division. The extractor now compares the patched legalizer input and output when the triple and layout match. Three distinct rewrites had checked proofs in both directions. Six separate selection slices had checked forward proofs only. An unmodeled floating-point addition remained unsupported. These are checks of the extracted observations. The external inputs and evidence stay outside the repository.
