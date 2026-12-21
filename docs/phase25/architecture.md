# Verification architecture after Phase 2.5

lean-gmir has one production verification pipeline. Commands differ in how they
acquire a program pair. They share proof search, acceptance, verdicts, evidence
and replay. The [inventory](inventory.md) records the state before this change.
The [acceptance record](acceptance.md) has the measured results.

## Call graph

Before:

```text
verify --pr                         -> live_pr, live_ir -> verify_batch
verify FILES                        -> verify_batch
validate, review, diff              -> gisel.directions -> subprocess `gmir prove`
pass, offline, diff --forward       -> Batch -> regions  ----+
                                             -> whole-function rewrite -+-> Case.merge
```

After:

```text
diff, review, pass, offline         -> gisel.forward_row -> Batch.add    (function pair)
verify --pr N --base-llc --head-llc -> gisel.review ------^
validate, verify FILES, prove       -> Batch.local                       (local statement)
verify --pr N                       -> live_pr, live_ir -> Batch.local

Batch.finish
  Case: graphs -> contract -> alignment -> regions -> relation discovery -> local goals
  verify.verify_batch -> proof.prove_batch or proof.equivalences  (search, untrusted)
                      -> proof.checked_results                    (fresh replay process)
  Case.settle   bind each certificate to its region
  Case.compose  Lean theorem Program.Refines or Program.Total, or a checked refutation
  run.json, evidence/*/manifest.json
verdict.summary -> report.json, exit code

replay --evidence DIR --strict -> region_replay.strict   (no search)
replay CERTIFICATE             -> proof.replay_many      (no search)
```

A new tactic belongs in `proof.tactics` or `proof.direct`. Every command then
uses it, because `prove_batch` has no command-specific branch.

## Two kinds of request

| | Function pair | Local statement |
| --- | --- | --- |
| Input | Two complete snapshots and a function name | One rewrite with its guard |
| Contract | `ComparisonContract/v1`: entry inputs, ordered observations, admissible domain, target, conclusion | Typed DAG, guard, layout and conclusion |
| Conclusions | `behavioral_refinement` ([Phase 2.6](../phase26/refinement.md)), `total_on_admissible_inputs` | `rewrite_refinement`, `equivalence` |
| Deciding basis | `function-theorem`, `function-refutation` | `region-certificate` |
| Scope | `Function` | `ValueSlice` |

A local statement never becomes a function claim. `gmir verify --pr` without
compiler builds produces local statements about changed tests, so `PROVED`
there does not cover a complete function.

### Direction

Every request asks whether the new program refines the old one. A command that
checks both directions submits two requests with the programs exchanged.
`comparison` names the snapshots on both sides.

| Command | Forward comparison |
| --- | --- |
| `diff`, `pass`, `offline` | `base.after_refines_base.before` |
| `offline`, patched pair | `patched.after_refines_patched.before` |
| `review`, `verify --pr` with two builds | `patched.after_refines_base.after` |

The reverse request exchanges the two names, for example
`base.before_refines_base.after`. Replay loads the snapshots through these
names. A proof therefore cannot be relabelled as the other direction.

For a local statement, `--equiv` asks for both directions in one envelope. The
bare `verify --pr` requests only the forward direction and records the reverse
as a diagnostic. The reverse never changes the forward claim.

### Semantic identity

`semanticKey` identifies the obligation. For a function it covers the contract
and both programs without their printed form. For a local statement it covers
the typed DAG, guard, layout, direction, conclusion and checker version.
Command names, paths, PR numbers, register names and source locations are
excluded.

## Acceptance and verdict

`verdict.py` is the only verdict policy.

- A function is `PROVED` or `REFUTED` only through a Lean theorem about the
  requested conclusion.
- `REGIONS_PROVED` and `REGIONS_REFUTED` are local results. The summary counts
  them as unknown.
- Equivalence needs two proofs. One checked refutation refutes it.
- `PARTIAL` needs at least one proof. A scope with no attempt is `EMPTY` or
  `UNSUPPORTED`, never a success.
- If a patch changes the MIR printer, parser or opcode set, the capture is not
  trusted. The function stays `UNKNOWN`, even if a theorem was found.

The [reference](../reference.md#scope-summary-and-strict-ci) lists the exit codes.

## Evidence and strict replay

`run.json` lists every claim and its manifest. A function manifest is
`EvidenceManifest` from RegionCore. A local manifest is `RegionStatement/v1`.
Strict replay performs these checks.

1. The index and the manifest directories match one to one, with digests.
2. Comparison, function, input, pass, direction, conclusion and semantic key
   are recomputed from the stored inputs.
3. Snapshots are parsed again. Graphs, contract, regions and bindings must agree.
4. `leanchecker` rechecks the compiled libraries `GMIR` and `RegionCore` once. Every local certificate is
   checked in one fresh process.
5. The function theorem or refutation is rendered again and checked by Lean.
6. The status must match the evidence. A decided function cannot be reported as
   open, a changed function cannot be reported as unchanged, and an untrusted
   capture cannot be reported as decided.

Replay returns a `summary` computed from the indexed claims. `report.json` is a
view for readers. Replay does not read it, so do not use it as evidence.
Comparisons without two functions appear only in `report.json`.

A cached certificate skips search. It is replayed like a new one.

## Trust boundary

Trusted:

- The Lean kernel, the pinned toolchain, and the axioms `propext`,
  `Classical.choice` and `Quot.sound`.
- The GMIR semantics in Lean.
- The MIR reader, graph builder, return convention and target description.
- The rendering of statements, and the Python binding checks for rows that have
  only local evidence.
- Extraction in `live_pr`, `live_ir`, `slices`, `live_slices` and `ir`, which
  chooses the local statement for a changed test.
- The capture and its stated provenance. Digests detect changes. They do not
  authenticate the producer.

Not trusted: alignment, relation discovery, sampling, proof search, the
composition proposal, the certificate cache and the compiled transport.
`--compiled` never yields `PROVED`.

## Command line

| Command | Pair | Directions |
| --- | --- | --- |
| `verify FILES`, `prove FILE` | Supplied rewrite | Forward, or both with `--equiv` |
| `verify --pr N` | Changed tests on patched main | Forward claim, reverse diagnostic |
| `verify --pr N --base-llc --head-llc`, `review` | Output of two builds | Both |
| `diff` | Two dumps | Both, or forward with `--forward` |
| `pass` | Before and after a pass | Forward |
| `offline` | Saved snapshots | Forward |
| `validate` | LLVM IR and its translation | Both |

`prove` is an alias for `verify` on one file that returns the certificate.
`verify --pr` with two builds is an alias for `review`. There is no option that
selects an engine, and no fallback when the pipeline gives no answer.

`check`, `eval`, `analyze` and `export-lean` make no verification claim.
`export-lean` runs the shared search and prints Lean source.

## Migration

| Previous item | Now |
| --- | --- |
| `gisel.verify` subprocess | Deleted. All goals go through `Batch`. |
| `Case.merge`, the `legacy` field, basis `legacy-rewrite` | Deleted. No result of another engine can decide a function. |
| `gisel.compare_pass` | Deleted. It built one rewrite for a complete function. |
| Registry, WordSym, bitwise, fact and semantics tactics | Kept as strategies for canonical local goals. |
| Target models, such as NEON banks and MIPS words | Kept for supplied rewrites and for the live extraction that uses them. |
| `RunIndex/v1` revision 2 | Revision 3 adds `direction` and `semanticKey` and removes `legacy`. |
| Standalone certificates | Replay needs the checker that wrote them, as before. |

Changes that can affect a consumer:

- A straight function that the old path proved as one rewrite can now be
  `REGIONS_PROVED`, for example when an instruction carries `samesign`. The program
  renderer does not model that flag. Phase 2.6 added the other integer flags
  ([Arithmetic flags](../phase26/flags.md)).
- `diff` and `review` report complete functions. They no longer return `CFG_`,
  `SLICE_` or `MEMORY_OPERAND_CHANGE` rows. A function with memory accesses is
  `UNSUPPORTED` or keeps only local results.
- `pass` no longer builds the AArch64 register bank and interleaved store
  models. Supply such a rewrite to `gmir verify`.
- The reverse rows of `diff` and `review` have their own `comparison` value.
- Evidence directories from earlier versions need the matching earlier checker.

## Limitations

- Function claims cover captured GMIR. They do not cover the pass
  implementation, later passes or final assembly.
- General memory, irreducible loops and unmodeled flags remain gaps.
- The reverse of the guarded division examples is open. Search records the
  attempt and keeps the forward proof.
- Function equivalence is two directed theorems. There is no single theorem for
  both, and `--equiv` applies to local statements only.
- One proof that exceeds the 90 second Lean limit during replay stops the
  command. A group that exceeds it is split first.
- Assembly inputs need a new capture adapter and semantic provider. They can
  reuse the contract, composition, verdict and replay.
