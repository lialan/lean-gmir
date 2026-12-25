# Pre-ISel verification of scalar integers

The [stage record](results-Bint.json) identifies the trunk, frozen inputs and
dependencies. The [stage A benchmark](baseline.md#ci-reproduction) remains
authoritative. The primary population has 4,098 changed functions unfiltered
and 2,171 in the integer filter, including rows shared with Bvec. The target
is 98% function decisions in that filter. Both rates are **CI pending**.
The CI artifact records the verdict, diagnostic, first blocker, scope and
replay by function. Consult each unresolved row of `functions.jsonl` with
its original ID and raw capture. No current list of residual failures or
claim of zero regressions is available ahead of CI.

## Reproduction

Before changing the product, the six historical inputs and the buggy pair
were matched to their frozen per-function hashes. The one local baseline
comparison was `ushlsat_i64`. It returned UNKNOWN with Lean budget exhausted.
Its two-result local statement is the merge of two 32-bit words, seven
unsigned saturating shifts by 10, then an unmerge, versus shifts by 60
and 10 followed by the same unmerge. The new proof of that local statement
compiled with the standard axioms. The function result and strict replay
remain CI pending, as do all other historical comparisons.

| Historical origin | Scalar obligation |
| --- | --- |
| combine-shift-imm-chain-shlsat | Seven pure chains, including both split 64-bit results and the signed cap. `sshlsat_2` also calls convergent readfirstlane. Keep the call and its context in the benchmark for G. |
| combine-binop-s64-with-s32-mask | Check all changed functions. In the high OR case the low word survives and the high word becomes 0xffffffff. The mutant returns 0xfffffffe. |
| combine-shl-from-extend-narrow.prelegal | Check the three masked scalar narrowings and the zero fold. Three vector changes also stay in the benchmark. |
| postlegalizer-combiner-buildvector-identities | Changed pairs have a vector endpoint. Bvec owns the vector reasoning. |
| postlegalizercombiner-select | Changed pairs have a vector endpoint. |
| postlegalizer-combiner-trunc-bitcast-buildvector | Changed pairs have a vector endpoint. |
| combine-shift-of-shifted-logic-shlsat | Retain the original `ushlsat_and_2` refutation. The source masks with 536870880 between shifts by 5 and 3. The target shifts the input by 8 and the mask by 3 before the AND. |

The matrix runs the following focused modules after the CI toolchain setup.
The historical fixtures come from the repository archive. The synthetic
pairs use pre-legalizer AMDGPU MIR with explicit live-ins and exit operands.

```bash
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest -v \
  test_preisel_scalar test_integer_flows test_legalizer test_shifts test_flags \
  test_scalar_pairs test_multi_result test_bits test_choice_production test_shared_choices
```

## Proof boundaries

* The pinned LangRef sections on llvm.sshl.sat and llvm.ushl.sat require
  a count below the value width. Each instruction checks this before Lean
  combines mathematical scaling factors. A signed chain can reach its cap
  at width minus one. A single oversized shift still produces poison.
  A repeated funnel operand reduces to a rotate of that same value.
* A low mask after widening exposes a truncation. Shift counts, sign bits,
  the original overflow guards and every free high bit stay in the statement.
  The masked tactic splits at most three inputs with one defined choice.
  A wider freeze can supply the projection of one target choice. For a
  deterministic source with only target ANYEXT sites, diagram exhaustion
  can fall back to the exact symbolic statement. It still requires the
  original local and composition proofs. Other diagrams can exceed budget.
* The existing count, reverse, byte swap, merge, carry, borrow, overflow,
  implicit-def and flag families keep their semantics. Their existing
  matrix controls exercise both directions, dead and live results, shared
  choices and non-adjacent consumers. No MIR instruction is expanded by
  these new tactics. The scalar regressions also observe an independent
  live result between two shifts and refute changing it.
* General Lean identities, complete poison cases and named regressions
  replace any sampling. No machine opcode or package dependency was added.
  The compatible arithmetic library's ISA shifts mask counts. Reuse the
  existing GMIR shift and saturation primitives for the LLVM poison rule.
  The single-context [execution boundary](../verification-scope.md) and
  the refusal of concurrent effects are unchanged.
* The archived Phase 2.7 results stay intact. The comparison reference
  requires function proofs for the former open high OR, narrow arithmetic,
  shifts, freeze and seven-bit addition in both copies of each capture.
  These are expectations. CI records the actual outcomes separately.
* Both [Phase 2.11 baselines](../phase211/changes.json) link the seven
  historical chains and the high OR transition to function regressions
  with strict replay. The Phase 2.11 Legalizer comparison covers memory
  and pointer workloads. Batch B checks the narrow integer Legalizer changes.
