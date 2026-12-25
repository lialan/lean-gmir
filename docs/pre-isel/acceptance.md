# Pre-ISel verification acceptance

The [ledger](coverage.json) freezes 6,243 function comparisons. Counts below
describe inputs only. All product measurements and replay results are **CI pending**.
Use NOT RUN before execution, PASS for satisfied duties, FAIL for observed
failures and BLOCKED for a recorded prerequisite.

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

| Stage | State | Required evidence |
| --- | --- | --- |
| A | NOT RUN | [Matrix checks](../../tests/test_preisel.py) for the freeze, pass reproduction, MachineVerifier and accounting. A CI table for every ID on the baseline product, first blocker for each unresolved row, diagnostic, wall time, peak RSS and strict replay of every claim. |
| Bint, Bvec | NOT RUN | At least 98% integer and 95% fixed-vector decisions on the primary cohort. Positive and negative shift, saturation, flag, mask and poison controls. Recheck all six historical families and retain the historical ushlsat_and_2 refutation. Explain every remaining failure. |
| 21-B through C | NOT RUN | Preserve the original 8 operations and 12 combinations within the expanded 16 operations and 26 combinations. Require all 26 P proofs, 26 R refutations and 26 B refusals at the prescribed level, plus the companion, real-pass, observability and provenance duties in the [batch plan](../gfx1250/plan.md). No foreign-target enablement. |
| Dfp, Dround | NOT RUN | At least 90% exact FP decisions. Positive and negative mandatory forms, signed zero, NaN choices, infinities, subnormals, forbidden contraction, flags and mismatched environments under explicit semantics. |
| E | NOT RUN | At least 90% ordinary memory and pointer decisions. Cross-region legalization proofs including all three [packed stores](../phase210/packing.md), and refutations for wrong bytes, addresses, alignment, extensions, masks and packing. |
| F | NOT RUN | Positive and negative cases per control-flow structure, checked predecessor and loop duties, rejection of invalid mappings, cache and replay binding to the entire function. |
| G | NOT RUN | Real transformation, assumptions, positive proof, negative case and unsupported-context refusal for each enabled intrinsic. |
| Close, H | NOT RUN | All mandatory duties, full matrix and source audit. Every new or retained claim strictly replayed. Zero loss under identical contracts, wrong decisions, fuzzing, unexplained regressions or new timeouts and OOMs on previously decided mandatory cases. |

At closure report verdict counts, median and p95 wall time, peak RSS, cold and
warm cache behavior, replay cost and proof reuse by pass, opcode family and
type class. Record each open limitation and reproducer. Compare outcomes
under identical inputs, direction, observations and assumptions. A new
precondition or omitted instruction cannot discharge an earlier obligation.
