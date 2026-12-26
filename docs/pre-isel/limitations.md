# Pre-ISel verification limitations

**Release BLOCKED.** The post-Close measurement is for
`ae9f5c8f204cb16f5a9b40b9e4372ed2c43af6db` only.
See [acceptance](acceptance.md) for the distinct local baseline and [ledger](results-H.json)
for both measured revisions, tools, artifact hashes and integrated commits.
The [function table](functions-H.tsv) identifies each unresolved comparison,
its first diagnostic and the recorded cause. K is the zero-based Stage A index.
Keep both the original bytes and the [frozen scope](scope.md).

## Capture findings

* RegBankSelect uses the pinned compiler's default mode for each complete
  pass list. The 19 files requesting both `-regbankselect-fast` and
  `-regbankselect-greedy` contribute one comparison per function and pass
  list. The benchmark does not measure both modes separately. For example,
  `regbankselect-implicit-def.mir` has different checks for those modes.
* **Invalid**. The pinned printer emits floating literals the same MIR reader
  rejects with `expected a floating point literal`. The canonicalize case
  `test_splat_SNaN_and_QNaN_padded_with_undef` fails on both sides. The five
  legalize-fpow cases test_fpow_f16, test_fpow_f32, test_fpow_v2f16,
  test_fpow_v2f32 and test_fpow_v3f32 fail on the new side. Preserve all
  seven diagnostics and the original bytes. No replacement constant is used.
* **Noncomparable**. The legalizer or another requested pass left failedISel
  on 57 new sides. In postlegalizer-combiner-unmerge-undef the new body of
  split_unmerge_undef has no instruction, also in history. Six opcode B
  controls deliberately have incompatible machines.
* Two historical capture attempts had no usable pair. The old summary records
  combine-fold-binop-into-select and legalize-trap separately. The pinned
  capture retains their fresh pass boundaries. Prior results never substitute
  for a new run. Recheck combine-shift-imm-chain-shlsat,
  combine-binop-s64-with-s32-mask, postlegalizer-combiner-buildvector-identities,
  postlegalizercombiner-select, combine-shl-from-extend-narrow.prelegal and
  postlegalizer-combiner-trunc-bitcast-buildvector against the baseline.
* D1-fold and D2-fold in the opcode ledger produce UBYTE0 instead of the
  requested byte fold. They remain missed matches. The 21 real P pairs and
  four real companions have separate identities from directed controls.
  Retain original upstream cases even when their intermediate results lack
  observable exits.

## Interpretation

A structurally changed body can be a register renaming or change only dead
code. LLVM acceptance, observable target coverage and formal decision are
separate checks. The index records printed LLTs and physical operands without
inventing types. Unknown effects require refusal. Descriptor-based addressing
needs descriptor layout, bounds and addressing semantics. Approximate math
needs an accuracy contract. Neither gap permits silently dropping an operation.
No search over concrete inputs is used. The named regressions and exact
archive checks replace any sampled comparisons.

## Reproduce a row

For example, in the unpacked `pre-isel-51815135920-1` artifact inspect K=2082.
Use the corresponding `pre-isel-51797979425-1` table for its earlier diagnostic.

```bash
K=2082
sed -n "$((K+1))p" "$ARTIFACT/functions.jsonl" |
  jq '{id,sourceSHA256,inputSHA256,group,scopes,verdict,firstBlocker,undecidedCause,
       exactFPCause,scope,direction,assumptions,contractHash,replay,exit,replayExit,evidence}'
```

Use `pre-isel-raw-2` for that example (K modulo 16). Extract `raw.tar.zst`
into a fresh directory. Compare `inputs/2082.before.mir` and `inputs/2082.after.mir`
with the two hashes in order, then inspect `raw/2082` and `raw/2082.replay`.
Each has stdout, stderr and code. Look under `out` for available reports.
Use the [CI recipe](baseline.md#ci-reproduction) on the corresponding revision
to repeat the forward diff with a fresh output directory and independent strict replay.
For claims check the full contract, manifest, theorem or refutation, input identity
and replay, including `memory-interference:no-other-agent` for each access.
A successful replay of a slice cannot decide the function.
[Offline reproduction](report-H.md) needs only the two merged artifacts and this repository.

If the raw CI artifact has expired, recover the exact input pair from the
repository. Set K to any index in the function table, for example 6107 for
G1-R or 6151 for the wide multiply. This recovers inputs only. Certificates,
replay logs and full contracts still require the corresponding CI artifacts.

```bash
K=6107
PYTHONPATH=docs/pre-isel python3.13 -B -S - "$K" <<'PY'
from itertools import islice
from pathlib import Path
import sys
import preisel as p

k = int(sys.argv[1])
row = p.load()[1][k]
doc = p.unpack(p.HERE / "captures.json.xz")
meta, name, texts = next(islice(p.pairs(doc), k, None))
assert row["id"] == "/".join((meta["population"], meta["origin"], meta["stage"], name))
assert [p.sha(t.encode()) for t in texts] == row["inputSHA256"]
out = Path(".build/phase25/H/inputs")
out.mkdir(parents=True, exist_ok=True)
for side, data in zip(p.SIDES, texts, strict=True):
    path = out / f"{k}.{side}.mir"
    path.write_bytes(data.encode())
    print(path, p.sha(path.read_bytes()))
PY
```

## What still prevents release

The primary 2,797 undecided changes include 2,254 UNSUPPORTED, 281 UNKNOWN,
17 INVALID_INPUT, 221 NO_GMIR_CHANGE, 12 REGIONS_PROVED and 12 REGIONS_REFUTED.
History has 258 undecided changes. Opcode cases, companions, misses and upstream
have 42, 1, 2 and 40 respectively. All remain in the [table](functions-H.tsv),
including expected refusals. Outside the changed sets the 1,419 unchanged,
six invalid and 65 noncomparable comparisons earn no decision credit.

**At least 2,207 more primary comparisons need function decisions.**
Select the 2,797 undecided primary changes in [functions-H.tsv](functions-H.tsv)
and keep each K with at least one filter once. This gives 2,409 rows,
including 1,894 UNSUPPORTED. Every one belongs to integer, exact FP or
ordinary memory and pointer, including all 865 undecided fixed vectors.
Those three filters allow at most 43 + 64 + 95 = 202 distinct misses in
total. Subtracting 202 once gives lower bounds of 2,207 decisions overall
and 1,692 from UNSUPPORTED even if all other outcomes become decisions.
The vector limit of 70 still applies within this set. The remaining 388
unfiltered-only rows cannot reduce any of these deficits.

The [Close audit](limitations-Close.md#why-more-instruction-rules-alone-cannot-meet-the-targets)
counts pairs with one block and an empty observation list on **both** sides.
Stage A and post-G have 728 such primary changes. Post-Close has **720**.
The eight ordered GDS annotations at K=3920–3927 account for the difference.
They fall outside all four filters. Both CI tables retain 850 first diagnostics
of `no observable output`. Of these, 715 overlap the post-G structural count
and 707 overlap the post-Close count. The other 13 of the 720 stop earlier.
None of the 720 has a function decision.

The [contract](../../region-core/python/region_core/contract.py#L184) requires an
observed register or observed memory. Even deciding every other row would
leave the following minimum deficits. These are bounds under the current
observation and effect rules, separate from measured coverage.

| Filter | Empty pairs | Unobservable or prohibited subset | Allowed misses | Minimum deficit | Examples |
| --- | ---: | ---: | ---: | ---: | --- |
| Integer | 451 | 416 | 43 | 373 | K=791 ends with S_NOP |
| Fixed vector | 111 | 106 | 70 | 36 | K=791 has three 16-bit elements |
| Exact FP | 117 | 78 | 64 | 14 | K=1359 also ends with S_NOP |
| Ordinary memory and pointer | 96 | 96 | 95 | 1 | K=4865 computes an unused pointer, K=3909 has ordered LDS effects |

The first three bounds exclude intrinsics, memory operands and physical writes
on either side. The last counts 88 such pairs, four update.dpp pairs without
memory observations (K=4038–4041) and four ordered ds.append/consume pairs
(K=3909–3910 and 3912–3913). More proofs on observable rows alone cannot close
these deficits. Turning temporary values into outputs, ignoring effects or
moving rows between filters would invalidate the comparison.
K=91 illustrates a different obstruction, an indirect PC transfer outside modeled exits.

For concrete examples, compare the last instruction on both sides of K=791
and K=1359. Each uses the rebuilt three-element vector as an implicit operand
of `S_NOP`. Neither writes it to an exit register. K=4865 ends at the virtual
result of `G_PTR_ADD` with no load or store. Proving the arithmetic in each
example would still leave the function without a contract observation.

Only three pass boundaries contribute to these lower bounds. The combined
register-bank boundary alone accounts for 341 of the 416 integer cases.
The columns overlap. Each column sums to the corresponding subset above.

| Pass boundary | Integer | Fixed vector | Exact FP | Ordinary memory and pointer |
| --- | ---: | ---: | ---: | ---: |
| `legalizer` | 26 | 34 | 15 | 2 |
| `reg-bank-select` | 49 | 0 | 0 | 20 |
| `amdgpu-reg-bank-select,amdgpu-reg-bank-legalize` | 341 | 72 | 63 | 74 |

To reproduce the counts, select the filter in `filters` and count rows
marked `restricted` in `observationLimit` in [functions-H.tsv](functions-H.tsv).
For memory include `ordered LDS` and `update.dpp` as well. The pass is the
third component of the primary ID. The markers describe existing inputs only.
Each row remains in the denominator.

The four limits cover **590 distinct primary changes**. The integer, exact FP
and memory subsets here are pairwise disjoint. They need at least
373 + 14 + 1 = **388 distinct decisions** inside those subsets even if every
other comparison succeeds. All 106 vector rows already occur in those three
subsets (89, 15 and 2 respectively). With only 43 integer misses allowed,
at least 46 of the 89 integer vectors would have to be decided. This already
exceeds the vector deficit of 36. Adding 36 again would double count.
These are necessary conditions, with no credit for an empty observation
or a prohibited effect. The open question is what full function behavior
can legitimately be compared for a fixture with no output such as K=791.

### Integer target and the observation rule

The conflict can be reproduced with three LLVM files at the combined
register-bank boundary. Select changed LLVM integer rows whose source ends
in `G_AND`, `G_OR` or `G_XOR`. Allow only those operations, COPY, merge,
unmerge and vector concatenation on both sides, with no flags. This selects
16 rows each from `regbankselect-and.mir`, `regbankselect-or.mir` and
`regbankselect-xor.mir`. The [ledger export](report-H.md#assemble-the-release-ledger)
checks this selection before reading the verdicts for these rows.

For example, [K=4083](#reproduce-a-row), `and_s32_ss`, copies the live-ins
`$sgpr0` and `$sgpr1` to virtual registers and ends in
`%2:_(s32) = G_AND %0, %1`. The new body assigns the SGPR bank to all three
registers and ends in `%2:sgpr(s32) = G_AND %0, %1`. Neither body returns
the temporary or copies it out. All 48 distinct pairs passed the frozen
MachineVerifier checks. None has a [terminal physical output copy](../../integration/region_graph.py#L671-L682),
return or memory access. Both runs report UNSUPPORTED with `no observable output`
and rejected replay for each pair.

The integer target requires 2,128 of 2,171 decisions. These 48 cases alone
leave at most 2,123 under the present contract, even if every other row
is decided. This bound needs no assumption about `S_NOP`, indirect transfers,
intrinsics or ordered effects. These cases already belong to the 416 above.

### Remaining work on rows with observations

There are **2,058 undecided primary changes with observations on both sides**.
The following counts use the two nonempty observation lists in the post-Close
table. A printed observation alone cannot establish a valid contract or make a
transformation provable. All examples below report UNKNOWN.

| Filter | Undecided with both lists | UNKNOWN | Open Lean goal | Open memory relation | Budget | Example with a remaining proof obligation |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Unfiltered | 2,058 | 281 | 103 | 93 | 85 | K=83 exceeds the DAG or poison budget. |
| Integer | 790 | 145 | 82 | 0 | 63 | K=496 replaces exact signed division by exact unsigned division after masking both operands. |
| Fixed vector | 754 | 140 | 27 | 49 | 64 | K=498 changes the division on two elements and returns both results. |
| Exact FP | 410 | 44 | 21 | 5 | 18 | K=162 folds a shift and byte conversion into UBYTE1. |
| Ordinary memory and pointer | 573 | 96 | 0 | 93 | 3 | K=136 loads two bytes and rebuilds the extended elements. The sequential block relation remains open. |

Of the 2,058 rows, 1,517 report UNSUPPORTED, including 124 with the diagnostic
`no observable output`. The other outcomes are 281 UNKNOWN, 221 NO_GMIR_CHANGE,
15 INVALID_INPUT and 12 each of REGIONS_PROVED and REGIONS_REFUTED.
The last three numeric columns partition UNKNOWN by the first reported cause.
Of the 85 resource limits, 62 concern the verifier, 15 the DAG or poison
budget and eight Lean. Use `group=changed`, the `llvm/` and `kernels/` IDs,
`observationSides=2` and `postClose=UNKNOWN` in [functions-H.tsv](functions-H.tsv)
to locate each obligation by `filters` and `cause`.
The remaining 739 undecided primary rows have two empty observation lists.
Of those, 720 have one block on each side.

Even if every other input were decided, each filter could leave at most its
allowed misses in this set. Subtract that allowance from each count separately.
The last column assumes that every other verdict, including UNKNOWN, can be resolved.

| Filter | Allowed misses | Decisions needed among the 2,058 | Of those 2,058 currently UNSUPPORTED in this filter | Decisions needed from UNSUPPORTED |
| --- | ---: | ---: | ---: | ---: |
| Integer | 43 | 747 | 502 | 459 |
| Fixed vector | 70 | 684 | 554 | 484 |
| Exact FP | 64 | 346 | 342 | 278 |
| Ordinary memory and pointer | 95 | 478 | 408 | 313 |

Among these rows, integer is disjoint from both exact FP and memory.
Exact FP and memory share 47 undecided rows, 39 of them UNSUPPORTED.
Allowing every shared row to count twice gives a lower bound of
747 + 346 + 478 − 47 = **1,524 distinct additional decisions**.
At least 459 + 278 + 313 − 39 = **1,011** must come from UNSUPPORTED.
The vector requirement still applies independently. These bounds omit it
to avoid counting the same rows again. Resolving only the observation
contract and the open proof goals would leave a substantial support gap.

The filter counts overlap and leave the frozen denominators unchanged. To inspect
each example, use the [row recipe](#reproduce-a-row) with the given K and
compare `.before.observations`, `.after.observations` and the two instruction lists.

### Changed MIR with no GMIR change

In both runs, 221 of the 4,098 primary changes report `NO_GMIR_CHANGE`.
All 221 have observations on both sides, a contract hash and an accepted
replay with null scope. None belongs to the 590 restricted rows above.
Of these 221, 196 belong to at least one filter. The overlapping counts
are 115 integer, 52 fixed vector, 24 exact FP and 60 memory and pointer.
Select `group=changed`, primary IDs and `postClose=NO_GMIR_CHANGE` in the
[function table](functions-H.tsv) and count each membership in `filters`.

The 115 integer cases alone exceed the 43 permitted misses by **72**.
They are split between `reg-bank-select` (16) and the combined AMDGPU
register-bank boundary (99). This bound applies even if the observation
issue is resolved. The 1,524 bound already includes this subset.
On the H trunk the [comparison](../../integration/regions.py#L190)
checks graph digests with the side label cleared. [Strict replay](../../integration/region_replay.py#L405-L409)
requires the unchanged verdict for equal pre-ISel graphs without a hidden
change. A function decision would require a checked function proposition
and corresponding replay support. Reclassifying the verdict would be unsound.

Compare the frozen bodies using the [row recipe](#reproduce-a-row).
In 211 rows the indexed instruction lists agree. For example, K=4344
changes `%0:_(s32)` to `%0:agpr(s32)` on a COPY from `$agpr0` and still
copies the value to `$vgpr0`. In four Legalizer rows (K=805, 807, 811, 813)
the lists differ by an address-space cast becoming a bitcast. The remaining
six rows (odd K from 3721 to 3731) retain a volatile load and the
`volatile-effect` diagnostic. Keep those effects refused even when the
printed changes only affect register banks and numbering.

### Combined effect on the four targets

The 590 restricted changes and the 196 filtered `NO_GMIR_CHANGE` rows
are disjoint. Each filter has **one** allowance for misses across both
groups and the rest of the benchmark. Even if every other change succeeds,
the two groups together require the following additional function decisions.

| Filter | Restricted | NO_GMIR_CHANGE | Combined | Allowed misses | Decisions needed |
| --- | ---: | ---: | ---: | ---: | ---: |
| Integer | 416 | 115 | 531 | 43 | 488 |
| Fixed vector | 106 | 52 | 158 | 70 | 88 |
| Exact FP | 78 | 24 | 102 | 64 | 38 |
| Ordinary memory and pointer | 96 | 60 | 156 | 95 | 61 |

Select primary changes with a filter and either an `observationLimit` marker
or `postClose=NO_GMIR_CHANGE`. Count each K once. Integer, exact FP and
memory cover all 786 rows. Only K=4702, 4711 and 4712 occur in two of these
three filters. All three belong to exact FP and memory. Even granting
double credit within those two filters, at least **488 + 38 + 61 − 3 = 584**
distinct decisions are necessary. The 88 vector decisions must also be met
within this population. The 584 are part of the 2,207 overall lower bound.

For example, 86 of the 115 integer rows with unchanged graphs report
`no GMIR change` as their first diagnostic. The other 29 report
`nondeterministic-value` (26), `unmodeled-opcode` (2) or `target-model` (1).
If only the 86 received proofs, the remaining 29 would use 29 of the 43
allowed integer misses. K=3891, for instance, lacks the wave execution
state needed for `llvm.amdgcn.ballot`.
Graph identity alone discharges none of the outstanding semantic obligations.

### Single-block changes with physical outputs

Even if every other case were decided, **at least 621 additional decisions**
would be needed on the following 823 primary changes. Each has a frozen
filter, one block on each side and a final COPY to a physical register
on each side. The only instructions are COPY and `G_*` operations outside
`G_AMDGPU_*` and `G_INTRINSIC*`. Both endpoints passed MachineVerifier.
Count post-Close nondecisions other than `NO_GMIR_CHANGE` here. All original
rows still enter the [coverage calculation](acceptance.md#decisions-and-thresholds).

| Filter | Undecided in this group | Allowed misses across the whole filter | Minimum decisions needed here |
| --- | ---: | ---: | ---: |
| Integer | 414 | 43 | 371 |
| Fixed vector | 443 | 70 | 373 |
| Exact FP | 173 | 64 | 109 |
| Ordinary memory and pointer | 253 | 95 | 158 |

The [ledger export](report-H.md#assemble-the-release-ledger) counts each K once.
Integer, exact FP and memory together cover all 823 rows, including the
443 vectors. They allow at most 202 distinct misses, leaving 823 − 202 = 621.
Of the 823, 614 report UNSUPPORTED, so at least 412 of those must be decided.
These bounds overlap the 1,524 above. The seven missing target models and
the observation rule for empty exits cannot by themselves resolve this group.

Use the [row recipe](#reproduce-a-row) for K=37, where the Legalizer replaces
a merge, extract and `G_ANYEXT` with a constant. The high bits still need
a justified choice. At K=227 the combiner removes a `G_FCANONICALIZE` before
`G_FMAXNUM_IEEE` and the FP choice relation remains open. At K=2025 the
Legalizer splits an AS4 load into 16 and 12 bytes. The second address uses
`nuw inbounds G_PTR_ADD` and needs an object bound. Both [load regressions](#failed-regression-and-missing-evidence)
also belong to this group. None of these examples has a function claim.

### Printed observations without a function output

For the 124 UNSUPPORTED rows with two lists and `no observable output`,
[Stage A](preisel.py#L227) records the printed exit or effect. The
[graph importer](../../integration/region_graph.py#L596) separately derives
the values observed by a supported return or a terminal sequence of copies.
Of these rows, 106 have an indirect transfer on both sides.

| Printed transfer | With implicit operands | Without | Examples |
| --- | ---: | ---: | --- |
| `S_SETPC_B64_return` | 41 | 1 | K=91 uses an undefined PC. K=273 reads `$sgpr30_sgpr31`. |
| `S_SETPC_B64` | 39 | 25 | K=2650 has only the PC operand. |

Neither transfer belongs to the importer's return set. Even the 80 rows
with implicit operands require a justified exit and register mapping.
The other 18 rows comprise two functions without returned values (K=1350
and K=3845), six exports (K=3880–3885), eight ordered GDS effects (K=3920–3927)
and two direct LDS loads (K=3954–3955). K=3845 has two exits and counts
once. The effect cases must retain their effects even without a return.
None of these 124 rows enters the empty-list bound.

### Examples by area

| Area | Reproducible limitation on the measured product |
| --- | --- |
| [Integers](limitations-Bint.md) and [vectors](limitations-Bvec.md) | K=1935 now proves aligned insertion and K=1866 proves the address field. K=1901 splits an element, K=1932 mixes a pointer with vector lanes and K=1939 has unequal field and lane widths. Keep choice, freeze, flag, poison and layout obligations. |
| [Exact FP](limitations-Dfp.md) and [rounding](limitations-Dround.md) | Of 527 undecided exact FP changes, CI attributes 181 to proof search, 173 to composition, 109 to semantics, 40 to environment and 24 to format. K=217 lacks a format for s16. K=1685 has unresolved choices and no precision contract for afn. K=224 is approximate exp2. Untyped halves and unresolved modes supply no format or rounding premise. |
| [Memory](limitations-E.md) | K=1979 needs buffer descriptor and address semantics. K=2181 has an inbounds obligation. K=934 refuses an atomic effect. The 208 changed ordered-effect rows across populations produce 200 UNSUPPORTED, six NO_GMIR_CHANGE and two local refutations. No function claim follows. |
| [Composition](limitations-F.md) | K=4960 has a local proof and an unresolved operand condition. K=4134 has no reachable function witness. K=3710 has a volatile effect even though a region refutes. Missing PHI, predecessor, loop or event evidence cannot be discharged by a local result. |
| [Intrinsics](limitations-G.md) | All 12 changed kernels are UNSUPPORTED. K=0 has an unmodeled memory attribute and K=3 lacks a preload relation. K=635 needs convergence, EXEC and hardware lane values. A vector index cannot supply them. A readlane also needs a uniform selector and participating source. |
| Limits and import | K=83 exceeds the DAG or poison budget, K=735 exhausts Lean's budget, K=1016 hits a verifier limit. Across all rows these reasons occur 15, 8 and 62 times. K=921 reports a definition after use. K=805 imports unchanged despite a changed printed body. |

Memory claims are sequential in one execution context, at most one wave.
No other agent changes bytes read or observes intermediate states.
This is the explicit interference condition, including for global and LDS memory.
No inference of privacy, disjointness, alignment, bounds or permission follows.
Volatile, atomic, fence, barrier and unknown effects must remain visible and refused.
K=3920–3927 illustrate the difference between a diagnostic and an effect inventory.
Close adds the ordered AS2 read/write and M0 to both endpoints of those eight rows.
The original first blocker and cause precede this annotation. The absence of an
observed return in that text cannot make the GDS operation pure.

## Changes in the first blocker

Compare `postGFirstBlocker` and `firstBlocker` in the [function table](functions-H.tsv).
Of 126 differences, 66 accompany new proofs and two accompany the
[load regressions](#failed-regression-and-missing-evidence). The other 58
are all LLVM Legalizer inputs with the same verdict in both runs.

| Group and verdict | Post-G first blocker | Post-Close first blocker | Rows | Example K |
| --- | --- | --- | ---: | ---: |
| Changed, UNSUPPORTED | unmodeled-type | nondeterministic-value | 10 | 864 |
| Changed, UNSUPPORTED | unmodeled-type | unowned-node | 24 | 865 |
| Changed, UNSUPPORTED | unmodeled-multi-result | instruction-flags | 9 | 2081 |
| Changed, UNSUPPORTED | unmodeled-effect | instruction-flags | 12 | 2217 |
| Unchanged, NO_GMIR_CHANGE | unmodeled-type | nondeterministic-value | 2 | 3363 |
| Unchanged, NO_GMIR_CHANGE | unmodeled-type | no GMIR change | 1 | 3376 |

A different first diagnostic cannot establish that the earlier obligation
was discharged. Of the 60 new proofs previously marked UNSUPPORTED,
59 had type blockers and one had an ambiguous undefined value at K=138.
The six previously marked UNKNOWN had four open Lean goals and two
exhausted Lean budgets (K=637 and 5698).
The 85 post-Close budget diagnostics already occurred on the same inputs
after G. These internal limits are distinct from process timeouts and OOMs.

## History and retained outcomes

These six origins have the same counts separately in history and in the primary LLVM inputs.
The table includes unchanged controls. Different targets can still have different blockers.

| Origin | Post-G P | Post-Close P | Remaining UNSUPPORTED | Unchanged |
| --- | ---: | ---: | ---: | ---: |
| combine-shift-imm-chain-shlsat | 4 | 7 | 1 | 0 |
| combine-binop-s64-with-s32-mask | 16 | 16 | 0 | 1 |
| postlegalizer-combiner-buildvector-identities | 5 | 5 | 0 | 2 |
| postlegalizercombiner-select | 1 | 1 | 2 | 1 |
| combine-shl-from-extend-narrow.prelegal | 7 | 7 | 0 | 1 |
| postlegalizer-combiner-trunc-bitcast-buildvector | 6 | 6 | 0 | 0 |

K=5696 reports architecture mismatch for the historical `sshlsat_2`.
K=635 reports the missing wave context in the primary case.
K=3665–3666 and 5907–5908 cannot model the return operand `$vgpr0`.
The 15 retained historical shifts K=5703–5717 include the `ushlsat_and_2`
refutation at K=5712, also REFUTED at K=650. K=3210–3212 are the three
[packed stores](../phase210/packing.md) with alignments 1, 2 and 4.
All 18 matched expectations under strict replay.

The `archive` column joins the 771 older corpus5 records by file stem and function.
Of 129 old function proofs, 128 still report PROVED. Of 12 old function refutations,
10 still report REFUTED. Three now report UNSUPPORTED in **both** CI tables.
K=5331 has an architecture mismatch, K=5376 and K=5944 lack an FP format.
K=5950 was a slice proof and now reports a volatile effect.
These old records lack matching v3 contracts. Keep the separate
[withdrawn witness record](../phase210/withdrawn.md). No older evidence is reinstated.

## Decisions with and without a frozen expectation

The benchmark reports no conflicting decisions in either run. To see what this
checks, group function claims by the Stage A `expected` field. In the
[function table](functions-H.tsv) a dash in that column means there was no
prescribed verdict. The 51 matches comprise 18 retained claims and 33 opcode
decisions. Boundary refusals and unfulfilled expectations stay outside these
counts. All 66 additional proofs lack a prescribed verdict.

| Frozen verdict | Post-G P | Post-G R | Post-Close P | Post-Close R |
| --- | ---: | ---: | ---: | ---: |
| Matches the decision | 24 | 27 | 24 | 27 |
| None | 1,472 | 24 | 1,538 | 24 |

The following 24 refutations have no frozen verdict in either run. Use the
[row recipe](#reproduce-a-row) for each K. Inspect the admissible entry,
target behavior and exclusion of all matching source behaviors in the
original refutation evidence. The merged tables give the scope, direction
and replay result but omit the witness. These rows alone establish no LLVM bug.

| Transformation | K | What to check against the two MIR inputs |
| --- | --- | --- |
| Saturating shifts through logic | 642–651, 655 | Compare saturation before and after AND, OR or XOR. The corresponding historical controls have their own IDs and expectations. |
| Folding a floating negation | 387, 390, 410, 427, 430, 450, 5488, 5491, 5511 | Track the placement of `nsz`, the FP environment and the observable zero sign for add, fused multiply-add and subtract. The [earlier witnesses](../zero-fuzzing.md#saved-reports-and-losses) cover add and subtract in a separate run. |
| Shift and unsigned byte conversion | 170, 6171 | The source shifts a truncated 16-bit value right by eight and zero-extends before UBYTE1. The target selects UBYTE2 from the original word. Both rows share the source hash but differ in both input hashes. |
| Rounding legalization | 1953 | Compare `nsz G_INTRINSIC_ROUND` with the truncation, fractional comparison, sign-bit reconstruction and final flagged addition. |
| Two-lane shift | 5070 | Compare the two 16-bit shift counts with the scalarized counts. The first scalar shift reads the full packed count word. Check poison and both elements of the implicit `S_ENDPGM` operand. |

## Contract identity

Both CI runs have 6,243 distinct row IDs and 6,165 distinct ordered pairs
of input SHA-256 values. In each run, 78 LLVM pairs occur at two different
pass boundaries for the same source and function. The verdict, contract
hash, scope and replay outcome agree within each pair. The evidence paths
are separate. Of the repeated pairs, 58 report UNSUPPORTED and 14 report
NO_GMIR_CHANGE. The remaining six pairs have function decisions.

| Outcome in both runs | K pairs | Passes |
| --- | --- | --- |
| REFUTED | 387/427, 390/430, 410/450 | PostLegalizerCombiner and PreLegalizerCombiner |
| PROVED | 701/707, 702/708, 703/709 | PreLegalizerCombiner and RegBankCombiner |

For example, inspect [K=387 and K=427](#reproduce-a-row) in parts 3 and 11.
Both compare `combine-foldable-fneg/test_fadd` with the same input hashes.
Both replays count because Stage A freezes the pass boundary in the ID.
The 1,541 distinct function contract hashes after G and 1,607 after Close
have an empty intersection, even allowing matches at different indices.
Repeated inputs within a run establish no cache hit or proof reuse.

At K=5712 both strict replays took 2,900 ms and reported REFUTED for
`ushlsat_and_2`. The two `ClaimContractHash` columns in the [function table](functions-H.tsv)
start with `8c926f31` and `43f0f332`. This retained result illustrates why
even a matching verdict, input pair and replay cost cannot establish contract identity.

The [reproduction script](report-H.md#regenerate-the-two-tables) resolves each
original opcode and intrinsic ID against the H trunk registry on both endpoints.
All 1,547 common decisions changed contract hash, including all three groups below.
The counts describe the printed operations. Only the raw contracts can establish
the actual dependency lists used in each CI run.

| Endpoints with a registered AMDGPU operation | PROVED | REFUTED | Example |
| --- | ---: | ---: | --- |
| Neither | 1,441 | 33 | K=5712, historical saturating shift |
| After only | 31 | 16 | K=6106, both signed minimum trees become SMIN3 |
| Both | 24 | 2 | K=170 and 6171, UBYTE1 becomes UBYTE2 |

[Target profiles](../../integration/region_graph.py#L1038) bind the digest
of `integration/family.py` and all Python files in `integration/families/`.
The [contract](../../region-core/python/region_core/contract.py#L219) binds both
profile digests. It also binds [availableExtensions](../phase211/migration.md#reading-a-v3-comparison)
separately from the required models on each side. A change to an unused
family can therefore change the contract hash of a generic shift.
The merged tables cannot identify the cause of any particular hash change.

For K=5712 and K=6106 use the [raw row recipe](#reproduce-a-row) in each run.
Follow the single manifest path in `out/run.json`. Compare `contract.json`,
`profile.old.json`, `profile.new.json` and the two graph documents with their
bound digests. Inspect the machine and opcode table, entry and admissibility,
observations, memory, events, both endpoint extension lists and their union.
Check the proof plan, theorem or refutation and strict replay against each
original manifest. Removing a differing field before comparison cannot
establish the required identical-contract result.

### Reported function assumptions

The two merged tables give the complete list of **printed** assumptions for
each function decision. Group by that ordered list across all populations.
Each row below counts claims, including separate pass boundaries for repeated inputs.

| Names in the result | Post-G | Post-Close | Example K |
| --- | ---: | ---: | ---: |
| Empty list | 108 | 112 | 49 |
| Entry only | 1,158 | 1,219 | 16 |
| Memory and entry | 275 | 276 | 138 |
| Memory only | 4 | 4 | 215 |
| Memory and `symbol-has-one-address` | 2 | 2 | 214, 5370 |

The [contract reporter](../../region-core/python/region_core/contract.py#L233-L252)
names `entry:gmir-entry-v2` for physical live-ins. In these claims that name
coincides with a printed COPY from a physical register on at least one side.
An empty list still leaves the entry policy in force. For example, K=49
builds a vector from two constants and copies the extracted value **to** a
physical output. Its proof needs no physical input.

Every memory row names both `memory-interference:no-other-agent` and
`memory-bytes:defined-or-poison`. K=214 also requires the [same address](../../integration/region_pointer.py#L364-L375)
for `@buffer` on both sides. K=138 reads four words from AS4 and stores
two words in AS5. Its proof accounts for the only new decision with a
memory access. The other ten gains in the primary memory and pointer
filter concern pointer fields at K=1288, 1289, 1299, 1866–1870, 1888 and 3384.

Of the 285 primary decisions in that filter, 246 have printed memory
operands and 39 have none. History contributes 36 more access claims
and nine without printed accesses in its own 45 decisions. This explains
why the 282 claims with interference assumptions across all populations
have a different count from the primary filter. The unchanged lists on all 1,547
common claims establish agreement only on these names. The remaining
contract fields and proof dependencies still require the raw evidence.

## Expanded opcode obligations

[Core inputs, witnesses sought and observations](../gfx1250/cases.json)
and the [original C controls](limitations-C.md) retain every expected sign.
K=6070–6105 meet all 36 original duties. K=6148–6150 prove the three shift companions.
The `packageC` CI gate checks precisely these 39 rows. H separately compares
all 78 core duties and four companions against the frozen cases. The
[row check](functions-H.tsv) records `opcodeDuty` for each. Only 48/78 core
rows match verdict, scope and diagnostic or accepted function replay.
The three successful companions cannot replace missing core results.

Both runs meet the same **51 of 82** duties. The table groups cases by their
assigned pass, including directed comparisons. P includes the four companions.
B counts only refusals at the required scope. These fractions measure
acceptance duties separately from function decision coverage.

| Pass | P met | R met | B met | All met |
| --- | ---: | ---: | ---: | ---: |
| amdgpu-prelegalizer-combiner | 0/2 | 0/2 | 1/2 | 1/6 |
| legalizer | 4/7 | 4/6 | 4/6 | 12/19 |
| amdgpu-postlegalizer-combiner | 7/9 | 4/6 | 4/6 | 15/21 |
| amdgpu-regbank-combiner | 6/12 | 8/12 | 9/12 | 23/36 |
| **Total** | **17/30** | **16/26** | **18/26** | **51/82** |

Of the 64 accepted replays in each run, 33 establish function decisions
and 31 replay slices. All 64 reported contract hashes changed between runs.
The other 18 rows have no contract hash and rejected replay, as expected
for these null-scope refusals.

| Addendum IDs | K for P, R and B in order | Post-Close observations |
| --- | --- | --- |
| G1, G2 | 6106–6111 | Both SMIN3 positives prove. UMIN3 mutants lack an enabled model. |
| G3, G4, G5, G6 | 6112–6123 | SMAX3 and UMIN3 positives remain unsupported. The four SMIN3 replacements refute. |
| G7, G8 | 6124–6129 | Both signs need UMAX3. |
| H1, H2 | 6130–6135 | Both signs lack CVT_PK_I16_I32, including the full clamp combine. |
| I1, I2 | 6136–6141 | Both signs need proved extension facts for both operands. Opcode spelling supplies no upper-bit proof. |
| J1, J2 | 6142–6147 | Both signs lack MAD_U64_U32. Preserve both sum and carry. The separate s96 legalization `wide-P` at K=6151 also fails to prove. |

All 26 B rows report UNSUPPORTED with the corresponding diagnostic. Eighteen
match the frozen null scope and have no evidence to replay.
Eight report ValueSlice despite the required null scope. The first blocker
identifies which refusal the product issued.

| Refusal | IDs | K |
| --- | --- | --- |
| Target mismatch | G4-B, G6-B, G8-B | 6117, 6123, 6129 |
| Unsupported input shape | H1-B | 6132 |
| Missing extension proof for both operands | I1-B, I2-B | 6138, 6141 |
| Unmodeled opcode | J1-B | 6144 |
| Unsupported output shape | J2-B | 6147 |

All 31 failed duties have the same measured outcome of UNSUPPORTED with
accepted ValueSlice replay. These eight miss the refusal scope. The other
23 require a function decision, including 13 proofs counting `wide-P` and
10 refutations. Filter the function table by `opcodeDuty=FAIL` and `expected`
to reproduce the split.

For the 23 missing function decisions, group the first `target-model`
diagnostic by the opcode in the actual MIR. The [reproduction](report-H.md#regenerate-the-two-tables)
checks both endpoints against the [H registry](../../integration/families/_amdgpu_integer.py).
Each of these rows uses exactly one distinct target operation without a Lean
value. A negative case can use a different operation from its positive partner.

| Missing model (prefix `G_AMDGPU_`) | Proofs needed | Refutations needed |
| --- | --- | --- |
| SMAX3 | G3-P, G4-P | — |
| UMIN3 | G5-P, G6-P | G1-R, G2-R |
| UMAX3 | G7-P, G8-P | G7-R, G8-R |
| CVT_PK_I16_I32 | H1-P, H2-P | H1-R, H2-R |
| S_MUL_U64_U32 | I1-P | I2-R |
| S_MUL_I64_I32 | I2-P | I1-R |
| MAD_U64_U32 | J1-P, J2-P, wide-P | J1-R, J2-R |

These are first blockers. Adding a model still leaves the obligations
to validate the operands, prove the whole function or validate a reachable
witness, and replay that claim. The eight refusal mismatches remain separate.

The [matrix reader](../../tests/test_gfx1250.py) checks target, operand, shape,
flag, extension and opcode diagnostics. No B earns decision credit.
Compare H1-B (K=6132) with H2-B (K=6135). On the H trunk the
[importer](../../integration/region_graph.py#L492-L506) records the wrong
shape of an operation without a Lean model as an unknown effect. An extra
operand instead stops import immediately. The [report](../../integration/regions.py#L984)
can still carry ValueSlice scope when region rows exist. CI reports that
scope for H1-B and null scope for H2-B. Both refuse the function, but only
H2-B meets its frozen boundary duty.

The 14 core proofs and 16 core refutations leave 12 positives and 10 negatives
undecided. The [release ledger](results-H.json) lists each missing ID.
The six decisions beyond the original core are G1-P, G2-P, G3-R, G4-R,
G5-R and G6-R. All six use SMIN3. The [CI reader](benchmark.py#L92)
checks the general function contract and replay for them. Its extra checks
of the exact target theorem, extension dependencies, live-ins and observation
locations apply only to the original 39 obligations. The merged rows alone
cannot establish those extra checks for the addendum.
Only 12 triplets are complete. Of 21 real core positives, 12 prove.
With the three proved real companions, nine of 16 opcodes have a measured
real pass proof. None of the added prelegalizer positives proves.
K=6152–6153 remain UNKNOWN for the two missed byte folds.
Complete tamper, cache, cross-region and multi-output controls remain necessary.

### Which opcode obligations CI enforces

Both merged tables give the following results. Group by the opcode assigned
in [cases.json](../gfx1250/cases.json), even when a mutant substitutes another
operation. The [metrics table](metrics-H.tsv) counts each function pair once
per distinct target opcode on either side. The first four columns of fractions partition the 82
duties. The last column overlaps them and counts only positive pairs produced
by running the assigned pass on the same input. All names omit `G_AMDGPU_`.

| Assigned opcode | Core P | Core R | Core B | Companion | Real pass P |
| --- | ---: | ---: | ---: | ---: | ---: |
| FFBH_U32 | 2/2 | 2/2 | 2/2 | — | 2/2 |
| FFBL_B32 | 2/2 | 2/2 | 2/2 | — | 2/2 |
| CVT_F32_UBYTE0 | 1/1 | 1/1 | 1/1 | — | 1/1 |
| CVT_F32_UBYTE1 | 1/1 | 1/1 | 1/1 | 1/1 | 1/1 |
| CVT_F32_UBYTE2 | 1/1 | 1/1 | 1/1 | 1/1 | 1/1 |
| CVT_F32_UBYTE3 | 1/1 | 1/1 | 1/1 | 1/1 | 2/2 |
| SMED3 | 2/2 | 2/2 | 2/2 | — | 2/2 |
| UMED3 | 2/2 | 2/2 | 2/2 | — | 2/2 |
| SMIN3 | 2/2 | 0/2 | 2/2 | — | 2/2 |
| SMAX3 | 0/2 | 2/2 | 1/2 | — | 0/2 |
| UMIN3 | 0/2 | 2/2 | 1/2 | — | 0/2 |
| UMAX3 | 0/2 | 0/2 | 1/2 | — | 0/2 |
| CVT_PK_I16_I32 | 0/2 | 0/2 | 1/2 | — | 0/1 |
| S_MUL_U64_U32 | 0/1 | 0/1 | 0/1 | — | 0/1 |
| S_MUL_I64_I32 | 0/1 | 0/1 | 0/1 | — | 0/1 |
| MAD_U64_U32 | 0/2 | 0/2 | 0/2 | 0/1 | 0/1 |
| Total | 14/26 | 16/26 | 18/26 | 3/4 | 15/25 |

The [collector](benchmark.py#L232-L267) requires the first eight rows.
The [matrix](../../tests/test_gfx1250.py#L210-L220) checks refusals and
expects UNSUPPORTED for core cases whose target operation lacks a model.
That includes 22 cases requiring a decision for release. For example, at
K=6107 the G1-R mutant replaces SMIN3 with UMIN3. Its refusal satisfies
that matrix condition while missing the required function refutation.
The separate `wide-P` companion brings the missing decision count to 23.

The [reader test](../../tests/test_preisel.py#L127-L148) assumes a single
target instruction per core positive. Ten positive duties in the addendum
need more than one. G1–G8 each return two results from separate instructions.
H2-P uses both packed conversion and median. The three MADs in `wide-P`
share an opcode but have distinct definitions. Check every occurrence
and result before deduplicating operation names for the extension dependency.
The [offline counts](report-H.md#regenerate-the-two-tables) cannot enforce
these duties in CI or recover missing proof evidence.

### Which target result reaches the return

The [offline ledger check](report-H.md#assemble-the-release-ledger) binds
the 164 endpoints of the 82 obligations to 117 distinct archived snapshots.
It checks source and MIR digests, target fields, stage flags, physical input
copies and explicit returns. Following the returns backwards with
[capture.observed](../gfx1250/capture.py#L62-L91) identifies 111 target
instructions on the after sides, counting each use of a fixture. Of these,
102 have one result. The other nine have two results each.

| Cases | Target instructions | Result reaching the return |
| --- | ---: | --- |
| J1-P, J1-R, J1-B | 3 | Result 0, the low 64 bits. J1-B uses the excluded signed MAD. |
| J2-P, J2-R, J2-B | 3 | Result 1. P and R use s1. B changes the definition to s16. |
| wide-P | 3 | Result 0 from each MAD contributes to the s96 product. |

This explains why a proof of the wide multiply alone cannot establish the
carry result. The archive check establishes structural dependencies only.
The comparison still needs both live-in and observation bindings from the
actual v3 contract and the function evidence. All seven rows above missed
their frozen outcomes or refusal scopes in both runs.

### Real addendum captures

The [matrix recapture loop](../../tests/test_gfx1250.py#L155-L161) selects
C, D, E and the shift companions. H separately regenerated the following
fixtures with the [pinned capture build](report-H.md#reproduce-the-addendum-pass-inputs).
All 24 endpoints passed MachineVerifier and matched the frozen hashes.
The last column gives function outcomes from run 51815135920 only.

| Pass | Real fixtures | Returned result | Post-Close |
| --- | --- | --- | --- |
| RegBankCombiner | G1-P through G8-P | Both nestings in `$vgpr0` and `$vgpr1` | G1-P and G2-P PROVED, six UNSUPPORTED |
| PreLegalizerCombiner | H2-P | Zero-extended low half after packed conversion and signed median with bounds −100 and 100 | UNSUPPORTED |
| PostLegalizerCombiner | I1-P, I2-P | 64-bit product of two explicit zero or sign extensions | Both UNSUPPORTED |
| Legalizer | wide-P | Three 32-bit words of the s96 product | UNSUPPORTED |

In `wide-P` the three MADs define result pairs `%10,%11`, `%20,%21` and
`%22,%23`. The three directed positives H1-P, J1-P and
[J2-P](../gfx1250/inputs/J2-P.mir) use `none` on both sides.

For G1–G8 inspect both returned nestings. The [integer family](../../integration/families/_amdgpu_integer.py)
has an expansion for SMIN3. SMAX3, UMIN3, UMAX3 and the packed conversion have
signatures only. H1 requires signed saturation with operand one in lane zero.
H2 also requires the ordered signed median. For I1-R and I2-R inspect the two
extensions on each side. The new side changes both extensions and uses the
matching multiply. An opcode change alone would leave its premise unjustified.
For J1 inspect the low 64 bits of the sum, for J2 the zero-extended carry,
and for K=6151 the complete s96 product with three MAD instructions.
An accepted local replay at any of these sites cannot satisfy the whole function.

### Addendum operations in the primary benchmark

Across both endpoints, 17 primary changes contain an operation from G1–J2.
All 17 are integer cases and report UNSUPPORTED in both runs. The
[target opcode rows](metrics-H.tsv) count 12 changes containing unsigned MAD
and three containing each scalar multiply, with K=4761 in two counts.
No primary change uses
the four ternary min/max opcodes or the packed conversion.

| Primary K | What the frozen comparison requires |
| --- | --- |
| 2614 | The s96 product ends at a physical COPY. The separate `wide-P` companion adds an explicit `S_ENDPGM` observation. Both have three MADs. |
| 3656, 3657 | One multiplicand is sign-extended or zero-extended from s32. The other is `i64 12345`. The proof must establish the extension property of the constant too. I2-P and I1-P instead have two explicit extensions. |
| 4664–4673, 4756–4757, 4760–4761 | Neither side has an observation. Twelve stop at `no observable output`. K=4670 and 4672 report a live-in problem first. |

Only the first three comparisons replayed a ValueSlice. K=4761 lowers
`G_AMDGPU_S_MUL_U64_U32` to a MAD after truncating two s64 register inputs.
The inputs supply no explicit zero extensions. Its second MAD result is
i32, outside the frozen s1 signature. Keep that shape distinct from J2.
The historical multiplies K=5898–5899 report an architecture mismatch.
Neither the historical controls nor the addendum cases enter primary coverage.

## Costs on frozen expectations

In each run, all 100 comparisons with a frozen verdict exited with code 0.
Strict replay accepted 51 function decisions and 31 slices with code 0.
The remaining 18 were null-scope boundary refusals with `REPLAY_REJECTED`
and code 1. No process timeout or OOM appears in these records. The 31
slices still fail their opcode duties. All 51 decision hashes changed.
The two runs cannot establish resource stability against the H trunk.

Use the [offline check](report-H.md#check-replay-costs-and-contract-hashes)
to separate the 18 retained results from the 82 opcode duties by ID and
scope. Times are uncached command wall times in ms. Peak is maximum RSS
in KiB. Replay includes the rejection cost in the last group.

| Group | Rows | Run | Verify sum | Median | p95 | Peak | Replay sum | Median | p95 | Peak |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Retained | 18 | G | 78,560 | 4,560 | 6,340 | 1,654,428 | 42,220 | 2,330 | 3,650 | 1,657,532 |
| Retained | 18 | Close | 84,550 | 4,750 | 8,150 | 1,684,436 | 43,800 | 2,335 | 3,480 | 1,661,504 |
| Opcode functions | 33 | G | 206,620 | 6,270 | 10,230 | 1,676,428 | 114,820 | 3,600 | 5,360 | 1,674,476 |
| Opcode functions | 33 | Close | 205,830 | 5,630 | 11,670 | 1,673,260 | 109,810 | 3,120 | 4,750 | 1,667,100 |
| Opcode slices | 31 | G | 13,370 | 310 | 1,300 | 1,637,308 | 12,050 | 290 | 1,620 | 1,599,488 |
| Opcode slices | 31 | Close | 13,890 | 330 | 1,010 | 1,630,004 | 11,710 | 310 | 1,140 | 1,598,328 |
| Null scope | 18 | G | 5,010 | 290 | 400 | 96,464 | 3,020 | 165 | 250 | 74,308 |
| Null scope | 18 | Close | 5,230 | 300 | 370 | 96,488 | 3,040 | 165 | 220 | 74,664 |

For 18 rows the nearest-rank p95 is the maximum. K=5714
(`ushlsat_or_1`) sets both post-Close maxima for retained elapsed time.
It took 6,190 then 8,150 ms to verify and 3,030 then 3,480 ms to replay.
Both runs report PROVED. One observation per product cannot establish a trend.

## Long verification and replay commands

Use the [row recipe](#reproduce-a-row) with `verifyMs`, `verifyPeakKiB`,
`replayMs` and `replayPeakKiB` in both merged tables. Among primary changes
undecided in both runs, the twelve taking at least 600,000 ms to verify after
G took 7,262,840 ms in total then and 99,280 ms after Close. All retained
the same verdict and first blocker. For example K=3015 still exhausted its
Lean budget at 5,560 ms after taking 608,970 ms. K=5094 still had a local
refutation without a function witness. Elapsed time alone cannot identify
a timeout, resource contention or a change to proof search.

Only two post-Close primary verifications took at least that long. Both
proved and replayed in both runs. K=2716 (`test_sadde_s64`) had the highest
post-Close peak RSS for both verification and replay, 11,353,644 and
11,352,840 KiB. K=3050 (`test_ssube_s64`) had the longest post-Close
verification and replay, 677,730 and 437,830 ms. The two load regressions
below are separate from both maxima.

## Measured workflow

For [run 51815135920](https://github.com/lialan/lean-gmir/actions/runs/51815135920)
the [gate log](https://github.com/lialan/lean-gmir/actions/runs/51815135920/job/160218305690)
shows checkout of `ae9f5c8f204cb16f5a9b40b9e4372ed2c43af6db` and execution of
`python3.13 -B tests/no_fuzzing.py`. The **Audit sources and CLI subprocesses**
step and its job both passed. This result covers that revision only.
The audit supplies no cache rates for the frozen benchmark.

The [ledger](results-H.json) records the job IDs and conclusions under
`measurement.postClose`. For each `test (N)` job, check **Run one part of the matrix**
and the job conclusion. Both passed for shards 0, 1 and 3–15. Both failed
for shard 2. These are separate from the 16 successful `pre-isel (N)` jobs.
Job conclusions alone do not establish that every required test ran without
skips or that every package claim has its own replay evidence.

### What a repeat of the benchmark can measure

The [workflow](../../.github/workflows/ci.yml#L286-L345) partitions one
checkout by K modulo 16. Each [producer](benchmark.py#L37-L75) records its
own revision, checker and search digests and runs one `--no-cache` comparison
and strict replay per K. The [merge](benchmark.py#L270-L311) requires the
same identity across all parts. Its `stageBase` comes from Stage A and
`identity.baseline` compares against Stage A's product. Neither field
identifies a run on the H trunk. The workflow's separate
[`baseline` job](../../.github/workflows/ci.yml#L81-L99) builds the Phase 2.10
baseline and supplies no Pre-ISel measurements.

For an H comparison, match `identity.revision` and both product digests
against `baselines.trunk` in the [ledger](results-H.json) before pairing
rows with the candidate. Repeating the existing workflow still supplies
no cold and warm pair, proof cache counts or guarantee of the same machine.
Keep separate raw evidence per revision, cache mode and independent repetition.
The merged tables alone cannot establish [contract identity](#contract-identity)
or validate the other packages' claims.

## Failed regression and missing evidence

[Job 160218305828](https://github.com/lialan/lean-gmir/actions/runs/51815135920/job/160218305828)
ran all 37 groups assigned to shard 2 in 3,166 seconds with no group reuse.
The log reports 36 successful groups and one failure in
`g02-test_phase211-legalizer-heavy` after 1,536 seconds.
The successful groups include `g12-test_amdgpu_ubyte-0` (eight tests)
and `g02-test_smin3-0` (three tests). These group results cover neither
the entire matrix nor all expanded C obligations.
In the workflow environment on the measured commit, reproduce the comparison in CI with

```bash
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest -v test_phase211.Legalizer.test_workloads
```

The [Phase 2.11 comparison](../phase211/acceptance.md#historical-comparisons)
uses its own two [pinned products](../phase211/baseline.json) and cold and warm caches.
The final assertion lists each of the two forward verdict changes four
times, once per baseline and cache mode, plus one sustained increase.
Count two affected functions across those eight messages. For each load,
match the job and function below followed by
`/new_refines_old/UNSUPPORTED/UNKNOWN` in the job log.
The Pre-ISel tables independently show UNSUPPORTED (`unmodeled-multi-result`)
becoming UNKNOWN (`memory: block 0 has no proof with these rules`).

| Pre-ISel K | Phase 2.11 job | Function | Address space |
| ---: | --- | --- | --- |
| 2082 | legalize-load-constant-6 | test_load_constant_v3s64_align32 | AS4 |
| 2298 | legalize-load-global-8 | test_load_global_v3s64_align32 | AS1 |

The [offline check](report-H.md#regenerate-the-two-tables) matches the two
source SHA-256 values to the [workload registry](../phase26/coverage.json)
and reconstructs both pairs of Pre-ISel input hashes in the
[regression record](results-H.json). Both runs used the same pair for each load.
In the unsorted captures the constant and global loads are at zero-based
positions 81 and 97 on both sides. Applying the [12-function partition](../phase28/workloads.py#L127)
places them at offsets 9 and 1 in parts 6 and 8 respectively.

Phase 2.11 [reads the pinned source](../../tests/test_profile_acceptance.py#L50-L64)
from a file and passes the whole part to the checker. Pre-ISel reads the
source on stdin, requests `+wavefrontsize32` explicitly and passes only the
embedded module and one machine function.

With the [Stage A compiler and Phase 2.11 arguments](report-H.md#compare-the-two-load-captures),
the four individual machine function documents match byte for byte.
The embedded IR differs on exactly three lines per endpoint. Two identify
the source file. The third changes attribute group `#0` used by both loads.
Pre-ISel records `"target-cpu"="gfx1250" "target-features"="+wavefrontsize32"`.
The file-based capture records only `"target-cpu"="gfx1250"`.
On the H trunk [build_profile](../../integration/region_graph.py#L1015-L1036)
records wave size 32 in the first case and `unspecified` in the second.
The [contract](../../region-core/python/region_core/contract.py#L215-L221)
binds both wave sizes and both profile digests. Matching machine instructions
therefore cannot establish an identical contract across these capture methods.

This local check used a different compiler binary from CI. To check the correspondence in
`ci/legalizer/inputs`, verify the source and capture hashes in `index.json`
against the files, then split both `captures/ORIGIN/JOB.{before,after}.mir`
with [functions](../phase28/workloads.py#L41). Compare the header plus the
named document in order with `preIselInputSHA256` and the document alone
with `machineFunctionSHA256` in the [ledger](results-H.json). Keep any differences in
target attributes, live-ins, flags and memory operands visible. The merged
Pre-ISel tables cannot establish this match or identify which part set the
Phase 2.11 peak.

In each pair the source loads 24 bytes at alignment 32 and inserts the
three elements into an undefined four-element vector. The target loads 32 bytes.
[LLVM's pinned `shouldWidenLoad`](https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/lib/Target/AMDGPU/AMDGPULegalizerInfo.cpp#L588-L603)
uses the guarantee that the source load is dereferenceable through its
alignment, subject to the target's access checks. In the
[sequential model](../phase28/memory.md#L90-L100), the source read extent
constrains admissible counterexamples. The [forward Lean proof](limitations-E.md#L53-L59)
still quantifies over the full permission model and needs evidence that
bytes 24 through 31 are readable. Both runs replayed only ValueSlice evidence.
The post-Close UNKNOWN leaves the function proof open and gives no evidence
of an illegal LLVM transformation.

The [Close change](../../integration/region_vector_ops.py#L143-L167) explains
how the checker can reach the memory obligation. Both inputs insert three
64-bit lanes at bit zero of a four-lane vector. An
[opaque vector insertion](../../integration/region_vector.py#L660-L667)
has four scalar results in one instruction, which the
[program importer](../../integration/region_program.py#L287-L288) can reject
as `unmodeled-multi-result`. The aligned field rule emits four separate
copies, keeping the undefined fourth lane. The post-Close diagnostic comes
from [block proof search](../../integration/region_memory_search.py#L766).
This explains the two stages of checking on the H source. The tables contain
no execution trace tying that source to the separate Phase 2.11 job.

The single-function benchmark also shows higher costs on these two inputs.
These are uncached verification commands, each measured once. The
Phase 2.11 failure compares different runs and cannot be attributed to
these two commands from the available data.

| K | Post-G ms | Post-Close ms | Post-G peak KiB | Post-Close peak KiB |
| ---: | ---: | ---: | ---: | ---: |
| 2082 | 280 | 14,180 | 96,080 | 1,631,336 |
| 2298 | 320 | 14,730 | 96,468 | 1,633,552 |

The separate repair `51713299854` remains unpublished. Its open MIR identity
and evidence findings preclude a correctness sign-off. Do not substitute a repair
candidate, a different baseline or a cached profile run for release evidence.

For the failing group inspect `ci/legalizer/before-{cold,warm}.json` and
`ci/legalizer/phaseStart-{cold,warm}.json` in `phase211-2/phase211.tar.zst`.
For `legalizer/before/verifyPeakKiB`, inspect `.cost.verifyPeakKiB` in each
`before` comparison. The [review check](../../tests/test_phase211.py#L185)
triggers only when the peak increases by **more than 5% in both modes**.
It then requires a reason, a disposition and defined growth within the
[reviewed limit](../phase211/changes.json#L991) in each mode.
Growth is `(after - before) / before`, so `maxGrowth = 1.8` allows up to
180% growth (2.8 times the original peak). The job reports a failed review.
The log alone gives neither exact ratio. Phase 2.11 measurements cannot
supply Pre-ISel cache or timing data.

The [Close finding map](limitations-Close.md#resolved-deferred-findings)
covers F25-001 through F25-030. Close review also confirmed F25-031
(field width, type and offset diagnostics) and F25-032 (intrinsic family ownership)
in [diagnosis.py](diagnosis.py) and [inventory controls](../../tests/test_preisel.py).
These are implementation dispositions. The release candidate still needs its
own source audit and complete passing matrix.
