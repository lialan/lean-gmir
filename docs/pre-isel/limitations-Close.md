# Pre-ISel verification after G

**Close is BLOCKED. CI pending for this checkout.** The [combined record](results-Close.json)
identifies the stage base, frozen inputs, compiler, compatible libraries and
each stage record. Preserve the [plan](plan.md), [scope](scope.md) and
[acceptance conditions](acceptance.md) in full.

## Evidence and remaining targets

[Run 51797979425, attempt 1](https://github.com/lialan/lean-gmir/actions/runs/51797979425)
measured `d51f03aa62f0bcc9ec8349a75866403fa717583d`, after G publication
`782398fb41b8`. The 16 benchmark parts and table passed. The workflow failed.
The diagnostic data reconciles to 6,243 frozen comparisons. The table reports
accepted strict replay for 1,496 proofs and 51 refutations across all populations.
All 18 retained outcomes survived. These observations cannot establish
soundness or sign off the stage base `424567868142e66a115a61c2613276e139d0a288`.
Later changes at `1ceef06ee2fa`, `9c072e07c25a` and `e69cb54078dd` address
FP memory search, AMDGPU choices, saturation and source audit. The separate
repair of run 51713299854 concerns MIR and IR identity, selection, capture
and replay. This report assumes no outcome for that repair. CI2 must measure
the integrated product again.

| Overlapping scope | Post-G decisions | Unfiltered gfx1250 | Target | Required decisions | Allowed misses | Empty single blocks | Restricted subset |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Integer | 859/2,171 | 1,238/4,098 | 98% | 2,128 | 43 | 451 | 416 |
| Fixed vector | 504/1,419 | 1,238/4,098 | 95% | 1,349 | 70 | 111 | 106 |
| Exact FP | 116/643 | 1,238/4,098 | 90% | 579 | 64 | 117 | 78 |
| Ordinary memory and pointer | 274/954 | 1,238/4,098 | 90% | 859 | 95 | 96 | 88 |

All four missed. The unfiltered result (30.21%) includes 1,218 PROVED and
20 REFUTED. The 2,860 remaining comparisons comprise 2,316 UNSUPPORTED,
282 UNKNOWN, 221 NO_GMIR_CHANGE, 17 INVALID_INPUT and 12 each of
REGIONS_PROVED and REGIONS_REFUTED. Retain those distinctions. The 12
changed kernel rows have no decision. The [cause table](undecided-Close.tsv)
also includes all 261 unresolved history and 85 unresolved opcode comparisons.
Use the zero-based row and full ID to locate each pair and its first
diagnostic. Repeated FP site details remain in the original artifact.
A cause explains the observed stopping point. Additional failures can follow
it. In particular, a present instruction need not be the only blocker.

### Why more instruction rules alone cannot meet the targets

On 728 changed primary pairs both endpoints have a single block and no
recorded observation. The last column further excludes every intrinsic,
memory operand and physical register write on either side. See
`Inventory.test_post_g_diagnosis`. For the first three scopes this subset
alone exceeds the entire miss budget. The [contract](../../region-core/python/region_core/contract.py)
requires an observed register or memory. The [adapter](../../integration/region_graph.py)
takes implicit return values or terminal physical output copies in fixtures.
A use by S_NOP does not return its operand. An unused pointer does not
observe memory. The input list and observation rules are frozen. Turning
temporaries into outputs, assuming an unobserved memory effect or awarding
credit for a vacuous proof would change the problem.

For the memory column the other eight include four update.dpp instructions
without memory effects and four ds.append/consume operations with an ordered
LDS effect. See pinned IntrinsicsAMDGPU.td lines 2958–2966 and 663–679 and
SIISelLowering.cpp lines 1674–1685. The latter operations must stay refused
under the [execution boundary](../verification-scope.md). Together these
96 rows exceed the 95 allowed misses under the current contract. The 88
restricted rows alone would leave room for seven other misses. Keep the
four thresholds and all denominators. Meeting them requires reconciling the
frozen obligations with the observation and effect rules.

The 850 primary reports of “no observable output” include other forms.
For example K=91 ends with S_SETPC_B64_return using an undefined indirect
PC and implicit VGPRs. Those operands exist even though that transfer is
outside the modeled return kinds. K=791 and 1359 end with S_NOP after
integer and FP computations. K=4865 stops after G_PTR_ADD. K=3909 has
ds.append. The 221 NO_GMIR_CHANGE reports include 101 ordinary unchanged
imports and 120 with residual diagnostics. Neither kind supplies a function
theorem. A local witness requires reachability and a differing permitted
function outcome. A local proof requires composition over every path.

### Issue 109 · Private bitwise results

Within the 2,171 changed integer pairs, [the diagnostic](diagnosis.py) selects
48 unobserved single-block pairs by frozen facts before import.
The source ends in AND, OR or XOR. Only copies, splits and joins may accompany
these operations. Both hashes cover the embedded module and one MachineFunction.
All 96 blocks end in virtual definitions, without a return instruction, physical
write, memory effect or event. Each pair shares two disjoint SGPR or VGPR inputs,
including register pairs. [Entry v2](../phase210/entry-contract.md) requires
defined bits in both inputs, including every projected i16 lane.
Virtual copies inherit their source. This profile ignores register banks.

The adapter encodes this boundary as `ret "fixture-end" []`.
For nontrapping blocks [the Lean check](Private.lean) derives normal completion
of that encoding for every register file. It establishes no machine return.
[RegionCore.SetRefines](../../region-core/lean/RegionCore/Behavior.lean)
requires a nonempty target behavior set. If the fixture boundary counts as
normal completion, each side has the same single event-free outcome, so
refinement holds both ways regardless of private bits.
Even an explicit `S_ENDPGM 0` needs an observation under E35. An implicit
return operand or a trailing physical copy in a fixture can supply one.
The contract refuses all 48 with `no observable output`. Deciding every other
pair would give 2,123 decisions, five short of 2,128.

The separate equality check follows the unread definitions without changing
either exit. There are 18 identical projected instruction lists, 12 pairs
with extra copies and 18 split pairs. After substitution, 39 pairs have matching
expressions, including nine vector splits lowered to ordered lane copies.
Nine scalar splits need distribution over low and high halves and the merge
round trip. The check uses `symExec_eval` and `execInsts_of_noTrap` on the
full blocks, including poison. Changing AND to XOR preserves completion even
though equal nonzero inputs distinguish the private results.

With the pinned IR tools and built Lean libraries, run

```sh
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest \
  test_preisel.Inventory.test_private_logic test_preisel.Inventory.test_private_boundary
```

The tests compare Lean's block and register echoes with the importer.
Parsing, lane projection, register numbering and identification of the
private results remain outside Lean. These checks provide no function
certificate, strict replay or benchmark credit. Missing evidence stays
UNKNOWN or explicitly refused.

## Stage results and limitations

* [A](limitations.md) preserves invalid, noncomparable and unchanged inputs.
  The report annotates implicit ordered GDS accesses on both endpoints.
  These annotations leave all inventory files and exclusions unchanged.
* [Bint](limitations-Bint.md) and [Bvec](limitations-Bvec.md) retain scalar
  poison, shift, saturation and shared-choice obligations. Close projects
  aligned, equal-width integer vector fields into ordered lane copies under
  a little-endian layout. Misaligned or mixed-width fields stay opaque.
  A field must be smaller than the containing vector. Repeated reads of
  one undefined register cannot have both operand shapes. Extraction is
  unary. See [vector rules](../families/vectors.md).
  The two `AMB.SCALAR_BITCONTAINER.vector` probes in the Phase 2.6 inventory
  use a single i32 element of a two-element vector at bit zero. Pinned
  LegalizerHelper.cpp lines 9986–10110 select or replace the low lane.
  [Current expectations](../../tests/form_probes.py) therefore require
  PROVED for the independent mask fold and REFUTED for its mutant in place
  of UNSUPPORTED and REGIONS_REFUTED. The historical classification,
  measurements and standalone rewrite answers stay fixed. The
  [direct controls](../../tests/test_preisel_vectors.py) also check the
  actual lane against both correct and incorrect replacements.
  K=1932, 1935 and 1939 distinguish pointer insertion, an aligned scalar
  element and a field spanning two elements. K=1901 splits an element.
* [C and the earlier opcode stages](limitations-C.md) passed the measured
  original 12 combination checks (12 proofs, 12 refutations, 12 refusals)
  and three shift companions. D1-fold and D2-fold remain missed folds. Keep
  the expanded 26-combination obligation separate. No conclusion for later
  opcode batches follows from this check.
* [Dfp](limitations-Dfp.md) and [Dround](limitations-Dround.md) require
  explicit formats, precision and modes. K=1685 has an afn hole even
  though the diagnostic also mentions choice. The packed CLAMP path
  uses two checked f16 sites. Untyped or flagged forms stay refused.
  Scalar and packed controls use fixed bit patterns. The independent
  Lean format check replaces any sampled comparison.
* [E](limitations-E.md) now accepts scalar bit extraction, insertion and
  unmerge of integral pointers with checked layout and field types (K=1866).
  These transformations concern address bits. Object identity, inbounds,
  descriptor semantics and dereference permissions do not follow from them.
  All access claims still require `memory-interference:no-other-agent`.
  In one sequential context no other agent changes bytes read or observes
  intermediate states. Neither global nor LDS memory is assumed private.
* [F](limitations-F.md) retains branch, predecessor, loop and event
  obligations. Unmatched control, ambiguous definitions and open block
  relations prevent a whole-function decision.
* [G](limitations-G.md) retains the preload and context requirements.
  K=3 lacks an ABI relation. K=0 reports an unmodeled memory attribute.
  Unknown effects, atomics, volatile accesses, barriers and fences stay
  refused. LLVM vector lanes are separate from EXEC lanes. No claim
  spans waves.

History reports 255/516 unfiltered (241 proofs, 14 refutations, 240
unsupported, 20 unknown and one local refutation). Both occurrences of
ushlsat_and_2 retained REFUTED. The six historical origins below include
unchanged controls. The counts concern this same post-G measurement only.

| History origin | Proved | Unknown | Unsupported | No GMIR change |
| --- | ---: | ---: | ---: | ---: |
| combine-shift-imm-chain-shlsat | 4 | 3 | 1 | 0 |
| combine-binop-s64-with-s32-mask | 16 | 0 | 0 | 1 |
| combine-shl-from-extend-narrow.prelegal | 7 | 0 | 0 | 1 |
| postlegalizer-combiner-buildvector-identities | 5 | 0 | 0 | 2 |
| postlegalizercombiner-select | 1 | 0 | 2 | 1 |
| postlegalizer-combiner-trunc-bitcast-buildvector | 6 | 0 | 0 | 0 |

## Reproduction and costs

Use the [CI reproduction commands](baseline.md#ci-reproduction) with K from
the cause table. To reproduce just the derived tables, point ARTIFACT at the
unpacked `pre-isel-51797979425-1` directory. The reader checks both SHA-256
values, every frozen row and accepted replay status. It runs no verifier.

```bash
python3.13 -B -S docs/pre-isel/diagnosis.py "$ARTIFACT" .build/phase25/Close-tables
cmp docs/pre-isel/undecided-Close.tsv .build/phase25/Close-tables/undecided-Close.tsv
cmp docs/pre-isel/costs-Close.tsv .build/phase25/Close-tables/costs-Close.tsv
```

[Costs and outcomes](costs-Close.tsv) group changed comparisons by pass,
family and type. Each pair contributes once per distinct key across either
side. Intrinsics use the registry's exact opcode and ID pair. For example,
K=0 counts workitem.id.x under `amdgpu_gmir` and keeps kernarg.segment.ptr
under its printed opcode and ID. Group membership does not imply a proof.
Groups overlap.
Times cover complete commands, including unsuccessful attempts and rejected
replays. For gfx1250, verification took 25,414,190 ms summed across processes,
median 380 ms, nearest-rank p95 11,460 ms, peak 11,348,768 KiB. Replay
took 5,609,730 ms summed, median 300 ms, p95 3,940 ms, peak 11,350,208 KiB.
The sums do not measure parallel job duration. Cold versus warm performance,
proof reuse, matrix and source audit results, replay of current claims and
comparison of timeouts and memory exhaustion remain CI pending for H.

## Resolved deferred findings

The references identify fixes in the stage base or this patch. New regression
execution and independent replay are CI pending. The reviewer owns final
disposition of the IDs.

| ID | Evidence |
| --- | --- |
| F25-001 | `preisel.output_copies` records terminal physical copies. `test_named_classifications` checks the frozen fixture. |
| F25-002 | [A limitations](limitations.md) records the single default RegBankSelect mode and the 19 dual-mode files. |
| F25-003 | `benchmark.merge` checks every retained ID, scope and replay. `test_retained_claim_lost` covers loss of a decision. |
| F25-004 | `preisel.EXPORTS` separates export effects from exp2. `test_intrinsic_scopes` checks all six exports. |
| F25-005 | `merge` keeps the actual answer and a separate expectationError. The loss test also reverses both signs. |
| F25-006 | `diagnosis.ordered_accesses` records AS2 and the M0 operand for both ordered DS IDs in benchmark output. `test_intrinsic_scopes` checks both sides. |
| F25-007 | `test_gfx1250.Freeze.test_baseline` passes the original C1-P and C1-R output and replay through `result_of` with opposite expectations. |
| F25-008 | `region_memory` checks payloadSpace independently. See `test_pointer_payload_needs_its_own_layout`. |
| F25-009 | The independent interpreter uses a power-of-two default for stores. See `test_three_byte_store_defaults_to_word_alignment`. |
| F25-010 | `families/shifts.py` tries reflexivity without forcing it. `test_preisel_scalar` includes split_funnel. |
| F25-011 | The standalone `batch_b.py check` calls the migration-aware `compare_batch`. |
| F25-012 | `test_dfp` checks the pinned header and both sides with GMIR_LLC in addition to the earlier FP compiler. |
| F25-013 | `exact_fp_cause` prioritizes missing precision. See `test_diagnosis_preserves_the_blocker`. |
| F25-014 | `test_legalizer_capture` checks all four v4bf16 lanes across the two halves. join_halves and exchange_halves require opposite function verdicts and replay. |
| F25-015 | `test_mandatory_controls` follows output dependencies and requires a changed live opcode with both verdicts. It checks mode and vector controls. |
| F25-016 | `production_requests.COMPARED` includes test_dfp explicitly. |
| F25-017 | The packed-width rule admits i512. wide_merge and wide_swap in `test_preisel_vectors` cover explicit merge and unmerge. |
| F25-018 | Generation and replay call `_vector_composition.unstable`. See `test_unpinned_over_limit`. |
| F25-019 | `region_vector_ops.regroup` projects wide containers by unmerge. wide_container_swap requires an i512 bitcast refutation and replay. |
| F25-020 | `test_pass_changes` checks the compiler header before recapturing all nine operations. |
| F25-021 | `test_region_fastmath.Meaning` executes the seven rounding operations with nnan, ninf and nsz. |
| F25-022 | `test_shared_operand_binding` checks three uses of one pick and the replayed program identities. |
| F25-023 | `_amdgpu_float.lane_site` checks the signature and `_expansion.checked` accounts for every lane. Packed controls cover order, mode, replay and a duplicated input. |
| F25-024 | half_median, half_clamp and double_clamped have wrong-result controls. `tests/dround/Bridge.lean` checks selectionFormats. |
| F25-025 | [Dround](limitations-Dround.md) maps D07 and D08 to the current refusal tests. |
| F25-026 | mixed_medians checks both extension operations. mixed_dynamic requires refusal even with a valid integer expansion. |
| F25-027 | [AMDGPU integer signatures](../families/amdgpu_integer.md) include the i32 to f32 UBYTE form. |
| F25-028 | `Freeze.check_target` compares representation, triple, CPU and features on both the archive and recapture. |
| F25-029 | `_amdgpu_intrinsics` requires the complete supported workItemIDX descriptor. `test_import` rejects altered masks. |
| F25-030 | `test_preisel_intrinsics.Production` checks the real prelegalizer pass separately from the isolated postlegalizer fixture. |
