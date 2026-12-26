# GlobalISel audit of 100 additional LLVM PRs

The [fixture ledger](globalisel-100.tsv) records the exact changed file, blob,
RUN line and result for each PR in test order. The [Lean ledger](globalisel-100-lean.tsv)
records each distinct obligation, its scope, semantic key and replay verdict.

## What ran

We excluded PRs from the previous rounds and earlier recorded investigations.
We selected merged LLVM PRs with GlobalISel in the title and a changed test
whose blob matched [the LLVM checkout](https://github.com/llvm/llvm-project/tree/751af27684094d3c5a88b8b335296d515c2d9297).
The sample contains 46 AArch64, 28 AMDGPU, 21 RISC-V and 5 Mips PRs.
We tested one fixture and one positive llc/FileCheck command per PR in sequence,
retesting after fixes. Selection favored MIR, GlobalISel paths and files with
more edits. A new RUN or a prefix with more changed checks took priority.

All 100 native checks passed on this single LLVM build. For the release
build we substituted the generated combiner rule IDs for the named filters
in #246056 and #240355. The ledger preserves the original commands. The IDs
are build-specific. We did not build the base and head compilers of each PR.
The following results apply only to the sampled tests.

| Outcome | PRs | Meaning |
| --- | ---: | --- |
| IR capture | 67 | Compiled at a generic cut and matched selected function names |
| Proved obligations only | 12 | At least one proved obligation and no refuted obligation |
| Counterexample | 2 | At least one refutation of the fixture rewrite |
| Scope limit | 16 | No accepted semantic result within the current model or budget |
| Diagnostic | 2 | Checked value-tracking output with FileCheck |
| Unchanged | 1 | No change in the selected GMIR |

All 367 selected IR functions were present by name. Of those, 340 had usable
generic bodies. The other 27 had `failedISel` in six tests (#250520, #248777,
#247573, #238927, #237856 and #231981). The capture columns count only the
selected names. A successful native check can include an expected fallback.
A pre-bank capture does not validate final instruction selection.

For MIR, the comparison uses the fixture input and the expected output from
its checks. Lean accepted replay for **76 distinct obligations** from 14 PRs.
Of these, 27 proved the emitted rewrite, 27 proved a restricted observation
and 22 refuted the emitted rewrite. The scope column identifies projections
such as a predicate bit or a payload with defined inputs. One proved
obligation does not certify other functions or the PR as a whole.

## Two poison counterexamples

- [#249569](https://github.com/llvm/llvm-project/pull/249569) had 21 distinct
  refutations across 22 AMDGPU GFX8 shuffle functions. The `0_0` and `2_0`
  cases emitted identical obligations. Packing two 16-bit lanes into one
  scalar can spread poison to a defined lane even for an identity shuffle.
- [#244663](https://github.com/llvm/llvm-project/pull/244663) proved
  `keep_low_32_v2i32` and refuted `keep_low_32_v4i16`. In the latter, lane 0
  can be poison while lane 1 is zero. Combining them as a 32-bit lane loses
  the defined zero under the verifier's per-lane poison model.

The minimized tests check both the all-zero input and the single-poison
input. Establishing an LLVM regression would also require comparing against
the base revision and confirming the intended poison semantics at that stage.

### Replay the GFX8 shuffle fix

The [21 Lean theorems](../../tests/ShuffleFreeze.lean) check the GFX8
legalizer output of [LLVM 338731e791](https://github.com/lialan/llvm-project/commit/338731e791dc2444405b42f00a93634e14b8101d).
The historical refutations above remain results for the original lowering.
From the lean-gmir root, run `lean tests/ShuffleFreeze.lean` with the pinned
toolchain. The regression matrix also runs this file in group 1.

Each theorem quantifies over all 16-bit inputs, per-lane poison flags and
independent choices for each frozen lane. If a mask selects a defined lane,
the corresponding output must contain that value. An undef mask element
or a selected poison lane imposes no constraint. The single-block
[translator](shuffle_freeze.py) checks the input copies and output register,
requires a freeze before packing, and accepts only in-range shifts. Under
these conditions the remaining operations produce defined bits. It checks
that the extra function named `2_0` still translates to the same obligation
as `0_0`.

To check the translation against LLVM, set `LLVM` to a checkout of the
linked commit and `LLC` to its AMDGPU-enabled llc binary.

```sh
src="$LLVM/llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-shuffle-vector.s16.mir"
tmp=$(mktemp -d)
"$LLC" -mtriple=amdgpu8.03-mesa-mesa3d -run-pass=legalizer -verify-machineinstrs "$src" -o "$tmp/gfx8.mir"
python3 docs/audits/shuffle_freeze.py "$src" "$tmp/gfx8.mir" > "$tmp/ShuffleFreeze.lean"
cmp tests/ShuffleFreeze.lean "$tmp/ShuffleFreeze.lean"
lean "$tmp/ShuffleFreeze.lean"
```

As negative controls, the parent build at `f6898433de` fails the translator's
freeze check. Changing the first right shift from 0 to 16 in the legalized
`v2s16_v2s16_0_1` case makes Lean find a counterexample with two defined lanes.
These are standalone bitvector proofs under the per-lane poison model.
The MIR translation is trusted. The results do not establish a hardware
miscompilation or a regression introduced by #249569.

## Remaining boundaries

The scope-only rows cover target instruction selection, ABI and memory
effects, shared undef across freezes, FP modes, EXEC, conversion intrinsics
and decoder limits. In #238389 two signed high-product functions exceeded
the expression budget and a third exceeded the instruction budget. In
#243041 seven functions yielded proofs. The eighth, `select_v4s1_s1`, still
has an observable `G_ANYEXT` through multiple stages of packing. The checker
keeps these cases outside the proved count.

## Regression coverage

The table maps each change to new tests in
[test_pr_frontend.py](../../tests/test_pr_frontend.py), with one additional
bitfield test in [test_slices.py](../../tests/test_slices.py). The Lean
lowering tests also try incorrect rewrites to catch overbroad acceptance.

| LLVM PR | Behavior under test | Regression methods |
| --- | --- | --- |
| #252368 | Equivalent integer COPY annotations and bitfield output widths | `test_integer_copy_spelling`, `test_bitfield_integer_output` |
| #252230, #252177 | Report input opcodes and require banked SSA for instruction selection | `test_selection_diagnostic`, `test_selection_after_bank_select_requires_banked_input` |
| #252186 | Trace defined packed bits to their actual inputs and reject unsupported routing | `test_packed_extension_tracks_actual_source`, `test_packed_extension_fail_closed`, `test_masked_shift_packing_keeps_only_the_defined_bit` |
| #251020, #250475 | Capture before bank selection when the lit test stops after isel | `test_final_isel_run_uses_generic_capture`, `test_capture_replaces_late_stop_in_argv`, `test_post_isel_snapshot_and_paired_capture` |
| #250696 | Associate leading FileCheck edits with the named definition | `test_ir_checks_before_definition` |
| #250236 | Concatenation and integer producers of bfloat payloads | `test_concat_is_a_representation_operation`, `test_bfloat_integer_producers` |
| #249569, #244663 | Preserve poison witnesses in scalar and paired-lane packing | `test_shuffle_v2s16_scalar_pack`, `test_keep_low_v4i16` |
| #248949 | Limit the FP class claim to the observed bit | `test_observe_only_class_bit`, `test_nan_normal_and_signed_zero_predicates` |
| #247413, #229866 | Run value tracking as a diagnostic | `test_print_pass_is_diagnostic_only`, `test_tracking_preserves_target_argv` |
| #246440 | Signed constant division and remainder correction | `test_signed_constant_division_proof_and_bad_multiplier`, `test_signed_remainder_correction` |
| #246279, #243779 | Preserve order of virtual uses on S_NOP and return | `test_virtual_uses_are_ordered`, `test_virtual_return_uses` |
| #244899 | Respect each function's denormal environment | `test_nondefault_environment_is_local` |
| #243779 | Limit shuffle observations to jointly defined lanes | `test_shared_undef_only` |
| #243041 | Pointwise and broadcast select masks, including pointer payloads | `test_pointwise_uniform_compare`, `test_broadcast_mask_and_pointer_payload` |
| #243041 | Split poison cases per output and keep the existing vector strategy | `test_poison_splits_follow_outputs`, `test_separate_poison_cases_per_observation`, `test_split_budget_is_local_to_semantics` |
| #241329 | Reject explicit EXEC effects | `test_exec_cannot_be_dropped_as_a_register_constraint` |
| #240959 | Check pointer widths and integral address spaces | `test_lds_width_and_nonintegral_layout`, `test_vector_lds_and_scalar_global` |
| #240364 | Restrict the no-aliases flag to RISC-V | `test_riscv_only` |
| #240355 | Restrict the demanded-bits rule pair to a targeted AMDGPU expectation | `test_amd_packed_pair_is_expectation_only`, `test_pair_requires_explicit_target` |
| #237856 | Attribute fallback diagnostics to named functions | `test_named_fallback` |
| #237070 | Distinguish debug records from attribute references | `test_dbg_value_preserves_attribute_references` |
| #236058 | Observe the last write to w0 and check signed high multiplication | `test_last_write_is_observed`, `test_signed_high_product` |
| #236058 | Check signed and unsigned overflow, including a 24-bit mask | `test_signed_overflow_from_high_word`, `test_unsigned_overflow_from_high_word`, `test_unsigned_overflow_with_24_bit_mask` |

We also ran the 43 new methods against the Python sources at
[67bed5b](https://github.com/lialan/lean-gmir/commit/67bed5b) with the same Lean build.
41 methods failed there, including tests calling helpers absent at that revision.
Both poison witnesses already reproduced at that revision. They protect the
existing detection behavior. All 43 methods pass with the fixes.

Run the focused regressions from the repository root with the project toolchain.

```sh
lake build gmir
PYTHONPATH=tests:integration:region-core/python python3 -m unittest tests.test_pr_frontend tests.test_slices.FrontendSlices
```
