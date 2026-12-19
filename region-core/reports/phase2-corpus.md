# Phase 2 corpus result (acceptance row S20)

This report covers acceptance row S20 of `~/gmir/02-region-simulation.md` (section 1.3, task 2.13).
It has four parts: the corpus run numbers, the triage of the refuted rows, the loop shape census, and the commands to repeat the work.

Compiler: `~/llvm-project/build/bin/llc`, LLVM 24.0.0git, optimized build with assertions.
The binary was built on 2026-10-28. The LLVM source files in `~/llvm-project` are dated 2026-11-15.
The binary is older than the source. Part 2 shows why this matters.

## 1. Corpus run

Input: every AMDGPU `.mir` test with a combiner RUN line. Output directory: `~/gmir/p2-work/corpus3/`.

| Item | Count |
|---|---|
| Test files run | 81 |
| Test files that failed capture | 2 |
| Function rows | 771 |

The two failed files:

- `combine-fold-binop-into-select`: "unexpected cut on MIR input" (RUN line uses `-simplify-mir`).
- `legalize-trap`: "expected llc with one %s" (RUN line is inside `%if asserts`).

Status counts:

| Status | Rows |
|---|---|
| `UNSUPPORTED` | 358 |
| `NO_GMIR_CHANGE` | 244 |
| `PROVED` | 129 |
| `SLICE_PROVED` | 15 |
| `UNKNOWN` | 14 |
| `REFUTED` | 11 |

There are no rows with status `REGIONS_REFUTED` now. The 20 rows that Phase 1 called `REGIONS_REFUTED` now have status `REFUTED` (9 rows) or `SLICE_PROVED` (9 rows), and each still has one region with status `REGION_REFUTED`. The other 2 `REFUTED` rows come from the older whole-function check and have no refuted region. Part 2 covers all 20.

### Function-level composition

80 rows went to the function-level composition (the row has a `function` object).
Lean proved 68 of them (`function.status = PROVED`).
12 were not upgraded. Their `function.status` is `REGIONS_PROVED`. Their row status stays `PROVED` from the older whole-function check.

| File | Function | Reason | What the composer does not accept |
|---|---|---|---|
| `combine-redundant-and` | `test_lshr_and` | `composition: unmodeled-opcode` | `G_UBFX` in the new side |
| `postlegalizercombiner-sbfx` | `bfe_sext_inreg_ashr_s32` | `composition: unmodeled-opcode` | `G_SBFX` |
| `postlegalizercombiner-sbfx` | `bfe_sext_inreg_ashr_s64` | `composition: unmodeled-opcode` | `G_SBFX` |
| `postlegalizercombiner-sbfx` | `bfe_sext_inreg_lshr_s32` | `composition: unmodeled-opcode` | `G_SBFX` |
| `postlegalizercombiner-ubfx` | `bfe_and_ashr_s32` | `composition: unmodeled-opcode` | `G_UBFX` |
| `postlegalizercombiner-ubfx` | `bfe_and_lshr_s32` | `composition: unmodeled-opcode` | `G_UBFX` |
| `postlegalizercombiner-ubfx` | `bfe_and_lshr_s64` | `composition: unmodeled-opcode` | `G_UBFX` |
| `postlegalizercombiner-ubfx` | `bfe_lshr_and_s32` | `composition: unmodeled-opcode` | `G_UBFX` |
| `postlegalizercombiner-ubfx` | `bfe_lshr_and_s64` | `composition: unmodeled-opcode` | `G_UBFX` |
| `combine-simplify-demanded-bits` | `ashr_to_lshr_i64_i32` | `composition: instruction-flags` | `exact G_ASHR` in the old side |
| `combine-simplify-demanded-bits` | `lshr_i64_i32` | `composition: instruction-flags` | `exact G_LSHR` in the old side |
| `combine-simplify-demanded-bits` | `shl_i64_i32` | `composition: instruction-flags` | `nuw nsw G_SHL` in the old side |

Where the composer stops:

- `unmodeled-opcode`: `integration/region_program.py:233`. `G_UBFX` and `G_SBFX` are not in `SHAPES` (`integration/region_program.py:41`).
- `instruction-flags`: `integration/region_program.py:186-187`. Any instruction flag stops the composition.

## 2. Triage of the refuted rows

Method. For each row I read the before and after MIR of the function, the region counterexample, and the row witness. I then computed the old and new values by hand from the opcode semantics. For the shift rows a script (`~/gmir/p2-work/census/triage/shlsat_eval.py`) also checked 200,009 inputs per function.

Semantics used:

- `G_SSHLSAT a, s`: `a << s` as a signed value. If the result does not fit in 32 bits, the result is `0x7fffffff` (a >= 0) or `0x80000000` (a < 0).
- `G_USHLSAT a, s`: `a << s`. If the result does not fit, the result is `0xffffffff`.
- A shift amount of 32 or more gives poison. No witness below uses such an amount.
- `G_AMDGPU_CVT_F32_UBYTEn x`: unsigned byte `n` of `x` (bits `8n+7 .. 8n`) converted to `float`. The model uses `G_UITOFP (G_UBFX x, 8n, 8)` (`integration/slices.py:333-339`).

Verdicts: (a) real difference in the captured GMIR, (b) model false alarm, (c) capture artefact, (d) cannot tell.

| Verdict | Rows |
|---|---|
| (a) real difference | 10 (9 shift rows, 1 cvt row) |
| (b) model false alarm | 10 (5 and rows, 4 sext-inreg rows, 1 fptrunc row) |
| (c) capture artefact | 0 |
| (d) cannot tell | 0 |

### Group A1. Saturating shift of shifted logic (9 rows, verdict a)

File `combine-shift-of-shifted-logic-shlsat`. RUN: `llc -mtriple=amdgpu6.00 -run-pass=amdgpu-prelegalizer-combiner`.

The captured `llc` rewrites `sat (logic (sat x, c1), y), c2` into `logic (sat x, c1+c2), (sat y, c2)`. This rule is only correct for plain shifts. It is not correct for `G_SSHLSAT` or `G_USHLSAT`.

The current LLVM source already has the fix. `llvm/include/llvm/Target/GlobalISel/Combine.td:398-412` limits `shift_of_shifted_logic_chain` to `G_SHL`, `G_ASHR` and `G_LSHR` (`plain_shift_chain_frags`). The CHECK lines of the test expect no change for every `*shlsat*` function. The captured binary (2026-10-28) is older than this source (2026-11-15). So this is a real miscompile in the binary that was used. It is not a new upstream bug. With this binary, the lit test would fail.

| Function | Status | Input x | Old (hand) | New (hand) | Hand calculation |
|---|---|---|---|---|---|
| `sshlsat_and_1` | REFUTED | `ffffffff` | `7fffffff` | `7ffffff0` | old: sat(x,2)=`fffffffc`, & `3ffffffc` = `3ffffffc`, sat(.,2) overflows → `7fffffff`. new: sat(x,4)=`fffffff0` & sat(`3ffffffc`,2)=`7fffffff` |
| `sshlsat_and_2` | REFUTED | `ffffffff` | `7fffffff` | `7fffff00` | old: sat(x,5)=`ffffffe0`, & `1fffffe0` = `1fffffe0`, sat(.,3) → `7fffffff`. new: sat(x,8)=`ffffff00` & `7fffffff` |
| `sshlsat_and_3` | REFUTED | `00000001` | `00000000` | `00080000` | old: sat(x,3)=8, & `10000` = 0, sat(0,16)=0. new: sat(x,19)=`00080000` & sat(`10000`,16)=`7fffffff` |
| `sshlsat_or_1` | REFUTED | `00000001` | `80000000` | `80000010` | old: sat(x,2)=4, \| `c0000003` = `c0000007`, sat(.,2) → `80000000`. new: sat(x,4)=`10` \| sat(`c0000003`,2)=`80000000` |
| `sshlsat_or_2` | REFUTED | `00000001` | `80000000` | `80000100` | old: sat(x,5)=`20`, \| `e000001f` = `e000003f`, sat(.,3) → `80000000`. new: `100` \| `80000000` |
| `sshlsat_or_3` | REFUTED | `ffffffff` | `fff80000` | `ffffffff` | old: sat(x,3)=`fffffff8`, \| `10000` = `fffffff8`, sat(.,16)=`fff80000`. new: sat(x,19)=`fff80000` \| sat(`10000`,16)=`7fffffff` |
| `sshlsat_xor` | REFUTED | `80000000` | `80000000` | `80155540` | old: sat(x,3)=`80000000`, ^ `aaaa` = `8000aaaa`, sat(.,5) → `80000000`. new: `80000000` ^ sat(`aaaa`,5)=`00155540` |
| `ushlsat_and_3` | REFUTED | `00000001` | `00000000` | `00080000` | old: 8 & `10000` = 0, sat(0,16)=0. new: sat(x,19)=`00080000` & sat(`10000`,16)=`ffffffff` |
| `ushlsat_xor` | REFUTED | `ffffffff` | `ffffffff` | `ffeaaabf` | old: sat(x,3)=`ffffffff`, ^ `aaaa` = `ffff5555`, sat(.,5) → `ffffffff`. new: `ffffffff` ^ `00155540` |

Every hand value matches the region counterexample and the row witness in the report.

Two other rows in the same file have the same real difference, but the tool reports `UNKNOWN`. These are missed refutations, not false alarms:

- `ushlsat_and_1` (`UNKNOWN`, `unconfirmed-witness`). The row witness is x=`17e0a63c`: old `7e0a63c0`, new `fffffff0`. By hand: sat(x,2)=`5f8298f0`, & `3ffffffc` = `1f8298f0`, sat(.,2)=`7e0a63c0`. New: sat(x,4) overflows → `ffffffff`, & sat(`3ffffffc`,2)=`fffffff0`. The kernel did not confirm the witness (`integration/regions.py:313-318`).
- `ushlsat_and_2` (`UNKNOWN`, no witness). x=`04df6530`: old `df653000`, new `ffffff00`. Sampling (68 inputs) did not find it.

`ushlsat_or_1`, `ushlsat_or_2` and `ushlsat_or_3` (`UNKNOWN`) gave the same value on all 200,009 sampled inputs. No difference was found. This is not a proof.

### Group A2. CVT_F32_UBYTE through a narrow shift (1 row, verdict a)

File `combine-amdgpu-cvt-f32-ubyte`, function `cvt_f32_ubyte1_zext_lshr_8`. RUN: `llc -mtriple=amdgpu8.03-amd-amdhsa -run-pass=amdgpu-postlegalizer-combiner`. Row status `REFUTED` from the older whole-function check. The only region is `UNSUPPORTED` (`unmodeled-target-opcode`).

Before:

```
%trunc:_(s16) = G_TRUNC %arg(s32)
%shift:_(s16) = G_LSHR %trunc, 8
%zext:_(s32) = G_ZEXT %shift(s16)
%result:_(s32) = G_AMDGPU_CVT_F32_UBYTE1 %zext
```

After: `%result:_(s32) = G_AMDGPU_CVT_F32_UBYTE2 %arg`.

Hand calculation. `%zext` is `arg[15:8]` in bits 7..0, and bits 31..8 are zero. Byte 1 of `%zext` is 0. So the old result is always `0.0` (`00000000`). The new result is `float(arg[23:16])`. For arg=`ffffffff` the new result is `255.0` = `437f0000`. This matches the recorded counterexample (`00000000` vs `437f0000`).

Cause in LLVM: `AMDGPUPostLegalizerCombinerImpl::matchCvtF32UByteN` (`llvm/lib/Target/AMDGPU/AMDGPUPostLegalizerCombiner.cpp:281-303`). It looks through the `G_ZEXT` (line 286), matches the 16-bit `G_LSHR` (line 290), and adds the shift amount to the byte offset. It does not check that the new offset (16) is inside the width of the shifted value (16 bits). `applyCvtF32UByteN` (line 309-323) then any-extends the `s16` value, so byte 2 reads bits that the old program never used. The test CHECK line (`combine-amdgpu-cvt-f32-ubyte.mir:312`) expects this output. The source file is the current one (2026-11-15). This looks like a real upstream LLVM bug. Before a report upstream, confirm it with a current `llc` build and an end-to-end run.

### Group B1. Load result without its range fact (9 rows, verdict b)

Files `postlegalizercombiner-and` (5 rows) and `combine-sext-inreg` (4 rows). Row status `SLICE_PROVED` from the older whole-function slice check. Each row has one region with `REGION_REFUTED`.

| File | Function | Rewrite | Region counterexample |
|---|---|---|---|
| `postlegalizercombiner-and` | `remove_and_255_zextload` | `G_AND (G_ZEXTLOAD s8), 255` → the load | x0=`ffffffff`: old `000000ff`, new `ffffffff` |
| `postlegalizercombiner-and` | `remove_and_255_smax_zextload` | `G_AND (G_SMAX ld0, ld1), 255` → `G_SMAX` | x0=x1=`ffffffff`: old `000000ff`, new `ffffffff` |
| `postlegalizercombiner-and` | `remove_and_255_smin_zextload` | same with `G_SMIN` | same |
| `postlegalizercombiner-and` | `remove_and_255_umax_zextload` | same with `G_UMAX` | same |
| `postlegalizercombiner-and` | `remove_and_255_umin_zextload` | same with `G_UMIN` | same |
| `combine-sext-inreg` | `sext_inreg_s32_8_sextload_from_1` | `G_SEXT_INREG (G_SEXTLOAD s8), 8` → the load | x0=`80000000`: old `00000000`, new `80000000` |
| `combine-sext-inreg` | `sext_inreg_s32_9_sextload_from_1` | `G_SEXT_INREG (G_SEXTLOAD s8), 9` → the load | same |
| `combine-sext-inreg` | `sext_inreg_s32_9_zextload_from_1` | `G_SEXT_INREG (G_ZEXTLOAD s8), 9` → the load | same |
| `combine-sext-inreg` | `sext_inreg_s32_select_sextload_from_1` | `G_SEXT_INREG (G_SELECT c, sl0, sl1), 8` → `G_SELECT` | x0=1, x1=x2=`80000000`: old `00000000`, new `80000000` |

The input in each counterexample is the result of a load. A `G_ZEXTLOAD` of `s8` is always in `0..255`. A `G_SEXTLOAD` of `s8` is always in `-128..127`. So `ffffffff` and `80000000` cannot be load results, and each rewrite is correct. The older slice check knew this and proved all 9 rows.

Why the region path reports a difference:

- The region graph gives each load an effect record, not a value fact: `integration/region_graph.py:350-352`.
- The planner does not move an instruction with effects into a region: `region-core/python/region_core/planner/__init__.py:128` (`ins["effects"] is None`). So the region cannot grow to include the load (`writers`, line 112-120).
- `unmodeled()` (line 188-196) only reports producers with `effects["unknowns"]`. A load has `events`, not `unknowns`, so it is not reported.
- The reader of the region output is the return copy, so `at_observation` is true. `settle()` (line 202-209) then reports `REGION_REFUTED`.

The rule that is too strict: a region input that a load defines is treated as any 32-bit value. The extension width of `G_ZEXTLOAD` / `G_SEXTLOAD` is not given to the region as a fact. The row status is correct. Only the region entry is wrong.

### Group B2. NaN quieting in FPEXT/FPTRUNC (1 row, verdict b)

File `prelegalizer-combiner-fptrunc_fpext`, function `fptrunc_fpext_v2s16_to_v2s32_to_v2s16`. RUN: `llc -mtriple=amdgpu9.00-amd-amdhsa -run-pass=amdgpu-prelegalizer-combiner`. Row status `REFUTED` from the older whole-function check. The only region is `UNSUPPORTED` (`unmodeled-opcode`).

The rewrite is `G_FPTRUNC (G_FPEXT x)` → `x` for `<2 x s16>`. The counterexample is lane 0 = `7c01`, a signaling NaN. The model computes old `7e01` (quieted) and new `7c01`.

The model always quiets a NaN in a width change: `resize` in `GMIR/FloatingFold.lean:147-150` uses `quiet x`. The LLVM LangRef NaN rules allow three results for an operation that returns a NaN: the preferred NaN, a quieted input NaN, or the input NaN unchanged ("unchanged NaN"). With the unchanged choice, `fpext` of `7c01` keeps the payload and `fptrunc` gives `7c01` back. So `7c01` is an allowed old result, and the rewrite is a refinement. The model is stricter than LLVM here. (AMDGPU hardware quiets sNaN in `v_cvt_f32_f16`, but generic GMIR follows the LangRef rules.)

## 3. Loop shape census

Script: `tests/gmir/loop_census.py`. Output: `~/gmir/p2-work/census/loops.json`.

Method. Each `.ll` file goes through `llc -mtriple=amdgcn -mcpu=gfx1250 -global-isel -stop-after=legalizer -o -`. The RUN lines are ignored. A file is skipped when `llc` fails or runs longer than 60 s. The script builds the CFG from `bb.N` and `successors:`, finds natural loops by dominators, and merges back edges with the same header. The GlobalISel directory had fewer than 100 functions with loops, so the first 300 files of `llvm/test/CodeGen/AMDGPU/*.ll` were also run.

Note: plan section 1.3 says the census should use snapshots from `gmir pass`. This census uses the legalizer output of `llc` directly, as the task asked. I did not check that `gmir pass` snapshots give the same CFGs.

| | GlobalISel/*.ll | AMDGPU/*.ll (first 300) | Total |
|---|---|---|---|
| Files | 473 | 300 | 773 |
| Files run | 447 | 260 | 707 |
| Skipped (llc failed / no functions) | 26 / 0 | 38 / 2 | 64 / 2 |
| Functions | 5,862 | 3,932 | 9,794 |
| Functions with loops | 42 | 31 | 73 |
| Functions where every loop is simple | 38 | 28 | 66 |
| Loops | 55 | 32 | 87 |
| Simple loops (single latch, single exit, not nested) | 47 | 29 | 76 |
| Nested loops (both inner and outer counted) | 8 | 0 | 8 |
| More than one latch | 0 | 3 | 3 |
| More than one exit edge | 0 | 0 | 0 |
| Without a preheader | 0 | 0 | 0 |
| Functions with an irreducible edge | 0 | 0 | 0 |
| Simple loops with a header PHI counter compared with a constant | 21 | 1 | 22 |
| Deepest nesting | 1 | 0 | 1 |

Shapes:

- 76 loops (87%): single latch, single exit, not nested.
- 8 loops: single latch, single exit, nested. These are four inner/outer pairs in `divergence-structurizer.ll` (`irreducible_cfg`) and `divergence-temporal-divergent-i1.ll` (`nested_loops_temporal_divergence_*`).
- 3 loops: two latches, single exit, not nested. These are the waterfall loops in `amdgpu-simplify-uniform-waterfall.ll` (`trivial_uniform_waterfall`, `uniform_waterfall`) and `amdgpu-uniform-intrinsic-combine-cmp.ll` (`uniform_waterfall`).

What this says about the shape limit of plan section 6.3:

- Loops are rare: 73 of 9,794 functions (0.75%) have a loop.
- When there is a loop, the first shape limit (single latch, single exit, not nested, with preheader) covers 76 of 87 loops (87%) and 66 of 73 functions.
- No loop has more than one exit edge. The AMDGPU structurizer runs before GlobalISel and leaves one exit block. So `multi-exit-loop` does not occur in this input.
- `irreducible-loop` does not occur. The `irreducible_cfg` test is reducible after the structurizer.
- The gaps that occur are `nested-loop` (8 loops) and `multi-latch-loop` (3 loops).
- The counter test is best effort. Only 22 of 76 simple loops have a header PHI (or PHI plus or minus a constant) that a `G_ICMP` compares with a constant. Many structurized loops exit on an `i1` value from `llvm.amdgcn.if.break` / `llvm.amdgcn.loop`, or compare with a value that is not a constant.
- None of these loops is in the combiner `.mir` corpus of part 1. That corpus has no loops.

## 4. Commands to repeat

Set up (every shell):

```
cd /home/nod/workspace/lean-gmir/.claude/worktrees/phase02
. ~/gmir/bin/env.sh
```

Corpus run (needs `.lake/build/bin/gmir`; a test that already has `out/report.json` is skipped):

```
python3.13 tests/gmir/corpus_functions.py ~/llvm-project ~/llvm-project/build/bin/llc ~/gmir/p2-work/corpus3
```

Summary only (writes `~/gmir/p2-work/corpus3/summary.json` from existing reports):

```
python3.13 tests/gmir/corpus_functions.py ~/llvm-project ~/llvm-project/build/bin/llc ~/gmir/p2-work/corpus3 --summarize-only
```

Triage list (all 20 rows with `REFUTED` or a `REGION_REFUTED` region):

```
python3.13 ~/gmir/p2-work/census/triage/list_refuted.py ~/gmir/p2-work/corpus3
```

Hand check of the shift rows (about 2 minutes):

```
python3.13 ~/gmir/p2-work/census/triage/shlsat_eval.py ~/gmir/p2-work/corpus3/combine-shift-of-shifted-logic-shlsat
```

Check that the source has the shlsat fix and that the binary is older:

```
grep -n plain_shift_chain_frags ~/llvm-project/llvm/include/llvm/Target/GlobalISel/Combine.td
ls -l --time-style=full-iso ~/llvm-project/build/bin/llc ~/llvm-project/llvm/include/llvm/Target/GlobalISel/Combine.td
```

Loop census (about 3 s on 32 cores; `--limit` sets the number of extra AMDGPU files):

```
python3.13 tests/gmir/loop_census.py ~/llvm-project ~/llvm-project/build/bin/llc ~/gmir/p2-work/census/loops.json --limit 300
```
