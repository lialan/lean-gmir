# Phase 2, S15: build and replay without hardware libraries

Clause of S15 (plan `~/gmir/02-region-simulation.md`, section 8):
"去掉全部硬件库和可选实验，GMIR 主流程仍可构建和回放".

Result: the clause holds, with one small change to `Main.lean` that is not only a "not built" stub.
The worker in `Main.lean` decodes every DAG with `AMDGCN.decode`. The flow needs this call. See "Still required".

## Commands

```
. ~/gmir/bin/env.sh
python3.13 ~/gmir/p2-work/nohw/no_hardware_build.py \
    --repo /home/nod/workspace/lean-gmir/.claude/worktrees/phase02
# defaults: --work ~/gmir/p2-work/nohw/tree  --out ~/gmir/p2-work/nohw/result.json
# --closure-only prints the closure and stops
```

The script uses `--repo` only to read files. It copies the tracked files (`git ls-files`, no `.lake`) two times:

- `tree/error`: Main.lean as specified. The three AMDGCN uses give the "not built" error.
- `tree/generic`: the same, but `AMDGCN.decode dag` becomes:
  "GMIR.decode dag, or the 'not built' error if the DAG has a `G_INTRINSIC:amdgcn-` opcode".

For each copy, the script runs `lake build` and these steps. Each step is followed by
`gmir replay --evidence <dir> --strict`.

1. `gmir diff before.mir after.mir --forward` on `count_mask` (fixture `tests/gmir/fixtures/24.0.0git/count-mask`).
2. The same with `--total`.
3. `count_mask_bad_backedge` (from `tests/test_regions.py`). The expected result is REFUTED.

Run log: `~/gmir/p2-logs/nohw.log`. Build logs and command logs: `~/gmir/p2-work/nohw/tree/<variant>.run/`.

## What was removed

- Library `AMDGCN`: `AMDGCN.lean` and its `[[lean_lib]]` entry in `lakefile.toml`.
- 29 of 78 GMIR modules. The imports were removed from `GMIR.lean` and the files were deleted.
  - Target modules (12): AArch64, AMDGPUState, InlineAsm, Legalizer, Med3, Mips, Policies, PtrMask,
    ScalableInsert, Selection, WaveExit, X86.
  - Optional experiments and other modules (17): BFloat, BFloat64, BFloatLower, BitFieldBounds, BitTest,
    Choices, Division, FPRefine, FixedDivision, FixedWide, FloatScale, Freeze, HalfPack, Lanes, Orc,
    Transfer (it also has the AMDGPU MIN3/MAX3 transfer), WidenRotate.
- Kept: 49 GMIR modules, and RegionCore.

## How the closure is computed

The rendered Lean only has `import GMIR` (the umbrella). Thus the import line does not tell which modules the flow needs.
The script finds the GMIR declarations that the flow names, and then gets the import closure of their modules.
It uses these sources:

- `Main.lean`: direct imports (`GMIR.FoldRequest`, `GMIR.Decode`), and the names it uses through the umbrella.
  This includes the parts of `GMIR.checkedRules`.
- The region renderer: strings in `integration/region_*.py`, and the module constants that it reaches.
  Examples are `bitwise.BIT_TACTICS` and `proof.WORDSYM_THEOREMS`. Because of this constant, `WordSymRefineSound` and `WordSymGuardSound` are kept.

A text index of the GMIR sources maps each name to its module.

## Still required

- No GMIR target module is in the closure.
- `AMDGCN.decode` is required by the worker. Measured in `tree/error`: all 3 local regions of count-mask get
  `INVALID_INPUT: AMDGCN not built ... (decode)`. Thus the function is only `REGIONS_PROVED`, scope `ValueSlice`.
  Chain: `integration/mir.py:904` `call("evalBatch")` → `Main.lean:96` `AMDGCN.decode` →
  `AMDGCN.lean:89` `decodeWith AMDGCN.instruction` → for a non-intrinsic opcode, `GMIR.instruction`.
  This dependency is only in the code path. The flow does not use AMDGCN semantics. For a DAG without an AMDGCN intrinsic,
  `AMDGCN.decode` is equal to `GMIR.decode` (`GMIR/Decode.lean:410`). The `generic` variant uses this fact.
  The `generic` variant is a proposal. It is not a change to the repository.

## Conditional dependencies (removed, but reachable in the code)

`proof.reconstruct` makes the local certificates. It can use proof templates that name removed modules, but only for some DAGs.
Example: `region_program.certificate_source > proof.reconstruct > mir.read_rewrite > models.match > models.x86`
names `GMIR.X86.vector`. The script lists 22 such modules in `conditionalOnly` in `result.json`, each with its Python chain.
10 of them are target modules: AArch64, AMDGPUState, InlineAsm, Mips, Policies, PtrMask, ScalableInsert, Selection, WaveExit, X86. If a DAG needs one of these templates, its certificate fails the Lean check.
The failure is visible.

## Measured

| Variant | Step | Function result | Strict replay |
|---|---|---|---|
| both | `lake build` | exit 0; error 32.2 s, generic 29.7 s (cold, new `.lake`) | — |
| error | count-mask default | REGIONS_PROVED, ValueSlice (3 regions INVALID_INPUT) | ACCEPTED, no function theorem |
| error | count-mask `--total` | REGIONS_PROVED, ValueSlice | ACCEPTED, no function theorem |
| error | bad backedge | REFUTED, Function | ACCEPTED, REFUTED |
| generic | count-mask default | PROVED, Function, `source_returns_implies_target_returns`, 3 REGION_PROVED (20.6 s) | ACCEPTED, PROVED (10.1 s) |
| generic | count-mask `--total` | PROVED, Function, `total_on_admissible_inputs` (21.0 s) | ACCEPTED, PROVED (10.4 s) |
| generic | bad backedge | REFUTED, Function, `¬ GMIR.Program.Refines ...` (20.6 s) | ACCEPTED, REFUTED (9.9 s) |

The axioms of each theorem are `Classical.choice, Quot.sound, propext`. Each replay rechecks `library` (leanchecker on the stripped `GMIR`).
Script exit code: 0. The exit code is 0 if the `generic` variant passes all steps and both variants build.

## Not measured, and limits

- I did not run a control on the full tree in this run. Thus the times above have no baseline.
- Only count-mask and one refuted case were run. I did not run the other fixtures (`chain-n10`, `diamond`, `spin`/`down`) or `offline`/`pass`.
- The closure is a text index and not the Lean elaborator. It can include too much. The build and the Lean checks show that nothing needed was missed for these inputs.
- A DAG with an AMDGCN intrinsic, or one that needs a `conditionalOnly` template, is not supported in this build. Such a DAG gets a "not built" error or fails the Lean check. This was not tested.
- `gfx1100IEEE` in `capabilities` is an empty list, not an error. If `capabilities` throws, no worker client can start.
- The `generic` decode change is in the copy only. To make the clause hold in the repository, `Main.lean` needs the same change.
