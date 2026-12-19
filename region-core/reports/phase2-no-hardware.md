# Phase 2: the main flow without hardware libraries (row S15)

Date: 2026-12-19. Script: `region-core/scripts/no_hardware_build.py`.
Result of the run below: `~/gmir/p2-work/nohw/result3.json`. Log: `~/gmir/p2-logs/nohw3.log`.

## What the repository has

- `GMIR/Worker.lean` is the worker and the command line. It takes a `Hardware` record with three
  hooks: `request` (evaluate a target intrinsic), `decode` (decode a DAG) and `names`.
- `Main.lean` builds the executable `gmir` with the AMDGPU hooks of `AMDGCN.lean`.
- `MainCore.lean` builds the executable `gmir-core` with `Hardware.generic`: `GMIR.decode`, no
  intrinsic, an empty name list. Its import closure has no `AMDGCN` module
  (`tests/test_region_core_exe.py::test_no_hardware_import`).
- `GMIR_WORKER=gmir-core` makes the Python side use that executable (`integration/worker.py`).
- `tests/test_region_core_exe.py::test_main_flow_and_strict_replay` runs `count_mask` through
  `gmir-core` in the full tree: `PROVED` at function level for the default and the total
  conclusion, and strict replay accepts both.

## What the script does

1. It copies the tracked files to a new directory.
2. It computes the modules that the main flow needs (the worker, the names that the rendered Lean
   uses, and the constants that the renderer reaches).
3. It deletes `AMDGCN.lean`, `Main.lean`, the `AMDGCN` library and the `gmir` executable from
   `lakefile.toml`, and each GMIR module outside the closure (its import line in `GMIR.lean` too).
   No other source line changes.
4. It runs `lake build`, then `gmir-core diff` and `gmir-core replay --strict` on three inputs.

## Measured (one run)

- Removed: `AMDGCN` and 29 of the GMIR modules. 12 are target modules (AArch64, AMDGPUState,
  InlineAsm, Legalizer, Med3, Mips, Policies, PtrMask, ScalableInsert, Selection, WaveExit, X86).
  17 are experiments.
- `lake build` of the copy: exit 0, 36.7 s.
- `count_mask`, default conclusion: `PROVED`, scope `Function`; strict replay `ACCEPTED`.
- `count_mask --total`: `PROVED`, scope `Function`; strict replay `ACCEPTED`.
- `count_mask_bad_backedge`: `REFUTED` at function level by the kernel; strict replay `ACCEPTED`.
- Script exit code: 0.

## Limits

- Only these three inputs ran in the copy. The other fixtures and the `offline` and `pass`
  commands did not.
- 22 of the removed modules are named by proof templates that some DAGs use (`conditionalOnly` in
  the result file). A certificate that needs one fails its Lean check in the copy. This was not
  run.
- A DAG with an AMDGPU intrinsic is `unsupported` for `gmir-core`.

## Command

```
. ~/gmir/bin/env.sh
python3.13 region-core/scripts/no_hardware_build.py --work <new directory> --out <result.json>
```
