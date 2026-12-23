# Real integer Legalizer capture

The four files are one run of the AMDGPU Legalizer on 25 integer functions. The compiler wrote `before.mir`, `after.mir`
and `pass.log`. Nobody edited them. `SHA256SUMS` has their digests.

| Item | Value |
|---|---|
| Compiler | `llc` 24.0.0git with SHA-256 `2c404c906bbdee1b01d51bd47396cf2019fd771e545d40458796f68a8a1de53f`. [identity.json](../identity.json) has its complete identity and its source commit |
| Target | `amdgcn-amd-amdhsa`, `gfx1250` |
| Tool | `gmir pass input.mir --llc llc --run "llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -run-pass=legalizer %s"` |
| Date | 2026-12-22 |

The tool ran these commands. `FLAGS` is `-mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250`.

    llc FLAGS -run-pass=none -o - input.mir > before.mir
    llc FLAGS -run-pass=legalizer -o - input.mir > after.mir
    llc FLAGS -run-pass=legalizer -print-before=legalizer -print-after=legalizer -o /dev/null input.mir 2> pass.log

The paths in the `ModuleID` lines are the temporary paths of that run.

## Origin

The files are copies of an existing `gmir pass` output directory on this machine. The digests of `before.mir`, `after.mir`
and `pass.log` are the digests in the `capture.json` files of that run. These files also give the compiler and the
commands above. They have no digest of `input.mir`. The function names and the targets are those of
`tests/test_legalizer.py` in the Phase 2.6 tree, so a run of that test is the probable origin.

This is a run of the frozen compiler. It is not a run of the model pin (`HEADER["llvm"]` in integration/worker.py).

## Results

`RealLegalizer` in `tests/test_integer_flows.py` runs the capture through `gmir offline` and strict replay.

| Functions | Result |
|---|---|
| `add_i17`, `and_i8`, `select_i8`, `saddo`, `ssubo`, `umulo`, `smulo`, `insert_i32`, `unmerge_i8` | PROVED for the complete function. A mutant of each one with one change is REFUTED |
| `extract_i16` | PROVED for the complete function. It reads `$vgpr0_vgpr1` before it writes `$vgpr0` |
| `add_i64`, `sub_i64`, `and_i64`, `xor_i64`, `shl_i16`, `zext_i64`, `sext_i64` | The Legalizer does not change them |
| `add_i8`, `sub_i8`, `mul_i8`, `add_nuw_i8`, `shl_i8`, `lshr_i8`, `ashr_i8`, `freeze_i8` | No verdict, `nondeterministic-value`: the free bits of a `G_ANYEXT` or a `G_FREEZE` |

The capture has no chain of carries, because a 64-bit sum is legal on this target. For the chains, see
the capture [legalizer-carry](../legalizer-carry/README.md) and `sub_s96` in
[the recorded functions](../../legalizer/README.md).
