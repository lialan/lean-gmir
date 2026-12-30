# Third-party notices

The license of this project is the [MIT license](LICENSE). The content in the
tables below is copied or derived from the
[LLVM Project](https://github.com/llvm/llvm-project). It stays under the Apache
License v2.0 with LLVM Exceptions
(`SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception`).
[LICENSE-LLVM.txt](LICENSE-LLVM.txt) has the complete text.

If a table lists a directory, the entry applies to each file in it that has
LLVM content. The README, provenance and digest files that this project wrote
are under the MIT license. In the tables, `GlobalISel` is
`llvm/test/CodeGen/AMDGPU/GlobalISel` in the LLVM repository.

## LLVM source code

| Path | Derived from |
| --- | --- |
| `mir-infra/llvm/hooks.patch` | A patch of five LLVM files. It contains lines of these files: `llvm/lib/CodeGen/MachineFunctionPass.cpp`, `llvm/lib/CodeGen/MIRParser/MIRParser.cpp`, `llvm/lib/CodeGen/MIRParser/MIParser.cpp`, `llvm/tools/llc/lib/llcdriver.cpp` and `llvm/tools/llc/lib/NewPMDriver.cpp` |
| `tests/gmir/fixtures/pr-253730/253730.diff` | LLVM pull request 253730. It contains lines of `AArch64InstructionSelector.cpp` and of two LLVM tests |

The build applies `hooks.patch` to a copy of the LLVM source. The other files in
`mir-infra/llvm` are work of this project. They use LLVM headers and are under
the MIT license.

## LLVM tests and compiler output for LLVM tests

`llc` made the `before.mir`, `after.mir` and log files from the named tests.
These files contain the functions of the tests.

| Path | Derived from |
| --- | --- |
| `docs/gfx1250/upstream/` | Copies of the tests with the same names in `GlobalISel` |
| `docs/gfx1250/adaptations.patch`, `docs/gfx1250/inputs/` | Functions of the tests in `docs/gfx1250/upstream/`, with changes, and variants of these functions. The directory also has inputs that this project wrote |
| `docs/gfx1250/snapshots.tar.xz` | Compiler output for the files in `docs/gfx1250/upstream/` and `docs/gfx1250/inputs/` |
| `docs/phase29/workload.json.xz` | Compiler output for the 81 tests in `GlobalISel` that are also in `tests/gmir/fixtures/corpus5.tar.xz`, with run data that this project wrote |
| `docs/pre-isel/captures.json.xz` | The text of 686 tests in `GlobalISel`, and compiler output for them |
| `docs/pre-isel/functions.json.xz` | The instructions of functions in the compiler output for these tests |
| `examples/scalable-gep.mir` | Compiler output for `irtranslator-scalable-vector-gep.ll`, a test in LLVM pull request 249683 |
| `tests/codegen/postlegalizer-combiner-buildvector-identities.mir` | The test with the same name in `GlobalISel` |
| `tests/gmir/fixtures/24.0.0git/combine-binop/` | `GlobalISel/combine-binop-s64-with-s32-mask.mir` |
| `tests/gmir/fixtures/24.0.0git/legalizer-carry/` | `GlobalISel/legalize-add.mir` |
| `tests/gmir/fixtures/corpus5.tar.xz` | Compiler output for 81 tests in `GlobalISel`. Each directory in the archive has the name of its test |
| `tests/gmir/fixtures/historical-loads/` | `postlegalizercombiner-and.mir` and `combine-sext-inreg.mir` in `GlobalISel` |
| `tests/gmir/fixtures/legalizer/` | Functions of the tests with the same names in `GlobalISel` |
| `tests/gmir/fixtures/memory/` | The tests in `GlobalISel` with the names of the directories. `packing/real.before.mir` and `packing/real.after.mir` are from `GlobalISel/legalize-store.mir`. The two `packing/controls` files are work of this project |
| `tests/gmir/fixtures/memory-only-kernel/` | `GlobalISel/prelegalizer-combiner-shuffle.mir` |
| `tests/gmir/fixtures/pr-241191/` | `GlobalISel/combine-shift-of-shifted-logic-shlsat.mir` |
| `tests/gmir/fixtures/pr-253730/` | `select-frint-nofp16.mir` and `select-unmerge.mir` in `llvm/test/CodeGen/AArch64/GlobalISel` |
| `tests/gmir/fixtures/zextload-from-and/` | `GlobalISel/postlegalizer-combiner-zextload-from-and.mir` |
| `tests/mir/banks/` | Compiler output for LLVM tests in pull requests 254663, 254837 and 254867 |

## Parts of LLVM tests in files of this project

In these files, only the named parts are under the LLVM license. The other parts
are under the MIT license.

| Path | Part from LLVM |
| --- | --- |
| `mir-infra/tests/test_native.py` | Two inputs, reduced from `legalize-sextload-global.mir` and `regbankselect-smin.mir` in `GlobalISel` |
| `tests/ShuffleFreeze.lean` | Theorem statements that `docs/audits/shuffle_freeze.py` translated from the output of `GlobalISel/legalize-shuffle-vector.s16.mir` |
| `tests/bit_cases.py` | The `llvm_*` pairs, from the `legalize-*.mir` tests in `GlobalISel` |
| `tests/division_cases.py` | The `REAL` pairs, from `combine-urem-pow-2.mir` and `combine-intdiv.mir` in `GlobalISel` |
| `tests/field_cases.py` | One function of `GlobalISel/legalize-insert.mir` |
| `tests/historical_cases.py` | Functions of `postlegalizercombiner-and.mir` and `combine-sext-inreg.mir` in `GlobalISel` |
| `tests/shift_cases.py` | Three functions of `GlobalISel/combine-simplify-demanded-bits.mir` |
| `tests/test_multi_result.py` | The `real_*` pairs, from `GlobalISel/postlegalizer-combiner-carry-into-uadde-usube.mir` |
| `tests/test_pr_embedded.py` | The `OWNERS` table: reduced LLVM IR of tests in `llvm/test/CodeGen` |
| `tests/test_pr_check_routes.py`, `tests/test_pr_diagnostics.py`, `tests/test_pr_partial.py`, `tests/test_pr_stages.py` | The tables of `RUN` and `CHECK` lines of tests in `llvm/test/CodeGen` |
| `tests/pr_ir_prefixes.tsv`, `tests/pr_replay_profiles.tsv` | `RUN` and `CHECK` lines of tests in `llvm/test/CodeGen` |

Some data files also quote LLVM. `docs/phase26/coverage.json` and
`docs/phase29/forms.json` quote single lines of LLVM source files and tests. The
lists `mir-infra/tests/mir-*.txt` and result tables in `docs/` and `results/` give
the paths, function names and `RUN` lines of LLVM tests. The LLVM license applies
to the quoted text.
