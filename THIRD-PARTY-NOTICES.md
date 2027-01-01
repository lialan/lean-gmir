# Third-party notices

The license of this project is the [MIT license](LICENSE). The last
section names content from rocjitsu. The content in the other tables is copied
or derived from the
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
| `tests/gfx1250/upstream/` | Copies of the tests with the same names in `GlobalISel` |
| `tests/gfx1250/adaptations.patch`, `tests/gfx1250/inputs/` | Functions of the tests in `tests/gfx1250/upstream/`, with changes, and variants of these functions. The directory also has inputs that this project wrote |
| `tests/gfx1250/snapshots.tar.xz` | Compiler output for the files in `tests/gfx1250/upstream/` and `tests/gfx1250/inputs/` |
| `tests/data/float-workload.json.xz` | Compiler output for the 81 tests in `GlobalISel` that are also in `tests/gmir/fixtures/corpus5.tar.xz`, with run data that this project wrote |
| `tests/data/pass-captures.json.xz` | The text of 686 tests in `GlobalISel`, and compiler output for them |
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
| `tests/ShuffleFreeze.lean` | Theorem statements that a retired program translated from the output of `GlobalISel/legalize-shuffle-vector.s16.mir` |
| `tests/bit_cases.py` | The `llvm_*` pairs, from the `legalize-*.mir` tests in `GlobalISel` |
| `tests/division_cases.py` | The `REAL` pairs, from `combine-urem-pow-2.mir` and `combine-intdiv.mir` in `GlobalISel` |
| `tests/field_cases.py` | One function of `GlobalISel/legalize-insert.mir` |
| `tests/historical_cases.py` | Functions of `postlegalizercombiner-and.mir` and `combine-sext-inreg.mir` in `GlobalISel` |
| `tests/shift_cases.py` | Three functions of `GlobalISel/combine-simplify-demanded-bits.mir` |
| `tests/test_multi_result.py` | The `real_*` pairs, from `GlobalISel/postlegalizer-combiner-carry-into-uadde-usube.mir` |

Some data files also quote LLVM. `tests/data/float-forms.json` quotes single lines of LLVM source files and tests. The
lists `mir-infra/tests/mir-*.txt` give
the paths, function names and `RUN` lines of LLVM tests. The LLVM license applies
to the quoted text.

## rocjitsu arithmetic models

These parts follow definitions of `lean-rj-arith`, at the commit
`30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`. This project wrote them with its own number format and its own operations.
`GMIR/DeviceReciprocal.lean` is different: its tables and definitions are a copy.

| Path | Derived from |
| --- | --- |
| `GMIR/FPFused.lean`, `FPFormat.divFmas` | `divisionFmas` in `RjArith/Amdgpu/Fp/Div.lean` |
| `GMIR/DeviceReciprocal.lean`, the definitions `rcpF32Bits`, `rcpNormalizedBits`, `rcpPolynomial`, `correctBucketed`, `lowerBound`, `roundEven` and the three tables | the same names in `RjArith/Amdgpu/Math/Models.lean` and `RjArith/Amdgpu/Math/Tables.lean` |
| `mir-infra/gmir/Expand.cpp`, the functions `divisionScale`, `divisionSum` and `divisionFixup` | `divisionScale`, `divisionFmas` and `fixupValue` in `RjArith/Amdgpu/Fp/Div.lean` |
| `mir-infra/gmir/Expand.cpp`, the function `legacyProduct` | `legacyMulValue` in `RjArith/Amdgpu/Fp/Legacy.lean` |
| `mir-infra/gmir/Expand.cpp`, the function `fraction` | `looseValue` in `RjArith/Amdgpu/Math/Unary.lean` and `fract` in `RjArith/Amdgpu/Fp/Fp64.lean` |

That library is under the MIT license. It contains material from the rocjitsu arithmetic library, which is part of
ROCm/rocm-systems, under the same license:

```text
Copyright (c) 2026 The lean-rj-arith authors
Copyright (c) 2025-2026 Advanced Micro Devices, Inc.

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
```
