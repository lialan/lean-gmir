# Generic MIR conformance audit, December 2026

The audit found a case where lean-gmir reported `SLICE_PROVED` without
establishing that two volatile loads used the same addresses across traces.
The defect arose when the slicer translated MIR into a proof obligation.
Lean checked the resulting statement, which had already lost the distinction
between two independent definitions.

This report covers [lean-gmir at 7614052][revision] and the
[283 generic opcodes](../../integration/opcodes.txt) in LLVM
[37a1706d0][llvm]. The [per-opcode matrix](generic-mir-2026-12.tsv)
records the expected effect, checks performed and remaining limits for each
opcode. Of the 283 opcodes, 105 have only rejection tests.

## Volatile loads through G_ANYEXT

[LLVM leaves the high bits of `G_ANYEXT` unspecified][anyext]. In the
[regression test](../../tests/test_slices.py), the source extends an
`i32` zero to `i64`, shifts right by 63 and adds the result to a base
pointer. Two volatile byte loads use that address. The replacement repeats
the extension and address calculation for the second load. Both MIR files
passed MachineVerifier.

Suppose the base points to two accessible bytes and each definition makes
one stable choice of high bits. The source can read offsets `(0, 0)` or
`(1, 1)`. The replacement can also read `(0, 1)` or `(1, 0)`. This example
illustrates the missing equality premise under that choice model. It leaves
open how LLVM treats repeated uses of one unspecified value in general.

The old slicer assigned both extensions the same identity. The proof
compared only the zero-extended result of the second load and replay
succeeded. The [fix][projection] gives each definition a distinct identity
during address comparison. The checker now returns `UNSUPPORTED` for this
pair. This conservative rule can also reject addresses whose high bits a
later mask discards. Replacing both extensions with `G_ZEXT` fixes those
bits at zero, and the proof and replay still succeed.

## Other findings

The [projection fix][projection] also rejects five classes of malformed
input before proof construction.

| Input | What changed |
| --- | --- |
| `G_PHI` after an ordinary instruction or physical return `COPY` | Check that PHIs form a leading group before flattening the control flow. |
| Return `COPY` using a later virtual definition in the same block | Check the original instruction order before moving outputs to the exit. |
| Wrong index width for `G_EXTRACT_VECTOR_ELT` or `G_INSERT_VECTOR_ELT` | Check for 64 bits on AArch64 and 32 bits on AMDGPU before projection. |
| Two memory operands on `G_LOAD`, `G_SEXTLOAD`, `G_ZEXTLOAD` or `G_STORE` | Require exactly one memory operand, even if both descriptions match. |
| `G_INTRINSIC` for `llvm.amdgcn.readfirstlane` | Require `G_INTRINSIC_CONVERGENT` even when the input is uniform across active lanes. |

The audit also rechecked three related fixes.

- The [type checker][types] validates repeated register types,
  `G_BITCAST`, `COPY` and subvector bounds before erasing type information.
- The [layout check][layout] restricts this projection to integral
  address-space-zero pointers with 64-bit addresses and indices. For example, converting
  `2^32` to a 32-bit pointer and back yields zero, so replacing this
  round trip with the original integer would be incorrect.
- The [fold evaluator][fold] checks integer insertion and assertion
  boundaries and separates the generic NaN rule from the pinned fold.

### When LLVM and the generic rule disagree

For `G_FMINNUM` and `G_FMAXNUM`, [the generic rule][minmax] chooses the
number when the other operand is a signaling NaN. The pinned LLVM fold
returns a quiet NaN. This affected **66 of 588 samples per opcode**.
[The evaluator](../../GMIR/FoldRequest.lean) uses `evalFold` for generic
semantics and `evalPinnedFold` for compiler comparisons. The
[Lean checks](../../tests/Trust.lean) cover the generic single-NaN rule
in both operand orders.

All 150,123 recorded compiler observations matched the pinned comparison
path, including cases with no fold and floating-point status observations.
A separate check paired all 2,046 binary16 NaNs with six numbers in both
orders for the two ordinary operations and their `_IEEE` variants. All
98,208 cases passed. Each count measures observations. A single proof can cover many inputs.

## Reading the matrix

Each row has one scope. The first three groups cover 129 distinct opcodes.

| Scope | Opcodes | Evidence |
| --- | ---: | --- |
| `both` | 80 | Scalar expression probes and compiler samples |
| `DAG` | 9 | Scalar expression probes only |
| `fold` | 40 | Compiler samples only |
| `restricted` | 45 | Selected patterns or boundaries, including vectors, memory and control flow |
| `offline` | 4 | Fixed-point multiplication models with floor rounding |
| `rejected` | 105 | Rejection probes only |

The expected effect summarizes the property examined. `N` denotes element
width. The operand columns come from TableGen. The line numbers refer to
[GenericOpcodes.td][td], [TargetOpcodes.def][def],
[GenericOpcode.md][spec], [MachineVerifier.cpp][verifier] and, where
indicated, the [LangRef][langref] at the LLVM pin. A blank documentation
or verifier cell means the search found no matching heading, list entry
or explicit case. Shared checks may still apply.

### Input acceptance

For each opcode, the audit constructed one MIR file and ran
`llc -run-pass=none -verify-machineinstrs` for the listed target. All 283
passed. The matrix includes the instruction from each file. The audit adapted
the surrounding code for each reader. The typed rewrite reader admitted
110 examples and the trace parser admitted 115, with 97 in common.
Parsing alone does not guarantee that projection or proof will succeed.

Changing one register type at a time produced 1,669 variants across 274
opcodes. Here the projection path included a subsequent rewrite read.

| MachineVerifier | Direct reader | Projection and reader | Variants |
| --- | --- | --- | ---: |
| Rejected | Rejected | Rejected | 1,232 |
| Accepted | Rejected | Rejected | 293 |
| Accepted | Accepted | Rejected | 34 |
| Accepted | Rejected | Accepted | 4 |
| Accepted | Accepted | Accepted | 106 |

For the 109 `offline` and `rejected` rows, self-rewrites returned
`INVALID_INPUT` in 84 cases and `UNSUPPORTED` in 25. Each opcode also
had three rejected trace comparisons covering insertion, removal and a
live result or effect. These probes test the checked input forms only.
A rejection gives no evidence about the opcode's value semantics.

## Recheck selected findings

The audit ran 152 distinct targeted regression tests on the combined
changes. To rerun eight focused tests, follow the
[installation instructions](../install.md) using [the audited revision][revision],
then run the following commands from the repository root.

```sh
lake build
lake env lean tests/Trust.lean
python3 -S -m unittest -v \
  tests.test_slices.Slices.test_anyext_address \
  tests.test_slices.Slices.test_multiple_memory_operands \
  tests.test_slices.Slices.test_vector_index_width \
  tests.test_ir.Translation.test_vector_index_width \
  tests.test_cfg.ControlFlow.test_reject \
  tests.test_cfg.ControlFlow.test_return_copy_order \
  tests.test_cli.Commands.test_readfirstlane_convergence \
  tests.test_opcheck.FoldSamples.test_minmax_single_nan
```

The [compiler experiment instructions](../reference.md#reproduce-the-compiler-experiments)
cover the LLVM sample checks. The matrix is a snapshot. The one-off
generators, complete MIR files and raw logs are outside this report.
The commands above do not regenerate the matrix.

The audit leaves open general aliasing and atomic behavior, branch
undefined behavior and divergence, arbitrary target profiles, dynamic
floating-point environments and all NaN payload choices. It also leaves
LLVM rewrite matching and generated machine code outside its scope.

[revision]: https://github.com/lialan/lean-gmir/tree/7614052deb8cb9c9ed211fbf33771fb4b88632be
[projection]: https://github.com/lialan/lean-gmir/commit/cf08975ed971e2fd3fe9bec8d4231c818b0de1dd
[types]: https://github.com/lialan/lean-gmir/commit/de74bf8bc6a348d0c58fa99cd4278f54267889a5
[layout]: https://github.com/lialan/lean-gmir/commit/af4712c1ce9309c1b4443a25199682e519ac3418
[fold]: https://github.com/lialan/lean-gmir/commit/fb9be4398ab5d31652e7a364239f5c8574aeed8b
[llvm]: https://github.com/llvm/llvm-project/tree/37a1706d0eac1774701a0a44d9fb4fa542f56fde
[td]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/include/llvm/Target/GenericOpcodes.td
[def]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/include/llvm/Support/TargetOpcodes.def
[spec]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/docs/GlobalISel/GenericOpcode.md
[anyext]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/docs/GlobalISel/GenericOpcode.md#L80-L86
[minmax]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/docs/GlobalISel/GenericOpcode.md#L557-L574
[verifier]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/lib/CodeGen/MachineVerifier.cpp
[langref]: https://github.com/llvm/llvm-project/blob/37a1706d0eac1774701a0a44d9fb4fa542f56fde/llvm/docs/LangRef.md
