# Pre-ISel verification of gfx1250 target operations

Stage C starts at `d94d38b64e4772d14f96950e543afc2d7e8399ce`.
[Required counts](results-C.json) describe obligations. Measurements,
production tests and independent strict replay are **CI pending**.

## Section 6 audit

Each ID below has a P proof, R refutation and B refusal obligation in the
[frozen ledger](../gfx1250/cases.json). Opcode names omit `G_AMDGPU_`.
The last column gives the actual pass captures that must prove the change.

| ID | Opcode and LLT | R change | B boundary | Real positive |
| --- | --- | --- | --- | --- |
| C1 | FFBH_U32 s32 → s32 | Drop UMIN | Target | C1-P |
| C2 | FFBH_U32 s64 → s32 | Cap at 32 | Output width | C2-P |
| C3 | FFBL_B32 s32 → s32 | Signed cap | Implicit operand | C3-P |
| C4 | FFBL_B32 s64 → s32 | Truncate input | Input vector | C4-P |
| D0 | CVT_F32_UBYTE0 s32 → s32 | Select byte 1 | Implicit operand | D0-P |
| D1 | CVT_F32_UBYTE1 s32 → s32 | Select byte 0 | Width | shift1-P |
| D2 | CVT_F32_UBYTE2 s32 → s32 | Select byte 3 | Vector | shift2-P |
| D3 | CVT_F32_UBYTE3 s32 → s32 | Select byte 2 | Flag | D3-P, shift3-P |
| E1 | SMED3 i16 | Unsigned order | Vector | E1-P |
| E2 | SMED3 i32 | Change upper bound | Implicit operand | E2-P |
| E3 | UMED3 i16 | Signed order | Mixed widths | E3-P |
| E4 | UMED3 i32 | Reverse clamp bounds | Target | E4-P |

At LLVM `37a1706d0eac1774701a0a44d9fb4fa542f56fde`, see
`llvm/lib/Target/AMDGPU/` and the following sources.

* `AMDGPULegalizerInfo.cpp:4844` caps the scan with unsigned 32 or 64.
  [Scan](../../GMIR/AMDGPUScan.lean) proves the all-ones zero branch,
  nonzero count, cap and one-way zero-poison refinement separately.
* `AMDGPUPostLegalizerCombiner.cpp:218–257,281–324` preserves the destination
  on conversion and shift folding. D1-P and D2-P are directed comparisons.
  D1-fold and D2-fold remain BLOCKED for the requested folds. The pass forms
  G_UBFX and UBYTE0. The three shift companions fold 8, 16 or 24 bits into
  the selector. D0-P and D3-P start from G_UITOFP.
* `AMDGPURegBankCombiner.cpp:190–235` matches ordered bounds with VGPR
  constraints. [Median](../../GMIR/AMDGPUMed3.lean) proves both clamp
  nestings under the corresponding signed or unsigned order and proves
  permutations, repeated operands, extreme values and poison separately.
  No ordering premise enters the function contract.

The postlegalizer capture of `affine_u8` uses an i32 source and f32 result.
The [family](../families/amdgpu_ubyte.md) now admits that explicit signature
for each selector. The importer checks the original LLTs and keeps the
unresolved effect until the expanded instructions pass the existing
[`ubyte_steps` check](../../GMIR/AMDGPUUByte.lean). The result bits are
exact for all unsigned bytes including positive zero. FP inputs, other FP
destinations and unsupported flags remain refused. No type is inferred from
a later conversion. The full kernel also has memory and floating-point
operations. Its result remains in the primary benchmark under the original
sequential contract with no other agent interfering with memory.

The original [extension](../../integration/families/amdgpu_gmir.py) requires
amdgcn gfx1250, explicit Wave32, SSA GMIR before selection and the pinned
model. The 12 combinations have target rejection controls in
`test_amdgpu_integer`. The [isolated bridges](../../tests/machine/isa.py)
reuse ScanBridge, UByteBridge and Med3Bridge at Lean 4.37.0 with lean-rj-isa
`df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5` and lean-rj-arith
`30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`. These check value semantics.
MIR import and the LLVM pass implementation remain outside the Lean proof.
There is no new arithmetic primitive, search strategy or package dependency.

## CI evidence

Follow the [Stage A commands](baseline.md#capture) with the same frozen
inputs. The matrix also regenerates both bodies of each real positive with
the pinned llc and MachineVerifier in `test_gfx1250`. The benchmark reader
checks each endpoint's dependency, live-in, observation and function
proposition under ComparisonContract/v3. A B result requires a successful
diff with a function-table UNSUPPORTED and the expected diagnostic.
A process rejection or a local result cannot satisfy it.

The [collector](benchmark.py) writes `summary.json` and `functions.jsonl`
before reporting a missing duty. Inspect the downloaded table with

```sh
jq '.packageC, .populations["opcode-cases"], .populations["opcode-companions"]' summary.json
jq -r 'select((.population == "opcode-cases" and (.origin | test("^[CDE]"))) or
  (.population == "opcode-companions" and (.origin | startswith("shift")))) |
  [.id,.verdict,.scope,.firstBlocker,.replay,.evidence] | @tsv' functions.jsonl
```

The 36 cases and three companions keep their original populations. The two
target mismatch rows stay noncomparable. No refusal earns decision credit.
No upstream row, missed fold or later addendum operation changes the core
counts. The stage preserves all 6,243 rows and all unfiltered denominators.
