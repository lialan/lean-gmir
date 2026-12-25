# AMDGPU byte conversions before selection

The [shared extension](amdgpu_integer.md) owns all four declarations from
`_amdgpu_ubyte.py`. At LLVM `37a1706d0eac1774701a0a44d9fb4fa542f56fde`,
see `llvm/lib/Target/AMDGPU/SIInstructions.td` and
`AMDGPUPostLegalizerCombiner.cpp:281`. The printed forms in the
[frozen cases](../gfx1250/cases.json) take one s32 register and produce
one s32 register for the binary32 payload.

| Opcode | Source bits |
| --- | --- |
| G_AMDGPU_CVT_F32_UBYTE0 | 7–0 |
| G_AMDGPU_CVT_F32_UBYTE1 | 15–8 |
| G_AMDGPU_CVT_F32_UBYTE2 | 23–16 |
| G_AMDGPU_CVT_F32_UBYTE3 | 31–24 |

The name selects the byte. No immediate or other selector is registered.
The common target, stage, compiler, LLT and effect checks apply before
projection. A vector or wider scalar, an extra implicit operand and nnan
are outside the model. All four operations remain opaque, including on
poison and undefined operands. There is no conversion to G_UITOFP or
choice-consuming expansion in this stage. A second use of a future
expansion's input would have to share the original read.

[Byte boundary tests](../../tests/test_amdgpu_ubyte.py) read the frozen
D0–D3 outputs and check the refusal in diff and strict replay. UBYTE4
is a separate reader control. LLVM rejects that spelling before verification.
