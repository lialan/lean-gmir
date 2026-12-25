# AMDGPU byte conversions before selection

The [shared extension](amdgpu_integer.md) owns the four declarations in
[`_amdgpu_ubyte.py`](../../integration/families/_amdgpu_ubyte.py).
At LLVM `37a1706d0eac1774701a0a44d9fb4fa542f56fde`,
`llvm/lib/Target/AMDGPU/SIInstructions.td` line 4854 gives a single
same-type register operand and result. The [frozen cases](../gfx1250/cases.json)
use s32 for both. The family accepts s32 or its i32 bit representation
on amdgcn gfx1250 Wave32 before selection. With extended LLTs the
postlegalizer combiner also keeps an f32 destination for an i32 source,
as in the [Pre-ISel capture](../pre-isel/limitations-C.md). The same
theorem checks its binary32 bits. FP inputs, other FP results, vectors,
wider scalars, flags, implicit operands and effects stay refused. Supplied text
is interpreted at that pin under the shared target and provenance checks.

| Opcode | Source bits |
| --- | --- |
| G_AMDGPU_CVT_F32_UBYTE0 | 7–0 |
| G_AMDGPU_CVT_F32_UBYTE1 | 15–8 |
| G_AMDGPU_CVT_F32_UBYTE2 | 23–16 |
| G_AMDGPU_CVT_F32_UBYTE3 | 31–24 |

## Checked interpretation

For selector `k` the [Lean model](../../GMIR/AMDGPUUByte.lean) selects
`(x >>> (8*k)) & 255` in register bit order and uses the existing
`fromInteger 32`. The result is the binary32 bit pattern. `byte_bound`
bounds the unsigned integer. For every integer in that range `exact_byte`
proves finiteness, a clear sign bit and equality to the integer in units
of 2^-149. `positive_zero` proves the all-zero encoding. `unselected`
quantifies over two arbitrary 32-bit words agreeing only on the selected
eight bits. Poison propagates even if the selected byte would be unused.

The production graph contains G_LSHR, G_AND and G_UITOFP. Generation and
strict replay instantiate `ubyte_steps` on each original instruction.
The obligation binds the opcode, widths, input, both literals, two fresh
temporaries and destination. It proves execution and preservation of other
locations. The original instruction owns all three steps. Only the shift
reads its input. Each independent use of an undefined register selects
once, and a G_FREEZE result remains shared. `anyext_byte` requires the
selected byte to be inside the retained bits. The local proof can discard
a masked choice only at a disjoint demand with a defined choice. Other
uses of the extended word keep their own obligations.

The same steps enter local proofs, function composition and symbolic
refutation. The proof strategy simplifies redundant shifts and masks
without changing the graph. Replay reconstructs the steps from original
MIR. Parsing, target description, register mapping and attribution remain
trusted. The claim is sequential with no memory access.

## Sources and checks

In `AMDGPUPostLegalizerCombiner.cpp` lines 218–257, known zero upper bits
allow an unsigned conversion to introduce UBYTE0. A subsequent G_FPTRUNC
retains its separate format and mode checks. An s16 result alone gives
`fp-format-unknown`. Lines 281–324 fold shifts into the selector.
D0-P and D3-P are captured conversions. The shift1-P through shift3-P
companions are captured folds. D1-P and D2-P are directed comparisons.
The original D1-fold and D2-fold misses remain BLOCKED because the pass
emitted G_UBFX and UBYTE0.

[UByteBridge.lean](../../tests/machine/UByteBridge.lean) checks every
byte encoding against lean-rj-arith `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`
in the Lean kernel. It checks the unmodified arithmetic kernel on active
lanes and the four VOP1 bindings in lean-rj-isa
`df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5`. These read-only checks use
Lean 4.37.0 outside the product dependency graph. Routing and scheduling
are outside the GMIR claim.

The [CI comparisons](../../tests/test_gfx1250.py) enforce D0–D3 P/R/B and
the real folds. [Family tests](../../tests/test_amdgpu_ubyte.py) cover
wrong sign extension, mask, shift direction, poison, choices, two blocks,
truncation formats, invalid expansion and resealed evidence. See the
[stage record](../gfx1250/results-Ubyte.json) for commands and CI status.
