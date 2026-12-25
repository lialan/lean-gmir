# AMDGPU integer instructions before selection

The [gfx1250 opcode batch](../gfx1250/plan.md) uses the existing
[amdgpu-gmir-v1 extension](../phase211/semantic-extensions.md).
The single owner [amdgpu_gmir.py](../../integration/families/amdgpu_gmir.py)
imports the integer and byte declarations. Discovery checks uniqueness across
all families. None of these names enters the 283 generic opcodes, the generic
evaluator, or the machine and gmir-to-machine adapters. The independent
standalone rewrite reader keeps its existing MINMAX3 rules. The target
registry gives that reader no additional operations.

## Instruction shapes

The source pin is LLVM `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.
See `llvm/lib/Target/AMDGPU/SIInstructions.td` lines 4746–4759, 4854–4915,
4940–4951 and 5030–5041, and the producer locations below in that directory.
The table lists the forms under consideration, in operand and result order.
MachineVerifier checks LLVM legality separately. Some legal instructions
fall outside these shapes. The importer treats such inputs as unsupported.
Scalar iN and sN denote the same bits here. Explicit FP formats, flags,
implicit reads or writes, memory annotations and extra operands have no rule.

| Names | Input LLTs → result LLTs | Producer and limit |
| --- | --- | --- |
| G_AMDGPU_FFBH_U32, G_AMDGPU_FFBL_B32 | s32 or s64 → s32 | AMDGPULegalizerInfo.cpp:4844. Opaque, including zero. No count or cap rewrite. |
| G_AMDGPU_SMIN3 | three equal s16 or s32 → same | AMDGPURegBankCombiner.cpp:530. Existing checked signed minimum. gfx1250 has hasMin3Max3_16. |
| G_AMDGPU_SMAX3, G_AMDGPU_UMIN3, G_AMDGPU_UMAX3 | three equal s16 or s32 → same | Same producer. Opaque. A match on bank and use count supplies no semantics. |
| G_AMDGPU_SMED3, G_AMDGPU_UMED3 | three equal s16 or s32 → same | AMDGPURegBankCombiner.cpp:210. Opaque. No assumption about the order of bounds. |
| G_AMDGPU_CVT_PK_I16_I32 | s32, s32 → <2 x s16> | AMDGPUPreLegalizerCombiner.cpp:164. Opaque. One LLVM vector result, independent of hardware EXEC lanes. |
| G_AMDGPU_S_MUL_U64_U32, G_AMDGPU_S_MUL_I64_I32 | s64, s64 → s64 | AMDGPUPostLegalizerCombiner.cpp:380 and AMDGPURegisterBankInfo.cpp:2599. Opaque. Both extension facts need proof from MIR. |
| G_AMDGPU_MAD_U64_U32 | s32, s32, s64 → s64, s1 | AMDGPULegalizerInfo.cpp:4679. Opaque. Keep both results including carry. Signed MAD is undeclared. |
| G_AMDGPU_CVT_F32_UBYTE0, G_AMDGPU_CVT_F32_UBYTE1, G_AMDGPU_CVT_F32_UBYTE2, G_AMDGPU_CVT_F32_UBYTE3 | s32 → s32 | [Byte conversions](amdgpu_ubyte.md). Opaque. |

`TargetOperation.accepts` checks the shape before vector lowering.
A missing Lean value leaves an opaque instruction with a blocking effect.
No bits, poison rule, choice or dead-code rule are supplied for it.
`region_graph.derived` checks ownership and retains the blocker even through
family hooks. An unknown name retains its original gap or memory event.
A target mismatch on an opaque instruction stays in its effects. Identical
snapshots on the same machine can still report `NO_GMIR_CHANGE` without a
function claim. A mismatch on an executable model stops projection.
A declared value still needs the checked application described below.

## Scope and evidence

`region_replay.project` and `region_graph.resolve_extensions` inspect original
MIR on both generation and strict replay. The profile must name amdgcn,
gfx1250 and explicit Wave32, with consistent features, all five stage flags,
SSA before selection, no failed selection, verification failure or NoVRegs,
and the required capabilities. Register bank selection requires legalization.
The claim is sequential in one execution context with at most one wave.
These operations access no memory. An unrelated effect remains in the graph.

`region_capture.compiler_identity` hashes llc and reads its LLVM version line.
When present, the resolved bin/llc build's include/llvm/Support/VCSRevision.h
provides a separate LLVM_REVISION and header digest. The operator is trusted
to supply a coherent build tree and authentic capture. An arbitrary digest
cannot authenticate a compiler. Replay checks the recorded compiler against
the model pin and pairing build digest when present. Missing provenance for a
compiler capture, conflicting revisions, target overrides and untrusted
captures block expansion. The original profile and the expansion binding
include the identity. The generic revision policy still uses only the commit
advertised by llc.

Bare diff supplies text and leaves compiler identity null. Only the existing
Phase 2.11 SMIN3 interpretation permits this, as a statement at the model
pin with no assertion about which compiler produced the text. New declarations
default to requiring compiler provenance for any future interpretation.
The [v3 contract](../phase211/checked-expansion.md) records the installed
and required models separately. Its model digest covers all declarations.

## Existing signed minimum

The [Lean model](../../GMIR/AMDGPUGMIR.lean) reuses G_SMIN twice.
`smin3_signed` checks signed integer order independently, `smin3_poison`
covers each poison input, and `smin3_steps` proves the exact opcode,
destination, original operand slots and fresh temporary. `_expansion.checked`
checks that application before the planner and again at replay. The graph,
local obligations and function counterexamples use the same expansion.
The MIR reader, target description, register mapping and attribution of
derived instructions to their original owner remain trusted.

Ordinary physical inputs are shared defined values under gmir-entry-v2.
`region_choice.ChoiceProgram.uses` keys each pick by original instruction
and undefined register. Two reads of one register across steps share it.
Separate instructions and distinct registers have independent choices.
A freeze result stays shared. Explicit undef operands on these target
instructions are refused. The [existing production checks](../../tests/test_smin3_expansion.py)
exercise proofs, refutations and strict replay. The [integer tests](../../tests/test_amdgpu_integer.py)
also inspect two independent registers, a dead result and capture tampering.
