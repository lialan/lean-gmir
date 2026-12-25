# AMDGPU integer instructions before selection

The [gfx1250 opcode batch](../gfx1250/plan.md) uses the existing
[amdgpu-gmir-v1 extension](../phase211/semantic-extensions.md).
The single owner [amdgpu_gmir.py](../../integration/families/amdgpu_gmir.py)
imports the integer and byte declarations. Discovery checks uniqueness across
all families. None of these names enters the 283 generic opcodes, the generic
evaluator, or the machine and gmir-to-machine adapters. The independent
standalone rewrite reader keeps its existing MINMAX3 rules. The target
registry gives that reader no additional operations.

The extension also owns `G_AMDGPU_FMED3` and `G_AMDGPU_CLAMP`.
See [floating selection](../pre-isel/limitations-Dround.md) for the separate
mode checks and the `AMDGPUFloat.checked` application theorem.

## Intrinsic IDs

The [Pre-ISel intrinsic contract](../pre-isel/limitations-G.md) registers
`G_AMDGPU_INTRINSIC_WORKITEM_ID_X` and `G_AMDGPU_INTRINSIC_GROUPSTATICSIZE`
as checked reads of the workitem coordinate and machine function LDS
size, including supplied GMIR at the model pin. `G_AMDGPU_INTRINSIC_READFIRSTLANE` and
`G_AMDGPU_INTRINSIC_READLANE` preserve a convergence gap. These internal
keys require the exact MIR intrinsic opcode and ID in the first operand.
The importer rejects a bare key.

## Instruction shapes

The source pin is LLVM `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.
See `llvm/lib/Target/AMDGPU/SIInstructions.td` lines 4746–4759, 4854–4915,
4940–4951 and 5030–5041, and the producer locations below in that directory.
The table lists the forms under consideration, in operand and result order.
MachineVerifier checks LLVM legality separately. Some legal instructions
fall outside these shapes. The importer treats such inputs as unsupported.
Scalar iN and sN denote the same bits here. UBYTE also accepts an explicit
f32 result with an i32 input. Other explicit FP formats in this table,
flags, implicit reads or writes, memory annotations and extra operands have no rule.

| Names | Input LLTs → result LLTs | Producer and limit |
| --- | --- | --- |
| G_AMDGPU_FFBH_U32, G_AMDGPU_FFBL_B32 | s32 or s64 → s32 | AMDGPULegalizerInfo.cpp:4844. Checked scan. Zero gives 0xffffffff before the unsigned cap. |
| G_AMDGPU_SMIN3 | three equal s16 or s32 → same | AMDGPURegBankCombiner.cpp:530. Existing checked signed minimum. gfx1250 has hasMin3Max3_16. |
| G_AMDGPU_SMAX3, G_AMDGPU_UMIN3, G_AMDGPU_UMAX3 | three equal s16 or s32 → same | Same producer. Opaque. A match on bank and use count supplies no semantics. |
| G_AMDGPU_SMED3, G_AMDGPU_UMED3 | three equal s16 or s32 → same | AMDGPURegBankCombiner.cpp:210. Checked signed and unsigned medians. Bounds need no ordering for the operation itself. |
| G_AMDGPU_CVT_PK_I16_I32 | s32, s32 → <2 x s16> | AMDGPUPreLegalizerCombiner.cpp:164. Opaque. One LLVM vector result, independent of hardware EXEC lanes. |
| G_AMDGPU_S_MUL_U64_U32, G_AMDGPU_S_MUL_I64_I32 | s64, s64 → s64 | AMDGPUPostLegalizerCombiner.cpp:380 and AMDGPURegisterBankInfo.cpp:2599. Opaque. Both extension facts need proof from MIR. |
| G_AMDGPU_MAD_U64_U32 | s32, s32, s64 → s64, s1 | AMDGPULegalizerInfo.cpp:4679. Opaque. Keep both results including carry. Signed MAD is undeclared. |
| G_AMDGPU_CVT_F32_UBYTE0, G_AMDGPU_CVT_F32_UBYTE1, G_AMDGPU_CVT_F32_UBYTE2, G_AMDGPU_CVT_F32_UBYTE3 | s32 → s32 or i32 → f32 | Checked [byte conversions](amdgpu_ubyte.md). |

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

Bare diff supplies text and leaves compiler identity null. SMIN3, the two
medians, both scans and the four byte conversions permit supplied statements
at the model pin. This makes no assertion about which compiler produced
the text. Other declarations default to requiring compiler provenance.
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

## Bit scans

[AMDGPUScan.lean](../../GMIR/AMDGPUScan.lean) gives FFBH the number of
leading zero bits and FFBL the number of trailing zero bits for nonzero
operands. Both return the 32-bit all-ones sentinel at zero. Poison propagates
in both directions of the definedness test. SIInstructions.td:4745–4759
specifies the operations. AMDGPULegalizerInfo.cpp:4844–4864 emits the scan
and caps it with G_UMIN at the input width for ordinary CTLZ and CTTZ.
The s64 forms inspect both words. The 32 in the opcode names the result.

The supplied-text rule relies only on those pinned definitions. The original
opcode, scalar signature, target and stage are checked before expansion.
No flags, additional reads, implicit effects or memory are supported.
The expansion uses existing revision-stable G_CTLZ or G_CTTZ, G_ICMP eq
against an input-width zero and G_SELECT of 0xffffffff or the count. These
integer operations have no mode-dependent inputs. The pin and model digest
bind that interpretation even for bare diff. The four positive snapshots in
[cases.json](../gfx1250/cases.json) additionally bind the producing pass,
compiler and byte digests. Compiler-backed comparisons still require a
matching revision.

The count and comparison read the same chosen register. For every occurrence,
`scan_steps` proves the actual instruction list computes the scan and leaves
all locations except the result and two private temporaries unchanged.
The count uses s32 and the equality uses s1. The local proof rule first
rewrites the select to the raw scan, then applies `scan_cap` for the matching
width. The choice planner transfers the count symbolically by priority over
the input bits. The kernel checks the resulting plan. The same generic
expansion reaches function refutation and strict replay.

G_CTLZ_ZERO_POISON and G_CTTZ_ZERO_POISON allow a defined result for zero
in the new program. The converse fails on zero for both the raw and capped
scan. The three `zero_poison_*` theorems check these directions independently
of the importer's revision restrictions on the generic operations.

[ScanBridge.lean](../../tests/machine/ScanBridge.lean) compares all defined
inputs with the pinned lean-rj-arith primitive and the four lean-rj-isa
scalar mirrors. It checks the bit result only. Register mapping, LLVM import
and instruction attribution remain trusted. This adds no runtime dependency,
selected instruction, memory assumption or wave operation.
[CI checks](../../tests/test_amdgpu_scan.py) include a successor block that
uses the capped result, swapped scans, shared picks, a shared freeze, dead
and independent uses, overflow poison and resealed evidence. The
[stage record](../gfx1250/results-C.json) identifies the frozen pairs.

## Integer medians

SIInstructions.td:4868–4878 defines three inputs and a single result.
AMDGPURegBankCombiner.cpp:190–235 checks the destination VGPR bank,
the 16-bit capability and the order of constant bounds when it forms
a median. These are conditions for the combine. On gfx1250 Wave32 the
value of an existing scalar instruction depends only on its three operands
and the opcode's order. The pre-selection model has no implicit operands,
flags, memory effects or mode-dependent behavior. Bare diff interprets the
original instruction at the pin above using only the existing strict,
revision-stable integer min and max operations. The importer rejects
packed v2i16, mixed widths and incompatible profiles before a claim.

[AMDGPUMed3.lean](../../GMIR/AMDGPUMed3.lean) proves that the result reaches
each threshold exactly when two or more inputs do. The proof uses signed
integers for SMED3 and natural numbers for UMED3. It covers permutations,
ties, equal bounds, the sign bit, extrema and strict poison propagation.
The local proof folds the exact four operations into a median. It rewrites
either clamp nesting only after Lean proves the corresponding signed or
unsigned comparison on the MIR constants. No bound enters the contract.

`median_steps` checks the instruction list, destination and three private
temporaries. The two uses of each input in the min/max network share the
original instruction's choice, including when two operands name the same
undefined register. The trusted importer and choice ownership are the same
as for SMIN3. Projection and strict replay check the same application.
[Med3Bridge.lean](../../tests/machine/Med3Bridge.lean) checks all defined
word inputs against the lean-rj-isa lane functions. For halfwords it checks
the True16 descriptors and proves equality to the lean-rj-arith element
kernel they use with modifiers disabled. These are checks of arithmetic
only. The [stage record](../gfx1250/results-Med3.json) gives both pins.

[CI](../../tests/test_gfx1250.py) checks E1–E4 against the frozen snapshots
and preserves `no observable output` for the original upstream functions
without a recognized return. The observable versions use the same live-out
on both sides. [Additional regressions](../../tests/test_amdgpu_med3.py)
cover the other clamp nesting across a block edge, exchanges, reversed
unsigned bounds, poison, independent and repeated choices, dead results,
freeze and changes to the recipe or resealed graph.
