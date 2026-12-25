# Pre-ISel verification G — AMDGPU intrinsic IDs

## Contract

The [target extension](../families/amdgpu_integer.md) resolves the pair
of MIR opcode and first intrinsic operand on the original instruction.
Only gfx1250 Wave32 SSA GMIR with the extension's checked target profile
can use the executable declarations. Both take zero data operands and
return one defined i32. They have no events. Flags, extra operands,
implicit effects, memory operands and mismatched types prevent expansion.
Other IDs retain their unknown effects. The comparison is sequential
`new_refines_old` in one context. A memory claim separately requires
`memory-interference:no-other-agent`. Reading an allocation size gives
no permission to access LDS.

At LLVM `37a1706d0eac1774701a0a44d9fb4fa542f56fde`, paths below are
relative to `llvm/`. See `include/llvm/IR/IntrinsicsAMDGPU.td` lines
19–34, 174–176, 213–218 and 2690–2698 and
`lib/Target/AMDGPU/SIISelLowering.cpp` lines 20680–20720.

* `G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.x)` reads this
  invocation's X coordinate in the workgroup. The declared range is
  [0, 1024). The model decodes the low ten bits of a shared entry word.
  It neither derives X from EXEC nor equates it with a hardware lane.
  `AMDGPUSubtarget.cpp` lines 149–183 and 272–278 and
  `AMDGPULegalizerInfo.cpp` lines 5205–5244 motivate the exclusions.
  Explicit launch bounds, shader conventions with smaller ranges,
  disabled X, unfamiliar preload mappings and simultaneous entry reads
  of possible ABI preloads (VGPR0 or VGPR31, including tuples) need a
  relation this model lacks.
  When the machine function supplies `argumentInfo`, the printed X
  descriptor must name VGPR0 or VGPR31 with mask 1023. The legalizer
  shifts and masks the preload (`AMDGPULegalizerInfo.cpp` lines 4964–4979).
* `G_INTRINSIC intrinsic(@llvm.amdgcn.groupstaticsize)` reads the static
  LDS byte count of the machine function. On AMDHSA and AMDPAL,
  `AMDGPUInstructionSelector.cpp` lines 1756–1777 materialize
  `MFI->getLDSSize()`. Other ABIs use a link symbol and stay refused.
  The importer reads `machineFunctionInfo.ldsSize` on both sides and
  requires equal counts. The YAML default is zero
  (`SIMachineFunctionInfo.h` lines 325–331 and
  `SIMachineFunctionInfo.cpp` lines 775–782). The accepted range is
  0 through 327680 bytes for gfx1250. See the pinned build's
  `include/llvm/TargetParser/AMDGPUTargetParserDef.inc` line 635.
  Explicit `amdgpu-lds-size`, address space 3 in the embedded IR and
  extra dynamic alignment require additional layout reasoning and stay
  refused. See `AMDGPUMachineFunctionInfo.cpp` lines 67–77 and 88–145.

In ComparisonContract/v3 only X introduces a shared defined adapter
input, `$context.llvm.amdgcn.workitem.id.x`. MIR register syntax cannot
spell it. A witness records the encoding word. Decode its low ten bits
to obtain the coordinate. [Lean](../../GMIR/AMDGPUIntrinsics.lean)
proves that every coordinate is representable and that the accepted byte
count fits exactly in i32. The trusted MIR importer supplies the count
to the expansion theorem. The resulting program contains the literal
and a COPY, so a counterexample cannot choose a different allocation.
The X theorem checks the ID-derived location, COPY and mask. Both
theorems check the actual result and preservation of unrelated registers.
Strict replay reconstructs each application from the snapshots. Neither
intrinsic consumes an undefined register. The repeated-register controls
exercise their users.

## Blocked cross-lane reads

Both `G_INTRINSIC_CONVERGENT` IDs require the
[single-wave context](../verification-scope.md#an-operation-across-lanes-of-one-wave).
The snapshot has no dynamic convergence identity, EXEC, consumer or
per-lane source map. `llvm.amdgcn.readfirstlane` needs the first active
source. `llvm.amdgcn.readlane` additionally needs a uniform selector
and an active in-range source. A constant selector alone is insufficient.
The importer preserves each operation and reports the missing state.
No proof uses a hardware fallback for an empty mask, inactive source
or wrapping index. The partial read returns no result outside its domain.
A present poison payload is distinct from an absent source.

The [independent bridge](../../tests/machine/IntrinsicBridge.lean) checks
successful reads against `RjIsa.Logic.Cdna5.Auto.firstLane` and
`RjArith.Lane.readLane`, and minimality against `firstActiveLane_spec`.
The test driver checks both revisions in [the record](results-G.json).
General Lean proofs and named regressions replace sampling.

## Reproduction

With the CI toolchain, pinned LLVM and read-only bridge libraries, run
`python3 -B -m unittest test_preisel_intrinsics.Production test_machine_add.Snapshots.test_isa`
with `PYTHONPATH=tests`, `LLC` and `GMIR_TEST_RJ_ROOT` set as in CI.
The production tests use MachineVerifier on both sides and run
`amdgpu-prelegalizer-combiner` on unlegalized MIR. This exercises X
before the legalizer replaces it. Removing masks 1023 and 524287
preserves the two values. Mask 1022 loses X bit 0.

The original `lost_size` expectation assumed the solver could choose
a byte count with bit 2 set. The pinned selector uses zero for this
AMDHSA input. The corrected expectation is PROVED for mask 524283.
The same mask in `allocated_size` changes the recorded four bytes to
zero and must be REFUTED with an empty input map. Both require strict
replay. No frozen benchmark row or denominator changes.

Two historical combine-shifts captures use triple `amdgpu6.00`.
Profile resolution rejects them before memory verification. Both remain
in the 29-case regression. Three unchanged `postlegalizercombiner-and`
functions with groupstaticsize on `amdgpu9.00-amd-amdhsa` now report
architecture mismatch before graph comparison. Both
[historical baselines](../phase211/changes.json) record the transition
from NO_GMIR_CHANGE to UNSUPPORTED. The comparison requires identical
function documents, the unprofiled target and exact intrinsic spelling,
the architecture diagnostic and no claim or region evidence.
CI pending.
