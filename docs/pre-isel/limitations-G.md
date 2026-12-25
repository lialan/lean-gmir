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
* `G_INTRINSIC intrinsic(@llvm.amdgcn.groupstaticsize)` reads the
  program's static LDS byte count, shared across uses and both sides
  at the same link configuration. Linking can change the count.
  `ldsSize: 0` at this pass does not imply zero at link time.
  The model decodes the unsigned minimum of the entry word and 327680,
  inclusive. See `lib/TargetParser/AMDGPUTargetParser.cpp` functions
  `getAddressableLocalMemorySize` and `getLocalMemorySize`,
  `lib/Target/AMDGPU/GCNSubtarget.h` line 362 and the pinned build's
  `include/llvm/TargetParser/AMDGPUTargetParserDef.inc` line 635 for
  gfx1250 in full SIMD mode. A nonzero recorded allocation, extra dynamic
  alignment or an LDS global requires further layout constraints.

In ComparisonContract/v3 each `$context.<ID>` is a distinct adapter input
in the shared defined physical entry domain. MIR register syntax cannot
spell it. A witness records the encoding word. Apply the decoding above
to obtain its coordinate or byte count. The claim ranges over the stated
parameter domain and does not predict a particular dispatch or final
linked image. [Lean](../../GMIR/AMDGPUIntrinsics.lean) proves both
decodings and that every member is representable. For every occurrence
the checked expansion uses the ID-derived location and the actual COPY,
binary operation, literal and result register. Strict replay rebuilds
these steps from both snapshots. Neither operation consumes an undefined
register. The repeated-register controls exercise their users.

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
`amdgpu-postlegalizer-combiner`. Removing masks 1023 and 524287 preserves
the two values. Masks 1022 and 524283 lose X bit 0 and size bit 2.
Two historical combine-shifts captures use triple `amdgpu6.00`. Profile
resolution now rejects them before memory verification. Both remain in
the 29-case regression. The frozen inventory and all denominators stand.
CI pending.
