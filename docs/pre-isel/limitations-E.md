# Pre-ISel verification E

[Package record](results-E.json) · [Frozen inventory](coverage.json) · [Execution boundary](../verification-scope.md)

The primary denominator is 954 ordinary memory and pointer comparisons
among 4,098 changed comparisons. Both decision rates, retention and strict
replay are **CI pending**. Every memory claim requires
`memory-interference:no-other-agent`. In one sequential execution context,
no other agent changes bytes read by the function or observes intermediate
states. Neither global nor LDS storage is presumed private. LLVM vector
elements are values in this context. This model makes no cross-wave claim.

## Production path and audit

* The [pointer reader](../../integration/region_pointer.py) checks the
  target data layout. Flat, global and constant pointers have 64-bit
  indices. LDS and scratch have 32-bit indices. The [Phase 2.8 rules](../phase28/pointers.md)
  for modular addition, flags, null encodings, casts, globals and frame
  indexes remain in force. In particular the flat/LDS cast uses the local
  aperture where needed. A missing scratch conversion or object layout
  stays a gap. An integer round trip supplies no access permission.
* E extends the mask row of that table. For an unflagged integral
  `G_PTRMASK` with full-width index, resize the scalar mask unsigned
  before AND. Pinned LLVM `LegalizerHelper.cpp` lines 2159–2166 and
  3640–3647 narrow operand 2 or widen it with `G_ZEXT`.
  [Pointer.resize_mask](../../GMIR/Pointer.lean) relates the result to
  base plus displacement for arbitrary widths and propagates poison.
  Both operands are read once. Their MIR types preclude using the same
  register as both pointer and integer. The shared-mask controls feed the
  expansion one XOR with two reads of the same undefined register.
* [Memory import](../../integration/region_memory.py) keeps exactly the
  specified bytes, including three-byte loads and truncating stores, and
  admits the flat pointer memory type `p0`. The target layout must support
  both the payload pointer and the address used to access it, even when
  the payload goes to an integer register. In `MIRParser/MIParser.cpp`
  lines 3732–3759 the default base alignment is the next power of two
  at least as large as the byte count. The effective alignment is the
  gcd of base alignment and absolute pointer-info offset. The register
  already contains the effective address. The offset changes no address.
  The old reader test with offset 8 and explicit alignment 16 now checks
  rejection, as required by that parser. The old odd-size refusals now
  check narrowing, unused loads and observable stores. The forward
  over-read without evidence for the extra bytes remains inconclusive.
  No Stage A expectation changed.
* [MemoryWeave](../../GMIR/MemoryWeave.lean) follows each bit through
  `G_MERGE_VALUES`, `G_UNMERGE_VALUES` and `G_EXTRACT`, including vector
  regrouping. Low pieces come first. Extracting one part still depends
  on every strict operand of the merge. The source proof derives live
  roots from a defined result. The target proof requires live roots to
  obtain a defined result. The [planner](../../integration/region_weave_search.py)
  proposes these maps. Lean reconstructs them with the access permissions,
  alignment, intervening writes and dirty byte ranges of the memory
  simulation. For vector loads the planner keeps the whole-range read
  for permissions and alignment. It lists the component registers first
  so each byte has the same origin in a scalar load and a merge of lanes.
  This also supports joining adjacent loads when all bytes
  are justified. A missing byte, possible wrap or unproved alias can
  prevent a proof. The existing source read-extent restriction on
  counterexamples does not grant a proof access to padding.
* The ordinary model observes every external byte at return alongside
  the registers. A local frame can disappear only under the existing
  no-escape and lifetime checks. Flat and global accesses can overlap,
  as can constant reads at the same address. A mix of flat and LDS or
  scratch memory still lacks a common address map. Partial writes keep
  the untouched bytes. A joined poison lane cannot justify replacing
  separate defined store bytes. The [three packed stores](../phase210/packing.md)
  retain the Phase 2.10 proof and freeze timing controls.
* The contract, event order, region composition, symbolic refuter and
  strict replay are unchanged. Volatile and atomic accesses, fences,
  barriers and unknown effects keep their gaps. In particular an
  unsupported effect on only one side still blocks a function claim.

## Why buffer resources remain refused

The source is LLVM `37a1706d0eac1774701a0a44d9fb4fa542f56fde`,
`llvm/docs/AMDGPUUsage.md` lines 1537–1546, 1922–2034 and 2230–2268.
The following semantics would be needed before adding these spaces.

| Form | Required state and address rule |
| --- | --- |
| AS8 resource | A non-integral 128-bit descriptor. Decode the base, extent, stride, swizzle and control flags for the exact subtarget. Model `llvm.amdgcn.make.buffer.rsrc` and the resource's original backing allocation. On gfx1250 the base has 57 bits and NumRecords has 45. A mask must preserve unrelated descriptor fields. |
| AS7 fat pointer | A raw descriptor and a 32-bit byte offset. Require zero stride, no add-thread-ID and no address swizzle, and interpret extent in bytes. Casting from AS8 initializes the offset to zero. An offset carry cannot modify the descriptor. |
| AS9 strided pointer | A descriptor followed by a 32-bit offset and 32-bit element index. Decode structured stride and its restrictions. A resource cast initializes both components to zero. Establish the index product, offset addition, widths and overflow rules separately. |

A future model must distinguish raw and structured intrinsics, the
checked vector offset, scalar offset, immediate and index contributions,
and any target-specific swizzle or uniformity requirement. Distinct
descriptors can denote overlapping bytes. A combined address divisible
by four does not establish component alignment. For example, base
`0xfffe` plus offset 2 fails that guarantee. Stride must satisfy the
applicable alignment as well.

Bounds depend on descriptor flags and `amdgpu.buffer.oob.mode`. State
whether checks are enabled, whether NumRecords counts bytes or records,
and exactly which bytes each check covers. Wide accesses can check
unsigned saturating offsets separately per 32-bit word. For an eight-byte
buffer and an eight-byte load at offset six, strict handling may have
to split the load to retain the first two in-range bytes. A proof must
account for out-of-range load values, suppressed stores, partial accesses,
wraparound and the distinction between explicit intrinsics and lowered
ordinary accesses. Ordinary pointer validity alone cannot justify those
results. The unified reader keeps AS7, AS8 and AS9 outside its integral
space table. Unsupported buffer effects have no function verdict.

## Reproduction and dependencies

The CI matrix includes `test_preisel_memory.Production`, which reads the
frozen `test_load_global_s128_align16` legalizer snapshots and checks
generated pre-legalization pairs with MachineVerifier, function verification
and strict replay. It also changes a register correspondence and, in the
reverse direction, hides the lane origins behind the whole-range read.
Replay must reject each resealed proof. `test_store_packing.Production` checks the
three original claims and mutations. The matrix checks the older pointer,
object, memory and region controls listed in the package record.

```sh
lake build
PYTHONPATH=tests:region-core/tests python3.13 -B -m unittest test_preisel_memory test_store_packing
```

The Lean 4.37.0 dependency revisions are in the package record.
`RjArith/Scalar/Pack.lean` packs two halfwords. The general argument
here reuses GMIR's `mergeStep`, `extractBits`, strict values and bit
vectors. There is no new ISA operation or library dependency.
General theorems, named MIR regressions and the existing independent
byte interpreters replace sampling. See the [discovery inventory](../zero-fuzzing.md).
