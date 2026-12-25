# Phase 2.10.3 byte packing

Stage C builds on trunk `46559b6a3a8346329d2f376d517ccc43d2e6aedf` with Lean 4.37.0.
The [C ledger](ledger.json) uses the original plan line numbers.
The table records the expectations set before the run. **CI pending.**
The focused development diagnostic on the six controls produced one function
proof and five function refutations before the general prefix extension.
The matrix checks the final product, strict replay and tampering.

## Expected results

All targets below are forward refinement in one sequential execution context.
No other agent changes memory the function reads or observes an intermediate state.
Global memory need not be private. Ordinary physical live-ins supply arbitrary
defined bits shared across both sides and fixed until redefinition. This project
contract does not make a pointer dereferenceable or rule out internal poison.

| Function | Stage C goal | Reason |
| --- | --- | --- |
| `test_store_global_v4s8_align1` | PROVED | Same four bytes, alignment 1 |
| `test_store_global_v4s8_align2` | PROVED | Same four bytes, alignment 2 |
| `test_store_global_v4s8_align4` | PROVED | Same four bytes, natural alignment 4 |
| `shift9` | REFUTED | Moving element 1 by 9 instead of 8 changes bit 8 when its low bit is set |
| `swap01` | REFUTED | Exchanging the first two unequal low bytes changes byte 0 |
| `mask254` | REFUTED | Mask 254 instead of 255 clears bit 0 of an odd first element |
| `strict_nsw` | REFUTED | Adding 1 to 0x7fffffff with nsw poisons element 1 and then the entire packed word |
| `freeze_lanes` | PROVED | Every choice preserves all defined source bytes |
| `freeze_word` | REFUTED | A late choice can replace a defined first byte of 42 with zero |

Both sides of the last three pairs compute the same flagged sum.
Only the target freezes, either each element before masking or the final scalar.
The six controls are pre-legalization MIR. Each uses a four-byte global store with alignment 1.

## What Lean checks

[GMIR/Packing.lean](../../GMIR/Packing.lean) proves the bit identity by
extensionality and exhaustive cases on the index. The inputs remain symbolic.
`byte_strictPack` uses the existing GMIR operations and connects the result to
`byteOf` and `resizeVal` under an explicit defined-lane premise.
`store_pack` proves equality of the complete memories.
`whole_iff` requires a defined aligned 64-bit address, no wrap and write
permission in view 1 for precisely the four bytes. `footprints` covers each
lane and the optional range load. `store_runs` connects
`MemoryEffect.vector_store_runs` to `MemoryEffect.run`, including failure,
unchanged permissions, store 0 in little-endian order and all untouched bytes.
These Pack lemmas assume that registers hold the expected values.

[PackedStore.lean](../../GMIR/PackedStore.lean) discharges the binding in
`Packing.refines` with [the loads family](../../integration/families/_packing.py).
The function theorem is
`GMIR.MemoryProgram.RefinesOn ⟨[]⟩ Memory.old Memory.new (GMIR.EntryContract.Holds Memory.inputs)`.
Strict replay rebuilds the inputs from the two snapshots, checks the composition
and re-elaborates the same proposition. A refutation proves its negation.

The rule requires one return block without output registers, one global
vector store of byte elements, and a same-size scalar store with the original
alignment. It follows the target's left-associated OR tree through shifts
and low-byte masks. The direct four-word proof uses `byte_strictPack`.
For other supported word sizes, `firstByte` and `appendByte` prove that
bits above each prefix are clear and a shift can add the next byte.
The two-byte regression exercises this rule. Both paths use the complete
instruction lists, with the actual destination registers and access origins.
Lean checks the expansion, source and target prefix executions and identical
pointer values by definitional equality. Every target choice list is quantified.
Each freeze reads its own instruction's choice. The rule introduces no new
expansion of undefined operands.

If the whole source access fails, the source has undefined behavior. On
success the target checks the same cell and write permission. `Bytes.permits`
preserves every defined source byte, including its offset within the word,
and all bytes outside the write. This permits early freeze to define a
formerly poison element. The unchanged symbolic refuter checks for a
separating observation when the proof fails. A rejected proof proposal
alone gives no refutation.

[The observation examples](../../tests/RegionPacking.lean) agree with all five plan rows.
After storing `<42, poison, 17, 99>`, the individual byte loads and vector reload
retain those elements. The halfwords at offsets 0 and 2 are poison and `0x6311`
respectively. The word is poison. A scalar poison store overwrites all four bytes.
[Store.lean](../../tests/packing/Store.lean) checks the theorem dependencies,
a successful execution at each exact alignment, overflow and freeze timing.

The LLVM model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.
See `llvm/docs/LangRef.md` lines 4951–4965, 5532–5583 and 14109–14122
and `llvm/docs/GlobalISel/GenericOpcode.md` lines 122–128.
The compatible lean-rj-arith checkout is `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`.
Its `Scalar/Pack.lean` combines halfwords and `Amdgpu/Conversion/Byte.lean`
converts floating point. This proof uses the integer and byte primitives
already in GMIR. The compatible lean-rj-isa revision is
`df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5`. This GMIR-only change
introduces no machine instruction or dependency.

For the independent IR comparison the available local Alive2 source was
`f984ca4bc09abb1189ff8698ec86b2de6f90afab`. The requested
`7c4326d3000950809b87610e21b9c5e8c80d5042` was absent locally.
In the available revision `ir/type.cpp:1013–1035` converts each element,
`ir/memory.cpp:647–685` extracts both the value and non-poison mask per byte,
and lines 744–775 reassemble bytes before applying the load type.
This agrees with the five little-endian observations above for whole-byte
integer elements. The GMIR proof separately checks its own operations.

## Previous refutations

The [Phase 2.8 record](../phase28/acceptance.md#legalizer-workloads) and
the archived `legalize-store-2` reports and `refutation.json` files show the
following witnesses for `PACKED_STORES`. Both executions return.
All use address `0x8000000000000000` and observe the four bytes at that address.
The vector tuple is `$vgpr2_vgpr3_vgpr4_vgpr5`. Unlisted inputs in
[`entryRegs`](../../GMIR/Refute.lean) are poison.

| Function | Archived evidence | Why the old REFUTED witness fails the defined-entry contract |
| --- | --- | --- |
| `test_store_global_v4s8_align1` | 0004 | Element 0 is zero, elements 1–3 are absent. Strict packing loses the defined zero at offset 0 |
| `test_store_global_v4s8_align2` | 0005 | The same missing elements poison the word. Offset 0 was zero and the address meets alignment 2 |
| `test_store_global_v4s8_align4` | 0006 | The same missing elements poison the word. Offset 0 was zero even at natural alignment |

Those inputs violate the new physical entry premise. Excluding them alone
would leave UNKNOWN without a proof. The [withdrawn executions](../../tests/gmir/fixtures/memory/packing/withdrawn.json)
preserve inputs, endings, permissions, cells, choices and probes. The test
rebinds each execution to the current graphs and contract and requires
strict replay to reach Lean and reject it. The workload reader now requires
a new restricted function certificate and accepted replay for each alignment.

The five historical control refutations also omitted physical inputs.
Their replacements require all five physical values. The diagnostic found
the shifted and swapped byte difference with element 1 equal to 128, and
the bad mask with element 0 equal to 1. Both overflow cases used element 1
equal to `0x7fffffff`. In the late-freeze case the chosen word was 128
and the source first byte was zero. Tests check the observed difference
on the certificate input, without requiring a particular solver model.

## Reproduction

The [snapshots](../../tests/gmir/fixtures/memory/packing) target LLVM
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`. The source omits
`tracksRegLiveness`, so both snapshots retain the `true` default from
`llvm/include/llvm/CodeGen/MIRYamlMapping.h`.
[The test](../../tests/test_store_packing.py) checks the hashes of both snapshots.
With the pinned compiler and `LLVM_SRC` it also reads the pinned
`llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-store.mir` with `git show`
and pipes it to `llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -global-isel-abort=0 -run-pass=PASS -x mir - -o -`.
For `none` and `legalizer` it keeps the original module header and the three
complete machine documents, comparing them byte for byte. The captured
word stores retain alignments 1 and 2 explicitly. The third omits alignment,
which defaults to 4. The test regenerates the controls, checks all four files
with MachineVerifier and imports both sides through the production graph and
memory readers.

From the repository root with the pinned `llc` on PATH, run

```sh
lake build
lake env lean tests/RegionPacking.lean
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest -v test_store_packing
python3.13 -B tests/no_fuzzing.py
for pair in real controls; do
  root=tests/gmir/fixtures/memory/packing
  out=.build/phase20/packing-$pair
  .lake/build/bin/gmir diff "$root/$pair.before.mir" "$root/$pair.after.mir" --forward --output "$out"
  .lake/build/bin/gmir replay --evidence "$out" --strict
done
```

The family registers both matrix jobs. The Python tests also run
`lake env lean tests/packing/Store.lean` to audit theorems and check
nonempty successful executions at addresses 1, 2 and 4.

## Integration checks

The old refutations of `shift9`, `swap01`, `mask254`, `strict_nsw` and
`freeze_word` omitted physical lanes. Each is withdrawn for that reason.
Each needs its own new, fully defined entry and a replayed kernel
refutation. `freeze_lanes` requires a separate universal proof.

The rule compares each source truncation with the corresponding operand
of the target mask before proposing a proof. It checks either operand order
for AND and OR in Lean. The function theorem parameterizes address space
and pointer width, checks the actual expanded effects, and requires both
pure tails to finish. It covers one store per side, one block, no other
observations and the stated sequential memory assumptions.
