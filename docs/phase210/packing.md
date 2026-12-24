# Phase 2.10.3 packing preparation

Stage Pack uses trunk `5edee96e850e054964a4fd222a1f4f6e7f57a612` and Lean 4.37.0.
It makes no new function claim. Stage C owns integration, function certificates,
strict replay and changes to [the workload expectations](../phase28/workloads.py).
The [ledger](ledger.json) identifies each checkbox and table row by original plan line.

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
The source and target register files must already hold the corresponding
truncations and packed result. Proving those bindings from MIR remains with C.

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
already in GMIR. It adds no dependency or discovery routine.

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
would leave UNKNOWN without a proof. Pack leaves the earlier verdicts intact.

## Reproduction

The [snapshots](../../tests/gmir/fixtures/memory/packing) use the Phase 2.8
`llc` with SHA-256 `2c404c906bbdee1b01d51bd47396cf2019fd771e545d40458796f68a8a1de53f`.
[The test](../../tests/test_store_packing.py) reads the pinned
`llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-store.mir` with `git show`
and pipes it to `llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -global-isel-abort=0 -run-pass=PASS -x mir - -o -`.
For `none` and `legalizer` it keeps the original module header and the three
complete machine documents, comparing them byte for byte. The captured
word stores retain alignments 1 and 2 explicitly. The third omits alignment,
which defaults to 4. The test regenerates the controls, checks all four files
with MachineVerifier and imports both sides through the production graph and
memory readers.

From the repository root with `LLVM_SRC` pointing to a local checkout containing
the pin and `LLC` to the pinned executable, run the following commands.

```sh
export LLVM_SRC=/home/nod/llvm-project LLC=/home/nod/llvm-project/build/bin/llc
lake build GMIR.Packing
lake env lean tests/RegionPacking.lean
lake env lean tests/packing/Store.lean
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest -v test_store_packing
GMIR_LLC="$LLC" python3.13 -B tests/no_fuzzing.py
```
