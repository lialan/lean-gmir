# LLVM #241191

`before.mir` and `after.mir` are a synthetic 32-bit pair for `ushlsat_and_2`. With unsigned saturating shift S and M = 0x1fffffe0, the change takes S(S(x, 5) AND M, 3) to S(x, 8) AND S(M, 3). Any kernel-accepted separating input suffices.

For width w and shifts a, b with a,b > 0 and a + b < w, let M = 2^(w-b) − 2^a. At x = 2^(w-a-b) the first shift fits and masking clears its only bit. The combined shift saturates and retains the nonzero shifted mask. Zero and all-ones masks give equal results on both sides. These derivations set test expectations only.

For the 32-bit pair, the branch with x < 2^24 keeps both shifts in range and the mask preserves every shifted bit. The other branch returns x unchanged. A count of 32 makes the first shift poison, allowing either result in the source and violating refinement in the target for defined x. A one-bit source choice between the two expressions always permits the target expression. In reverse, the target can choose the differing expression.

## Historical captures

The orchestrator supplied one llc run per revision of LLVM's `llvm/test/CodeGen/AMDGPU/GlobalISel/combine-shift-of-shifted-logic-shlsat.mir`. Both runs used the fix revision's input, `amdgpu6.00` and `amdgpu-prelegalizer-combiner`.

| Capture | LLVM revision | Expected forward results |
| --- | --- | --- |
| parent | d2de796c607c7a765acd01ae60190267dd23a427 | 11 checked separations, 3 unsigned OR pairs without separation, 1 ordinary shift proof |
| fix | 1d35b66c0787bd424819a5f2bbb00eb9ab7d149a | 14 unchanged saturating functions, 1 changed ordinary shift proof |

The 11 parent separations cover three unsigned ANDs, unsigned XOR, three signed ANDs, three signed ORs and signed XOR. Combining shifts can move saturation across the logical operation. Unchanged bodies count separately from proofs.

Each JSON records the capture manifest, compiler version, exact command and hashes. Each log contains 15 adjacent Before/After pairs from that run. Restore the original trailing newline count from the manifest before hashing. The common IR header in `module.mir` comes from the emitted YAML with line-end blanks removed. Each After frame matched its emitted function at extraction.

Run `PYTHONPATH=tests python3.13 -B -S -m unittest -v test_symbolic.Historical` after `lake build`. The test checks frame pairing and solves each direction from Before to After within one log. For a whole-file comparison concatenate the header and all corresponding frame bodies in log order. Keep the revisions separate.
