# gfx1250 opcode batch

## Package A freeze

The baseline is trunk `7b4e3e34e86e1830777639bc9770ec030d608269`, with Lean 4.37.0.
The planning reference `eca0adb5139e63c8a2c327bb6297963307541162` is absent
from the isolated checkout, so no source diff against it is assumed. The trunk
[Phase 2.10 record](../phase210/acceptance.md) still says CI pending.
The addendum expands 8 opcodes and 12 combinations to **16 opcodes and 26
combinations** and adds the prelegalizer pass. These target instructions are
outside the 283 generic opcodes. This stage changes no product semantics.

[The ledger](cases.json) pins the assignment digest and the checker and search
sources separately. It records the version, executable SHA-256 and VCS header
SHA-256 of llc, llvm-as and llvm-dis from LLVM
`37a1706d0eac1774701a0a44d9fb4fa542f56fde`. The Lean 4.37.0 reference checkouts
are lean-rj-arith `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914` and lean-rj-isa
`df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5`. A needs no new primitives or
package dependencies.

### Frozen expectations

Each ID has three distinct comparisons. P requires function PROVED and R
requires function REFUTED under ComparisonContract/v2, gmir-v1, gmir-entry-v2,
new_refines_old. Only the forward direction is requested. B requires
UNSUPPORTED at the level in `refusal`, with the specific condition in
`rationale`. All 78 pairs have LLVM-accepted inputs. A null refusal level
means a function judgment is required. A local claim, an inconclusive result
or a missing replay cannot discharge P or R. Physical live-ins are shared,
arbitrary defined bits. These straight-line cases observe the named return
registers in a single execution context and access no memory.

| Stage | IDs | Comparison and pinned implementation under llvm/lib/Target/AMDGPU |
| --- | --- | --- |
| C | C1–C4 | FFBH_U32 then FFBL_B32, each s32 and s64 to s32. The all-ones zero result needs unsigned caps 32 and 64. AMDGPULegalizerInfo.cpp:4844 |
| Ubyte | D0–D3 | CVT_F32_UBYTE0 through 3 select bits 7–0, 15–8, 23–16 and 31–24 before exact unsigned conversion. AMDGPUPostLegalizerCombiner.cpp:281 |
| Med3 | E1–E4 | SMED3 then UMED3, each s16 and s32. Ordered literal bounds are [-12,17] and [12,17]. E4-R inverts the source clamp. A median permutation alone preserves the result. AMDGPURegBankCombiner.cpp:210 |
| MinMax3 | G1–G8 | SMIN3, SMAX3, UMIN3, UMAX3, each s16 then s32. Each function returns both nestings. The inner instructions have one use and VGPR operands. AMDGPURegBankCombiner.cpp:530 |
| CvtPk | H1, H2 | CVT_PK_I16_I32 saturates to [-32768,32767], first operand in lane 0. The s64 combine uses [-100,100], a bitcast and SMED3. AMDGPUPreLegalizerCombiner.cpp:164 |
| SMul | I1, I2 | S_MUL_U64_U32 and S_MUL_I64_I32 use s64 operands and result. Both extension facts must follow from the function. AMDGPUPostLegalizerCombiner.cpp:380 and AMDGPURegisterBankInfo.cpp:2599 |
| Mad | J1, J2 | MAD_U64_U32 returns the low sum and carry. J1 observes the s64 sum, J2 the zero-extended s1. J2 also requires the complete s96 legalization in wide-P. AMDGPULegalizerInfo.cpp:4679 |

The target definitions are in SIInstructions.td:4746–4759, 4854–4915,
4940–4951 and 5030–5041. I1-R and I2-R keep the source extension, then use
the opposite extension and its matching target multiply on the new side.
Bit 31 is unrestricted. Changing only the opcode would violate the required
upper-bit fact and allow the scalar and vector lowerings to disagree. I1-B
and I2-B exercise missing extension proofs. J1-R uses a signed generic
reference against unsigned MAD. Signed MAD itself stays outside the batch
in J1-B. LLVM rejects UBYTE4 at parse time. The matrix checks this separately
from D0-B, which uses a legal additional physical operand.

### Capture inventory

* The five named [upstream originals](upstream/) contain 71 functions.
  The additional clamp, scalar multiply and legalization files contain 18.
  All 89 are retained, including functions with no observable output.
  `upstream[].misses` records blocked matches even if another instruction changed.
* [Adaptations](adaptations.patch) show the original function with blank lines
  and lit comments removed against the [input](inputs/) to llc. The ledger
  keeps both IDs. Independent inputs cover the two nestings of each ternary
  min/max, the direct packed operation and MAD. Physical copies have register
  width, with explicit truncation and extension for narrow scalars.
* The 78 core cases include **21 real pass P pairs**. D1, D2, H1, J1 and
  J2 use directed P pairs. R and B use directed comparisons. Four extra
  real pairs (shift1-P through shift3-P and wide-P) bring observable pass
  coverage to 16/16 opcodes across all four passes. They do not increase the
  26 core positives.
* D1-fold and D2-fold are BLOCKED for the requested byte selection. The masked
  logical shift becomes G_UBFX followed by UBYTE0. The matcher needs a shift
  at the converted value, optionally through G_ZEXT, with adjusted offset
  8, 16 or 24. The shift companions retain the upstream UBYTE0 of a shift.
  D0 and D3 exercise conversion from G_UITOFP.

The `before` and `after` keys join each row to `snapshots` and to the
corresponding `KEY.mir` member of [the archive](snapshots.tar.xz). Expand the
ledger's capture and verification argv with that recipe, splicing the three
target arguments. The normal target is amdgcn-amd-amdhsa, gfx1250,
+wavefrontsize32. Only explicit target B controls change processor or wave.
The representation fields come from the emitted MIR. A real pair runs
`none` and the named pass on the same input. A directed after uses `none`
on its own fixture. `opcode` names the combination and `operations` records
the actual new instructions, printed LLTs, flags, implicit uses and observed
result indices. These can differ in R and B.

Two captures of each of the 135 distinct snapshots were byte-identical,
including module paths. Both MachineVerifier exit codes per snapshot were
zero. Each capture used `-verify-machineinstrs` and fed the resulting MIR to
a separate verification invocation. Reproduce from the repository root with
the pinned build in the CI environment and fresh output paths.

```bash
set -eu
for run in first second; do
  python3.13 -B docs/gfx1250/capture.py "$GMIR_LLC" "$GMIR_IR_TOOLS" ".build/gfx1250-$run"
done
diff -qr .build/gfx1250-first .build/gfx1250-second
```

### CI baseline and handoff

**CI pending.** The ledger records NOT RUN until the baseline artifact exists.
The matrix discovers [test_gfx1250](../../tests/test_gfx1250.py) in group 2.
Its baseline method checks the frozen ledger, input and snapshot digests,
MachineVerifier and output paths. It runs the same forward, kernel-only,
uncached diff on each of 92 pairs and strict replay on the corresponding
output. The existing verdict reader binds each claim to its inputs, index,
manifest, evidence and replay. For each function claim the test also checks
the contract digest, machine, wave size and both pipeline stages. For the
core and companion cases it compares both sides' ordered physical outputs
to the frozen return registers. It retains genuine no-answer outcomes. The
baseline records what the product can decide today. A wrong function claim
fails the test. Expected support and the exact B diagnostics are obligations
of the owning families.

To reproduce the baseline job in CI after `lake build`, use the same pinned
tools as above. CI checks the LLVM revision and tool versions and records
the actual binary hashes since separate builds can differ.

```bash
PYTHONPATH=tests:region-core/tests python3.13 -B -S -m unittest -v test_gfx1250
```

The CI artifact `gfx1250-A-<shard>` contains the input jobs, raw commands'
stdout, stderr, exit codes and evidence under `raw/<id>` and
`raw/<id>.replay`, the complete `read/verdicts.json` and `results-A.json`.
The latter records each function status, reason, gaps and diagnostics, per-comparison
Timing/v2 including wall time and peak RSS, replay exit, compiler identities,
CI revision and run. For a region-only result without a reported reason,
the summary uses the first coverage gap if present. Only a match of both product digests identifies the
stage baseline. Subsequent products are separate measurements. Preserve
earlier correct decisions as regressions. Keep raw upstream, core, companion
and blocked counts separate.

B owns shared checks and replay. Each family owns its results-STAGE.json.
Changing a frozen expectation requires a recorded reason from the pinned
LLVM source. Final assembles acceptance.md with function evidence, boundary
and tamper checks, historical regressions and cost measurements.
