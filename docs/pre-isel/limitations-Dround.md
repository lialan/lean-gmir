# Pre-ISel verification of integral rounding and floating selection

Dround starts at trunk `e4f8cd382a6113d7e6a56b71f1af26f9ed783127`.
The [Dfp audit](limitations-Dfp.md) still applies. The exact FP population
contains 643 of 4098 changed functions and the history population contains
165 of 516. All Stage A rows, exclusions and expectations are unchanged.
Function decisions, replay, tampering, regression and coverage are **CI pending**.

## Semantics and evidence

The LLVM pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.
The seven generic operations use the [floating family](../families/floats.md)
and the [function environment](../phase29/environment.md). The ordinary
environment in LangRef.md uses nearest even and does not observe exception
flags. See also AMDGPULegalizerInfo.cpp around line 1320 for FRINT and
FNEARBYINT. A strict function, an operation that changes the environment,
a dynamic mode for the operation, inconsistent fields or a missing IR
definition cannot justify a fold. The importer requires explicit formats.
The existing restrictions on bf16 with nondefault modes apply.

`FPIntegral.integral` divides the exact magnitude by one in units of the
least subnormal. It uses the existing quotient and packing primitives.
Input denormals follow the format's input mode. A finite result is zero
with the original sign or a representable integer, so an output flush has
no effect. Infinities retain their signs. NaN outcomes use the existing
choice of sign, permitted payloads and target extras, keyed by opcode,
format and original operand. A constant on the new side needs a witness
on the old side. Each use of a result sees the same chosen bits.
`fixed` proves the integral fixed point and `halfAway` covers both signs.
The value flags nnan, ninf and nsz use the existing poison and sign rules.
Other flags on these operations and all flags on target selection are refused.
Fixed vectors use the existing elementwise split.

`amdgpu-gmir-v1` checks gfx1250, wave32 and the profile of the original
function under ComparisonContract/v3. FMED3 accepts three f16 or three
f32 values. CLAMP accepts one f16, f32 or f64 value. Close also checks `<2 x f16>`
CLAMP as two ordered applications with the same mode (F25-023). The result has the operand
format. SIModeRegisterDefaults.cpp lines 18–29, its header and
SIMachineFunctionInfo.h specify the defaults, including omitted true
machine fields. The supported pair has IEEE and DX10 clamp enabled.
Other settings, positive-zero target flushing and ambiguous modes retain
an unresolved effect. The Phase 2.11 D07 and D08 refusal controls now use
DX10 disabled since this stage supplies the default mode model.
For D07 and D08 use `Modes.test_no_fallback` in `tests/test_dround.py`
and the production refusals in `tests/test_smin3_expansion.py`.
The original Phase 2.11 index describes its frozen revision.
The standalone target application theorem binds the opcode, ordered
reads, destination, modes and instruction before the projected graph is
released. Generation and strict replay both check it. Repeated operands
share their choice at the single instruction.

Both selectors flush operands according to the input mode. Selection keeps
the chosen bits even when the output mode flushes arithmetic results.
See SIISelLowering.cpp lines 16440–16448 and 17131–17132 and the lane
checks below. For `denormal_fpenv(float: preservesign|ieee)`, both
`FMED3(0x00000001, +0, 1.0)` and `CLAMP(0x00000001)` preserve the least
positive f32 subnormal. Replacing a constant +0 with either operation
must refute. The reverse mode pair flushes the operand and gives +0.
DX10 clamp maps a NaN or negative zero to positive zero. For ordered numbers the median
orders negative zero below positive zero. `median_ordered` and
`clamp_ordered` state the hypotheses for the min/max reductions.
AMDGPURegBankCombiner.cpp lines 245–386 describe operand order and the
IEEE signaling NaN case. VOP3Instructions.td around line 2283 selects
the gfx12 number variant. With a NaN the ordered pair of minima can
differ between signaling priority and number preference. `FPEnv.med3Number`
keeps both readings across the program. Both function proof and refutation
must hold independently of that choice. A difference confined to one
reading can remain undecided.

[Bridge.lean](../../tests/dround/Bridge.lean) uses Lean 4.37.0,
lean-rj-isa `df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5` and
lean-rj-arith `30ccaa4bfec9b91752ea7ec1a473c90ba8d68914`.
It checks MODE bits 9 and 8 for every wave state and named regressions
against roundIntegralBits, both Minmax3 selections and clampF32Bits.
The two mixed denormal modes use the full f32 lane operations
`Fp.minmax3LaneF32` and `Fp.looseLane` with a clamped maximum.
These independent checks and the general theorems replace sample runs.
The reference libraries stay outside the production dependencies.

## Reproduction

[The CI module](../../tests/test_dround.py) checks the actual pass output,
MachineVerifier on both sides with `GMIR_LLC` at `37a1706d`, function claims, strict replay and tampering.
The prelegalizer folds +2.5 to +3 for ceil and ties away, and to +2 for
the other five operations. Each opposite result must refute. The register
bank combiner forms FMED3 and CLAMP from ordered max/min chains. Reversing
the bounds or changing NaN behavior breaks the reduction. To regenerate
the original inputs and transformed outputs with the pinned compiler, run

```sh
for pass in amdgpu-prelegalizer-combiner amdgpu-regbank-combiner; do
  for run in none "$pass"; do
    "$GMIR_LLC" -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 \
      -mattr=+wavefrontsize32 -verify-machineinstrs -run-pass="$run" \
      "tests/dround/$pass.mir" -o "$pass-$run.mir"
  done
done
```

The matrix discovers `test_dround` from the floating family. The pinned
ISA job also compiles the bridge. To repeat its Lean step after building
the three libraries, set RJ_ROOT to the parent of the two pinned checkouts.

```sh
LEAN_PATH="$PWD/.lake/build/lib/lean:$RJ_ROOT/lean-rj-isa/.lake/build/lib/lean:$RJ_ROOT/lean-rj-arith/.lake/build/lib/lean" \
  lean tests/dround/Bridge.lean
```
