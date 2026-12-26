# Conversions between integers and floating point

Declaration: [conversions.py](../../integration/families/conversions.py). Manual: [Instruction families](../families.md).
Scope: Phase 2.9, items 29C01 to 29C07. The expected results are in [ledger.json](../phase29/ledger.json) and
[convert_cases.py](../../tests/convert_cases.py).

| Opcodes | Rounding | NaN | Infinity, or out of range |
| --- | --- | --- | --- |
| `G_SITOFP`, `G_UITOFP` | To nearest, ties to even. The integer 0 gives +0 | No operand is a NaN | Infinity after an overflow |
| `G_FPTOSI`, `G_FPTOUI` | Toward zero | Poison | Poison |
| `G_FPTOSI_SAT`, `G_FPTOUI_SAT` | Toward zero | 0 | The nearest limit of the integer type |

Source: LangRef.md at the model pin, `fptoui`, `fptosi`, `uitofp`, `sitofp`, `llvm.fptoui.sat.*` and `llvm.fptosi.sat.*`.

- The range test is on the integer after the truncation. -0.5 to an unsigned type is 0, and -1 is poison.
- The floating-point side is `f16`, `bf16`, `f32` or `f64`. The integer has 1 to 64 bits.
- `s16` and `i16` name no format on the floating-point side (`fp-format-unknown`).
- Each operation has one result, so a function with only these operations has no choice.

The conversions between two formats, `G_FPEXT` and `G_FPTRUNC`, are in the family [floats](floats.md).

## Reading

These conversion keys are `derived` because graph widths alone cannot distinguish all floating-point formats.
For conversions in the original MIR, the [floats](floats.md) family's `project` hook checks the declared types and the
floating-point environment before emitting the keys.
The [format rules](../phase29/formats.md#formats) allow `s32` or `i32` for `f32` and `s64` or `i64` for `f64`.
At 16 bits the MIR must distinguish `f16` from `bf16`.

The [checked expansion](../../integration/families/_expansion.py) also emits `G_UITOFP` for
[`G_AMDGPU_CVT_F32_UBYTE0` through `G_AMDGPU_CVT_F32_UBYTE3`](amdgpu_ubyte.md) on gfx1250 Wave32 before selection.
The frozen cases use scalar `s32` input and output. The importer also accepts `i32` → `i32` and `i32` → `f32`.
It rejects floating-point inputs, vectors and any floating-point result other than `f32` before erasing formats.
Of the derived conversions, only `G_UITOFP` with a single `i32` result can appear in the expansion.
Generation and strict replay use [`ubyte_steps`](../../GMIR/AMDGPUUByte.lean) to check the actual logical shift, mask
and exact unsigned byte conversion to binary32 against each original instruction.
A following `G_FPTRUNC` still needs its own format and environment checks.
For example, an `s16` result still gives `fp-format-unknown`.

The Lean evaluator selects a format by its width, and 16 bits are `f16`. So `bf16` has its own reading:

| Conversion | Reading | Lean |
| --- | --- | --- |
| From `bf16` | The value is the upper half of a binary32 value | `bfloatTo_eq` |
| An integer of at most 24 bits to `bf16` | Binary32 has the integer exactly. The step from there is the only rounding | `bfloatFrom_eq` |
| An integer of more than 24 bits to `bf16` | One site `int` with one rounding. Two roundings through binary32 are wrong at 2^24 + 2^16 + 1 | `intValue` |

## Environment

A conversion needs the default rounding, so `strictfp` and the fast-math attributes give no verdict (`fp-environment`). A denormal
mode has no effect: a subnormal operand gives the integer 0 (`toInt_small`), and no result is subnormal (`fromInteger_normal`).
So these operations have a meaning in each denormal mode, if the function attribute and `machineFunctionInfo` agree. A
`G_FPEXT` or `G_FPTRUNC` in the same function has the modes in its key ([floats.md](floats.md)).

## Proof rules

| Theorem | Rewrite | Condition |
| --- | --- | --- |
| `saturate` | The ordinary conversion to the saturating one | None. The opposite direction adds poison and has no rule |
| `trip_width` | Integer to floating point and back, to the integer, in both directions | At most 11, 24 or 53 bits for `f16`, `f32`, `f64`. One bit more if signed |
| `trip_masked` | The same for a `G_AND` with a constant | The mask is at most 2^11, 2^24 or 2^53. If signed, the mask clears the sign bit |
| `trip_bfloat_width`, `trip_bfloat_masked` | The same two through `bf16` | At most 8 bits, 9 if signed. The mask is at most 2^8 |
| `Trip.halfDouble`, `Trip.bfloatDouble`, `Trip.singleDouble` | `G_FPEXT` to `f64`, then `G_FPTRUNC` back, to the value | None |

The step `conversion` gives the first four rules. Lean checks each condition again. The opcodes of the round trip must have the
same sign.

**Facts of integers (29C07).** The strategy `roundTrip` takes the bound from an integer fact of Phase 2.7. Such a fact is an
equation or a premise of the local statement: a mask, a shift, an extension or a comparison. The tactic `boundFact` proves that
the fact gives the bound, and one of the four equations `trip_ui`, `trip_ui_sat`, `trip_si` and `trip_si_sat` removes the round
trip. There is no second analysis of known bits. If the bound is one bit too wide, the goal stays open. A bound from a branch
(`GUARDED`, 29C07.guarded) is a premise of the same statement.

## Limits

These correct pairs get no verdict. `OPEN` in `convert_cases.py` has the first two.

- The new side adds a `G_FPEXT` before the conversion to an integer, and no old conversion covers it (`si_through_f64`).
- A round trip of an integer of more than 24 bits through `bf16`, if only a fact gives the bound (`fact_zext_i32_bf16`).

These forms give no verdict, with a reason: a flag without a stated meaning, an undef operand, and a vector (29D01).
[fastmath.md](../phase29/fastmath.md) has the flags, also `nneg` on `G_UITOFP`.

`gmir verify FILE` has a different reader. A conversion with a 16-bit type without a format has no verdict there
(`fp-format-unknown`). This was the defect `statement-s16-proved` of the ledger.

## Tests

```sh
lake env lean tests/RegionConvert.lean
GMIR_TEST_FLOAT_LLC=LLC PYTHONPATH=tests:region-core/tests python3 -B -S -m unittest test_region_convert
```

`LLC` is the compiler of [captures.json](../phase29/captures.json). `Compiler` gives it each function of the pairs with
`-verify-machineinstrs`. Without it `Compiler` is skipped, or it fails if `GMIR_TEST_FLOAT_REQUIRED` is set.

`float_reference.py` and `float_model.py` give the expected results and share no code with the product. The test compares each
`f16` and `bf16` operand with them.
