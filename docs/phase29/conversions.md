# Precision and integer conversions

This document gives the conversions in the GMIR program model (Phase 2.9, C1,
29C01 to 29C07). [Floating-point formats](formats.md) gives the formats, the NaN
results and the environment.

| Part | File |
| --- | --- |
| Values that a format has exactly | [FPRound.lean](../../GMIR/FPRound.lean) |
| Extend, then truncate, for each pair of formats | [FPConvert.lean](../../GMIR/FPConvert.lean) |
| Integer conversions, saturation, exact round trips | [FPInteger.lean](../../GMIR/FPInteger.lean) |
| Legal forms, Lean shapes, executor, proof rules | [region_convert.py](../../integration/region_convert.py) |
| Cases, written before the first run | [convert_cases.py](../../tests/convert_cases.py) |
| Function theorems for 29C01 to 29C03 | [RegionConvert.lean](../../tests/RegionConvert.lean) |

**Status.**

| Function | `gmir diff` and strict replay |
| --- | --- |
| It has `G_SITOFP`, `G_UITOFP`, `G_FPTOSI`, `G_FPTOUI`, `G_FPTOSI_SAT` or `G_FPTOUI_SAT` on `f16`, `bf16`, `f32` or `f64`, and integer or bit operations | `PROVED` or `REFUTED`, by the function theorem |
| It has `G_FPEXT` or `G_FPTRUNC` | function verdict in the default environment, by the rules of [Floating point](../families/floats.md) |
| It converts an integer of more than 24 bits to `bf16` | `PROVED` or `REFUTED`, as an `FPProgram` with one site `int` |
| It has a flag on a conversion, for example `nneg` | [Fast-math flags](fast-math.md) |

An integer conversion has no NaN result and no free bit. It is deterministic, so
a function with it is a `Program`. `G_FPEXT` and `G_FPTRUNC` have a choice.
Their theorems are about `FPProgram`, for each `FPEnv`.

## Semantics

The model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`. The source is
`LangRef.md`: `fptoui`, `fptosi`, `uitofp`, `sitofp`, `llvm.fptoui.sat.*` and
`llvm.fptosi.sat.*`.

| Operation | Rounding | NaN | Infinity, or out of range |
| --- | --- | --- | --- |
| `G_SITOFP`, `G_UITOFP` | nearest, ties to even | – | infinity after an overflow |
| `G_FPTOSI`, `G_FPTOUI` | toward zero | poison | poison |
| `G_FPTOSI_SAT`, `G_FPTOUI_SAT` | toward zero | 0 | the nearest limit of the result type |

- The range test is on the integer **after** the truncation. −0.5 to unsigned is
  0, and −1 to unsigned is poison.
- The integer 0 gives +0.
- The FP side is `f16`, `bf16`, `f32` or `f64`, and the integer has 1 to 64 bits.
  An integer of more than 24 bits to `bf16` has one site with one rounding
  (`intValue`), because two roundings are not one.
- `s16` and `i16` name no format. A conversion on them is `fp-format-unknown`.

`fromInteger_eq` connects the primitive for `G_SITOFP` with `FloatingFold.pack`,
the one rounding of the library. `truncate_eq` connects the separate path for 32
bits with the general path.

**bf16.** The Lean evaluator selects a format by its width, and 16 is `f16`.
`region_convert.bfloat_steps` thus writes a conversion with a `bf16` side as
integer operations and one `f32` conversion. `region_float.expanded` puts these
instructions into the graph, for the production path, strict replay and
`FPProgram` in the same way.

- From `bf16`: the value is the upper half of an `f32` value (`bfloatTo_eq`).
- To `bf16`: `f32` has each integer of 24 bits exactly. The step from there is the
  only rounding (`bfloatFrom_eq`).

**Environment.** A conversion needs the default rounding mode, so `strictfp` and
fast-math attributes are gaps, and so is a dump without the IR function. A
denormal mode and the IEEE mode have no effect on an integer conversion:
`toInt_small` and `fromInteger_normal` are the theorems.

## Proof rules

| Theorem | Old to new | Side condition |
| --- | --- | --- |
| `saturate` | ordinary to saturating conversion | none. There is no rule for the opposite direction |
| `trip_width` | integer to FP and back, to the integer. Also the opposite direction | the width is at most 11, 24 or 53 bits (`f16`, `f32`, `f64`), and one more for a signed integer |
| `trip_masked` | the same, for the result of `G_AND` with a constant | the mask is at most 2¹¹, 2²⁴ or 2⁵³. For a signed integer it also clears the sign bit |
| `trip_bfloat_width`, `trip_bfloat_masked` | the same two through `bf16` | the width is at most 8, and 9 for a signed integer. The mask is at most 2⁸ |
| `trip_region` | `G_FPEXT`, then `G_FPTRUNC`, to the value | `f16` or `bf16` through `f32`, and `f16`, `bf16` or `f32` through `f64` |
| `convertExtended`, `convertZeroExtended` | a conversion of an extended integer to the conversion of the integer | Phase 2.4 |

`region_convert.rule` finds all of them except the last two in a local rewrite, also below a
`G_ZEXT`, `G_SEXT`, `G_TRUNC` or a strict binary operation. Lean checks each side
condition again. A constant operand needs no rule: Lean evaluates it.

**29C07.** The two side conditions are facts of the statement itself, and this
stage adds no analysis of known bits. `trip_bounded` and `trip_bfloat_bounded` are
the interface for another fact: a proof that the magnitude is at most the limit. A fact from a branch or
from another block WAITS FOR 2.7 A. The pair `guarded_trip` needs it and has no
verdict. [RegionTripFact.lean](../../tests/RegionTripFact.lean) proves the pair with the edge
fact of the 2.7 A draft.

## Expected results

The table was written from LangRef before the first run. `ROWS` in
`convert_cases.py` has 277 single conversions. They include each NaN class and
each infinity for four formats and four widths.

| ID | Case | Result |
| --- | --- | --- |
| 29C01 | `trip_f16_f64`, `trip_bf16_f64`, `trip_f32_f64` (and `trip_f16` of 29A05): extend, then truncate, to the value | proved |
| 29C01 | `narrow_f32_f16`, `narrow_f32_bf16`: truncate, then extend, to the value | refuted at 1 + 2⁻²³ |
| 29C02 | f32 to `f16` at 1 + 2⁻¹¹, and at the values directly below and above | 1, 1, 1 + 2⁻¹⁰ |
| 29C02 | f32 to `bf16` at 1 + 2⁻⁸, and at the values directly below and above | 1, 1, 1 + 2⁻⁷ |
| 29C02 | `f16_point_for_bf16`: the `f16` threshold for `bf16` | refuted |
| 29C03 | `round_twice_f16`, `round_once_f16`: f64 to `f16`, directly and through f32 | refuted at 1 + 2⁻¹¹ + 2⁻²⁵: `0x3c01` and `0x3c00` |
| 29C03 | `narrow_then_integer`: the f32 value below 2 to `i32`, directly and through `f16` | refuted: 1 and 2 |
| 29C04 | ±1.75, −0, −0.5 to unsigned, 127.9 to `i8`, the limits of each width | value |
| 29C04 | −1 to unsigned, NaN, ±∞, the first value out of range | poison |
| 29C05 | `s_to_sat_*`, `u_to_sat_*` | proved |
| 29C05 | `s_from_sat_*`, `u_from_sat_*` | refuted: the new side is poison |
| 29C05 | 300 and −200 to `i8`: 127 and −128 signed, 255 and 0 unsigned | proved |
| 29C05 | `sat_*_low_bits`, `sat_s_modular`, `sat_u_modular`: the low bits instead of the limit | refuted |
| 29C06 | 2²⁴, 2²⁴ + 1, 2²⁴ + 2 in f32, 2⁵³ + 1 in f64, and negative values | ties to even |
| 29C06 | `si_or_ui_*`, `ui_or_si_*`: the same bits as signed and unsigned | refuted |
| 29C07 | `trip_*` with a width, `fact_*` with a mask, a shift or an extension | proved |
| 29C07 | `trip_ui_i32_f32`, `trip_si_i32_f32`, `trip_si_i16_f16`, `fact_mask_wide` | refuted: the integer is not exact |
| 29C04 to 29C07 | names with `bf16`: the same operations with `bf16`, in both directions | proved and refuted |
| 29C06 | 257 and 259 to `bf16` | `0x4380` and `0x4382`, ties to even |

A source with a poison result permits each target result. `limit_13_first` (−1 to unsigned)
is thus proved, and it is not evidence for the value 7.

## Limits

- A function verdict for `G_FPEXT` and `G_FPTRUNC` in another denormal mode: WAITS FOR 29-A.
- A fact of a branch or of another block for 29C07: WAITS FOR 2.7 A.
- FP flags and `nneg`: [fast-math.md](fast-math.md).
- A round trip of an integer of more than 24 bits through `bf16`, if only a fact gives the bound (`fact_zext_i32_bf16`).
- Vectors: [vectors-memory.md](vectors-memory.md).

## Commands

```sh
lake build
lake env lean tests/RegionConvert.lean
python3 -S -m unittest discover -s tests -p test_region_convert.py
```
