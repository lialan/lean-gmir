# Rounding, denormal modes and the floating-point environment

This document gives the rounding, the denormal modes and the environment limits
in the GMIR program model (Phase 2.9, A3, 29A09 to 29A12). Read
[Floating-point formats and NaN results](formats.md) first.

| Part | File |
| --- | --- |
| Denormal modes of an operation | [FPMode.lean](../../GMIR/FPMode.lean) |
| One rounding to nearest, ties to even | [FPRound.lean](../../GMIR/FPRound.lean) |
| Extend and truncate if `f32` has its own mode | [FPModeTrip.lean](../../GMIR/FPModeTrip.lean) |
| Programs with a mode (`castIn`, `canonIn`) | [FPProgram.lean](../../GMIR/FPProgram.lean) |
| Reader of the environment | [float_env.py](../../integration/float_env.py) |
| Cases and theorems | [mode_cases.py](../../tests/mode_cases.py), [RegionFloatMode.lean](../../tests/RegionFloatMode.lean) |

The model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`. The line numbers
below are lines of its `llvm/docs/LangRef.md`.

## Rounding (29A09)

The default environment has round-to-nearest (lines 4343 and 24791). The number
of roundings is a part of the meaning: `f64` to `f16` is one rounding, and `f64`
to `f32` to `f16` has two.

| Theorem | Statement |
| --- | --- |
| `FPFormat.round_nearest` | No finite magnitude of the format is nearer than the result |
| `FPFormat.round_even` | If two magnitudes are equally near, the result is the even one |
| `castValue_round` | `castValue` is `FPFormat.round` of the exact operand, for each pair of different widths and each finite operand |
| `half_ties`, `bfloat_ties`, `single_ties` | Middles above an even and an odd value, and the neighbors of a middle |
| `two_roundings` | One rounding and two roundings give different results for `f16` and `bf16` |

`FPFormat.round` uses the primitive `FloatingFold.roundQuotient`. There is no
second arithmetic library. `f64` to `bf16` has one rounding now. Before A3, it was
a gap.

## Denormal modes (29A10)

`denormal_fpenv` (line 2879) gives the output mode, then the input mode. A second
pair after `float:` is for `f32` only. A function without the attribute has
`ieee|ieee`.

| Part | Rule | Model |
| --- | --- | --- |
| Input | A subnormal operand must be read as zero | No choice (`Flush.input`) |
| Output | A subnormal result may be zero. It is not mandated | One choice for each execution (`Flush.output`) |

`preservesign` keeps the sign of the value, and `positivezero` gives +0. The input
mode is the mode of the operand format. The output mode is the mode of the result
format. A NaN is not a subnormal value, so the mode does not change its results.
`castIn_value_iff` proves that the executable site gives exactly the permitted
results. The bit operations do not depend on the mode.

**Open point of the sources.** `denormal_fpenv` says that an output "may" be
flushed. The text of `llvm.canonicalize` (line 20196) says that some values "will"
be flushed. The two texts give different results only for `G_FCANONICALIZE` with
an output flush and an input mode `ieee`. This form is a gap.

## The environment is a part of the claim (29A11)

`float_env.read` reads the environment from the snapshot. It never uses a mode of
the host. Two sources must agree:

- `denormal_fpenv` of the IR function.
- `mode` in `machineFunctionInfo`. A field is `false` exactly if its mode is
  `preservesign`. LLVM does not print a field with the value `true`.

The modes go into the program as `castIn` and `canonIn`. Thus the programs of two
modes are different, and a proof about one of them is not a proof about the other
one. The IR attribute is also in the target profile. Strict replay reads the
profile from the raw snapshot again.

| Condition | Result |
| --- | --- |
| The two sides have different modes | `target-mismatch`, no verdict |
| The snapshot of an evidence directory gets a different mode | strict replay rejects `profile.old.json` or `profile.new.json` |
| No IR function, or an unknown spelling | `fp-environment-unknown` |
| The two sources do not agree | `fp-environment-mismatch` |
| `dynamic` for a format that an operation uses | `fp-environment` |
| `strictfp`, an attribute that permits fast math, IEEE mode off (the default of a shader) | `fp-environment` |

These gaps apply to a function with a conversion or `G_FCANONICALIZE`. A function
that has only bit operations can get a verdict in each environment.

`G_FADD`, `G_FSUB`, `G_FMUL`, `G_FDIV`, `G_FSQRT` and `G_FCMP` have the same gaps.
They have no meaning in another denormal mode yet, so each mode that is not the
default one is also a gap for them (`fp-environment`). An integer conversion does not
depend on the denormal modes and the IEEE mode. See [conversions](conversions.md).

## Instructions that depend on the environment (29A12)

| Instruction | Reason in the report |
| --- | --- |
| `G_STRICT_*` | `fp-strict: OPCODE` |
| `G_GET_ROUNDING`, `G_SET_ROUNDING`, and `G_GET_`, `G_SET_`, `G_RESET_` with `FPENV` or `FPMODE` | `fp-environment-access: OPCODE` |
| `G_INTRINSIC_FPTRUNC_ROUND` | `fp-rounding-mode: OPCODE` |

The instruction stays in the graph with this reason as an unknown effect, also if
nothing uses its result. A pair where only one side has the instruction thus gets
no verdict. The status is `UNSUPPORTED`.

## Expected results

The table was written from LangRef before the first run. `RegionFloatMode.lean`
has a theorem with the name of each case, about the imported program, for each
`FPEnv`. A refutation excludes each choice of the source.

| ID | Cases | Proved | Refuted |
| --- | --- | --- | --- |
| 29A09 | Rounding | `round_half`, `round_bfloat`, `round_single`, `one_rounding` | `truncate_positive`, `truncate_negative`, `away_from_even`, `two_roundings` |
| 29A10 | Input mode | `input_default`, `input_preserve`, `input_positive`, `double_input`, `single_input` | `input_kept`, `input_sign` |
| 29A10 | Input and output are separate | `output_mode_reads`, `input_mode_writes` | `output_mode_no_read`, `input_mode_no_write` |
| 29A10 | Output mode | `output_preserve`, `output_kept`, `output_positive`, `single_output`, `single_output_kept` | `output_sign`, `output_choice` |
| 29A10 | `G_FCANONICALIZE` | `canonicalize_flush`, `canonicalize_default` | `canonicalize_kept` |
| 29A11 | One pair, different modes | `trip_f16_flush32`, and `trip_f16` in the default mode | `trip_f16_flush`, `trip_bf16_flush32` |

The operands of 29A10 are the least and the largest subnormal value and the least
normal value, with both signs.

`trip_f16_flush32` is correct because the `f32` value of each `f16` value is
normal. `trip_bf16_flush32` is wrong because `bf16` and `f32` have the same
subnormal range.

## Limits

- A conversion or `G_FCANONICALIZE` in a mode that is not the default one has
  theorems and an executor, but no function verdict from `gmir diff`: WAITS FOR 29-A.
- The exception flags, a dynamic rounding mode and a dynamic denormal mode have no
  semantics here.
- FP flags: [fast-math.md](fast-math.md). Vectors: WAITS FOR 2.9 D1.

## Commands

```sh
lake build
lake env lean tests/RegionFloatMode.lean
python3 -S -m unittest discover -s tests -p test_float_env.py
```
