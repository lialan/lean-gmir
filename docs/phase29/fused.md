# Fused operations, minimum and maximum, and products with two uses (29B10 to 29B13)

Declaration: [floats.py](../../integration/families/floats.py). Family page: [floats.md](../families/floats.md).
Expected results and status: [ledger.json](ledger.json). Evidence for 29B01 to 29B13:
[float_ledger.py](../../tests/float_ledger.py). Cases: [float_wide_cases.py](../../tests/float_wide_cases.py) and
[float_minmax_cases.py](../../tests/float_minmax_cases.py).
The first part of batch B is in [arithmetic.md](arithmetic.md).

## Meaning

| Opcodes | Meaning | Lean |
| --- | --- | --- |
| `G_FMA` | The exact `x * y + z` with one rounding | `FPFormat.fused`, `fmaRun` |
| `G_FMAD` | `G_FMUL` and then `G_FADD`: two roundings, and two NaN choices | `fmadRun`, `fmad_steps` |
| `G_FMINNUM`, `G_FMAXNUM` | One quiet NaN and a number give the number. A signaling NaN and two different zeros are open points | `extremeRun`, rule `num` |
| `G_FMINNUM_IEEE`, `G_FMAXNUM_IEEE` | One quiet NaN and a number give the number. A signaling NaN gives a quiet NaN | rule `ieee` |
| `G_FMINIMUM`, `G_FMAXIMUM` | Each NaN gives a NaN | rule `propagate` |
| `G_FMINIMUMNUM`, `G_FMAXIMUMNUM` | One NaN and a number give the number, also for a signaling NaN | rule `number` |

- The meaning of `G_FMAD` comes from GenericOpcodes.td ("the same result as the separately rounded operations") and from
  `LegalizerHelper::lowerFMad`, not from its name. The importer writes the two sites, and the product has a register of its own.
  `fmad_steps` proves that these two sites have exactly the results of `fmadRun`.
  The two sites stay one MIR instruction: a register without a value has one value for all three operands, and a rewrite flag
  of the `G_FMAD` is on both sites, as in `lowerFMad`.
- `fmad_steps` has one register state for the two sites. A register of `IMPLICIT_DEF` has no value, and each instruction that reads
  it makes a choice ([choices.md](../phase26/choices.md)). `G_FMAD` is one instruction, so its sum reads the value that its product
  selected (`ChoiceProgram.uses` in [region_choice.py](../../integration/region_choice.py)). `G_FMUL` and `G_FADD` are two instructions
  with two choices. Thus `x * -1 + x` as `G_FMAD` is a zero or a NaN, and the two instructions can also give 1.
- Two NaN operands give a NaN, for each of the eight operations (`extremeRun_both_iff`, `extremeRun_isNaN`).
- Without `nsz`, −0 is less than +0, except for the open point (`FPFormat.pick_zeros`).
  See [signed zeros in extrema](fastmath.md#signed-zeros-in-extrema) for the flagged forms.

### Open points of the pin

[forms.json](forms.json) has the sources. `FPEnv` has one parameter for each point, so a proof and a refutation hold in each
reading. If the answer depends on the reading, there is no verdict.

| Point | Readings | `FPEnv` | A pair without a verdict |
| --- | --- | --- | --- |
| `bf16-fused` | `G_FMA` in `bf16` has one rounding, or two through `f32` | `doubled` | `0x3f88 * 0x3f88 + 0x2180` as `0x3f91`, and the same as `0x3f90` |
| `minnum-zero` | `G_FMINNUM` of −0 and +0 gives −0, or each zero | `zeros` | The same as +0 |
| `minnum-snan` | A signaling NaN and a number give the number, or also a NaN | `signaling` | The same as a NaN |
| `flush-minmax` | A minimum or maximum operation obeys a denormal mode, or not | `flushed` | The minimum of a subnormal value and 1 in the mode `preservesign`, as this value, and the same as a zero |

`FPWide.outcomes` lists the results for all readings together, and `FPWide.run_outcome` proves that each environment has one of
them. The rules and the refutation test use only this list.

### Denormal modes of the minimum and maximum operations

`extremeIn` (`GMIR/FPExtremeMode.lean`) has the input mode and the output mode of the operand format. The key of the operation names
them, as in `G_FMINNUM:f32:preservesign:preservesign`, so they are a part of the program and of the claim.

| `flushed` | Operand | Result |
| --- | --- | --- |
| true, the text of LangRef.md | A subnormal value is read as a zero (`Flush.input`) | A subnormal value can become a zero (`Flush.output`) |
| false, the instructions before GFX9 | The bits | The bits |

- If no operand and no result is subnormal, the two readings agree (`extremeIn_other`). The default mode is `extremeRun`
  (`extremeIn_ieee`).
- With the input mode `ieee`, each reading can keep a subnormal value, so a proof of this value is possible. A proof of a zero is not.
- `relax` is correct in each mode and in each reading (`relaxIn_results`).
- The base pair of `denormal_fpenv` is for `f16` and `f64`, and the `float:` pair is for `f32`.

## Rules

| Rule of a step `float` | Use | Lean |
| --- | --- | --- |
| `foldWide` | An old operation on constants. The proof names one choice that each target and each reading has | `constant₃` |
| `newFold` | A new operation on constants, if it has one number as its result for each target, choice and reading | `newConstant₂`, `newConstant₃` |
| `relax` | `G_FMINNUM` becomes `G_FMINIMUMNUM`, and `G_FMAXNUM` becomes `G_FMAXIMUMNUM` | `relax₃`, `relaxIn₃` |
| `sameOperands` | The minimum or maximum of `x` and `x` becomes `x`, except for the IEEE operations | `same₃` |
| `fusedKeep`, `fusedKeepLeft` | `fma x, 1, -0` and `fma 1, x, -0` become `x` | `keep₃` |
| `twin`, `old`, `new` | As for the other arithmetic | `twin₃`, `old₃`, `new₃` |

An operation with a partner is a step `site` (`site₃`). `G_FMAD` uses the rules of its two sites. No rule reads the name of a case.

## Evidence

Function evidence is a verdict of `gmir diff` for a complete function, and strict replay repeats each verdict. A theorem or a
comparison with a reference is mathematical evidence. It is never counted as a function.

| ID | Functions: proofs | Functions: refutations | Functions: no verdict | Mathematical evidence |
| --- | --- | --- | --- | --- |
| 29B01 to 29B09 | See [arithmetic.md](arithmetic.md) | | | See there |
| 29B10 | 0 | 16 | 0 | `fused_values`: +0 and −2⁻⁴⁶. `overflow_values`, `fused_mul`, `fused_add` |
| 29B11 | 18 | 10 | 2 | `fmadRun_iff`, `fmad_steps`, `equal_values`, `bfloat_values`, `fmaRun_nan_iff` |
| 29B12 | 106 | 133 | 16 | `pick_units`, `pick_zeros`, `extremeRun_one`, `extremeRun_nan_iff`, `relax_results` |
| 29B13 | 2 | 4 | 0 | None. The two sites of `fmad_steps` |

- 29B10 has each pair in `f16`, `bf16`, `f32` and `f64`, with free operands and with the constants of the ledger. In `f32` they
  are 1 + 2⁻²³, 1 − 2⁻²³ and −1.
- 29B12.pairs: 56 ordered pairs of different operations. 50 are refuted, and 2 are the refinements. The other 4 depend on an open
  point: `G_FMINNUM` to `G_FMINNUM_IEEE`, `G_FMINIMUMNUM` to `G_FMINNUM`, and the same for the maximum. `ieee_differs` and
  `num_differs` give a distinguishing input in one reading. `ieee_replaces` and `num_replaces` prove that the replacement is
  correct in another reading, for all operands. These theorems are in [RegionFused.lean](../../tests/RegionFused.lean).
- The two parameters `zeros` and `signaling` are independent, so the model has more readings than the pin has sources. The reading of
  `num_replaces` has ordered zeros and a number for a signaling NaN, and no source has the two together. Each source separates
  `G_FMINIMUMNUM` and `G_FMINNUM`: GenericOpcodes.td by the zeros (`num_differs`), and LangRef.md by a signaling NaN
  (`num_differs_ordered`). The product is more careful than the sources here, and it gives no verdict.
- 29B13: with `G_FMA` in place of the sum, the product stays the same and the sum is another number (`second_use`). If the sum is
  correct and the product is lost, the pair is also refuted (`second_use_lost`). A `G_FMAD` next to an equal `G_FMUL` can read the
  shared product (`both`). The opposite is wrong: two products can have two different NaN results (`both_opposite`).

Other pairs test special values, equal and dead operations, chains and forms without a meaning. The table has 417 pairs.

`float_minmax_cases.py` has 178 more pairs. They are not in the table above.

| Pairs | Proofs | Refutations | No verdict |
| --- | --- | --- | --- |
| Minimum and maximum in a denormal mode | 52 | 50 | 53 depend on `flush-minmax`, and 10 have no meaning (see the limits) |
| The same function in the default mode | 1 | 0 | 0 |
| `G_FMA` and `G_FMAD` in a denormal mode | 2 | 0 | 0 |
| `G_FMAD` with a register of `IMPLICIT_DEF` | 7 | 0 | 3 (`nondeterministic-value`) |

Each of the eight operations has a proof, a refutation and an open pair in a mode.

| Reference | Compared with |
| --- | --- |
| [float_reference.py](../../tests/float_reference.py), exact fractions | `G_FMA` with one rounding, for each format |
| [float_model.py](../../tests/float_model.py), an executor of the MIR text | Each result in each reading, and the expected verdict of each pair |
| `fmaf` of the C library for `f32`, `math.fma` for `f64`, and an exact product with a sum rounded to odd for `f16` | `G_FMA`, and two operations of the host processor for `G_FMAD` |
| Host comparison of values and signs, and a table from the texts of the pin for NaN operands | The minimum and maximum operations of the executor, in each format and each reading |
| The executor of [region_float.py](../../integration/region_float.py), also with extra NaN payloads | The expected verdict of each pair |
| The Lean definitions, in the kernel | The fixed readings and choices in `site_cases`. The earlier generated comparisons are archived. |
| The MachineVerifier of `llc` | Both sides of each pair, also of the pairs with another environment. `run_legal` in [float_verdicts.py](../../tests/float_verdicts.py) checks the text itself before `gmir diff` reads it. The function and its entry block declare each live-in |

## Limits

These forms get no verdict.

- `G_FMA` and `G_FMAD` of `bf16` in non-default modes (`fp-environment-open`).
  For other formats, `G_FMA` rounds once and `G_FMAD` allows a separate flush at each rounding.
  See [flags](fastmath.md) for restrictions on rewrites and [vectors and memory](vectors-memory.md) for lane semantics.
- A minimum or maximum operation of `bf16`, if a mode of `bf16` or `f32` is not the default one
  (`fp-environment-open`). The path depends on the operation and on the target, as [forms.json](forms.json) shows:
  - `G_FMINNUM`, `G_FMAXNUM`, `G_FMINIMUMNUM` and `G_FMAXIMUMNUM` are a packed `bf16` operation on a target with
    `hasBF16PackedInsts`. On another target they are `G_FPEXT`, the operation in `f32` and `G_FPTRUNC`, and each step has its own
    flush. The definition for one operation does not have each result of these three steps.
  - `G_FMINIMUM` and `G_FMAXIMUM` have a lowering of their own on a target with `hasVOP3PInsts` and without
    `hasIEEEMinimumMaximumInsts`. The other targets have no complete path.
  - `G_FMINNUM_IEEE` and `G_FMAXNUM_IEEE` have no complete path.

  `G_FCANONICALIZE` of `bf16` has a limit of the same kind.
- General split and fusion of `G_FMAD` when the product and sum read the same `IMPLICIT_DEF` remain limited.
  Two instructions can select different values. One instruction shares the choice.
  For the [four F29-102 cases](acceptance.md#shared-source-choice), a bound on the rounded square
  and sum refutes replacement by −1. This covers scalar and two-lane f32 in both tested environments.
- `fma x, 1, z` and `x + z`, and operands in another order. The set of extra NaN payloads can depend on the opcode and on the order.
- An undef operand (`fp-undef-operand`), and a type without a format (`fp-format-unknown`).
- A memory proof requiring selection of a flagged result across sites.
- `gmir verify FILE` does not use this family.

`CombinerHelper::matchConstantFoldFMA` folds `G_FMA` and `G_FMAD` with one rounding. For `G_FMAD` this result is different from the
definition. The case `fmad_folded_as_fma` is the refutation.

A claim is about one execution context, as in [verification-scope.md](../verification-scope.md).

## Commands

```sh
lake env lean tests/RegionFused.lean
PYTHONPATH=tests:region-core/tests python3 -B -S -m unittest test_region_fused test_float_minmax
```
