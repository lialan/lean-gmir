# Fused operations, minimum and maximum

This document gives the meaning of `G_FMA`, `G_FMAD` and the eight minimum and maximum
operations in the GMIR program model (Phase 2.9, B3, 29B10 to 29B13). The formats and
the NaN rules are in [formats.md](formats.md), and the basic arithmetic is in
[arithmetic.md](arithmetic.md).

| Part | File |
| --- | --- |
| `G_FMA` and `G_FMAD` | [FPFused.lean](../../GMIR/FPFused.lean) |
| Minimum and maximum | [FPExtreme.lean](../../GMIR/FPExtreme.lean) |
| The operations as choice sites | [FPFusedSite.lean](../../GMIR/FPFusedSite.lean) |
| Proof rules for a function | [FPFusedRules.lean](../../GMIR/FPFusedRules.lean) |
| Import and executor | [region_float.py](../../integration/region_float.py), [float_fused.py](../../integration/float_fused.py) |
| Evidence for 29B01 to 29B13 | [float_ledger.py](../../tests/float_ledger.py) |

## Status

Each of these operations can return a NaN, so it has a choice. A function with one of
them gets no verdict from `gmir diff`: WAITS FOR 2.6 C2. The theorems about complete
functions are in [RegionFused.lean](../../tests/RegionFused.lean).

## Fused operations

The model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.

| Operation | Source | Meaning |
| --- | --- | --- |
| `G_FMA` | `GenericOpcodes.td` line 1021, `llvm.fma` in `LangRef.md` | the exact `x * y + z` with one rounding |
| `G_FMAD` | `GenericOpcodes.td` line 1030: "the same result as the separately rounded operations, unlike G_FMA" | `G_FMUL`, then `G_FADD` |

`G_FMAD` has the NaN choices of its two operations. `fmadRun_iff` proves that its
results are exactly the results of the two instructions.

`G_FMA` and `G_FMAD` in `bf16` are a gap (`fp-rounding-unknown`). The text about the
default environment in `LangRef.md` names the IEEE formats, and `bf16` is not one of them.

`CombinerHelper::matchConstantFoldFMA` folds the two opcodes with one rounding. For
`G_FMAD` this result is different from the definition. The case `fold_fmad_fused` is
the refutation.

## Minimum and maximum

A number is an operand that is not a NaN.

| Operation | One quiet NaN | One signaling NaN | Two NaNs | −0 and +0 |
| --- | --- | --- | --- | --- |
| `G_FMINNUM`, `G_FMAXNUM` | the number | open | a NaN | open |
| `G_FMINNUM_IEEE`, `G_FMAXNUM_IEEE` | the number | a quiet NaN | a quiet NaN | −0 is less |
| `G_FMINIMUM`, `G_FMAXIMUM` | a NaN | a NaN | a NaN | −0 is less |
| `G_FMINIMUMNUM`, `G_FMAXIMUMNUM` | the number | the number | a NaN | −0 is less |

The position of the NaN has no effect on the kind of the result.

### Open points of `G_FMINNUM` and `G_FMAXNUM`

The sources of the pin do not agree.

| Source | Signaling NaN and a number | −0 and +0 |
| --- | --- | --- |
| `GenericOpcodes.td` line 915 | the number | either one |
| `llvm.minnum` in `LangRef.md` | a NaN or the number | −0 is less |
| `APFloat::minnum`, the constant folder | a quiet NaN | −0 is less |

The model selects none of them. `FPEnv.signaling` and `FPEnv.zeros` are the two open
points. A claim must hold for each value of the two. A refutation must also hold for
each value. If the answer depends on the value, there is no verdict. The case has the
expected result `None`, and Lean proves the two sides of the difference.

## Rules

| Theorem | Statement |
| --- | --- |
| `fmad_split_valid` | `G_FMAD` can become `G_FMUL`, then `G_FADD` |
| `fmad_fuse_valid` | the other direction, if the product has no other use |
| `fmad_shared_valid` | `G_FMAD` next to the same `G_FMUL` can become `G_FADD` of the product |
| `fused_keep_valid` | `x * 1 + -0` can become `x`, for each `x` |
| `fused_exact_valid`, `fold_fused_valid`, `fold_extreme_valid` | constants |
| `number_valid` | `minimumnum` can take the place of `minnum`. `LangRef.md` names this refinement |
| `extreme_self_valid` | the minimum of `x` and `x` is `x`. This is wrong for the IEEE operations |

Each rule holds for each format in which the import accepts the operation, for each
operand and for each `FPEnv`.

## A product with a second use

The observation is the pair (product, sum). `G_FMUL` with `G_FADD` cannot become
`G_FMUL` with `G_FMAD`, although the sum alone is correct. For a signaling NaN the new
function can return a quiet product and a signaling sum. In the old function the sum
uses the product, so a quiet product gives a quiet sum.

| Case | Sum alone | Pair |
| --- | --- | --- |
| `shared_split` | correct | proved |
| `shared_fuse_fmad` | correct | refuted, with a signaling NaN |
| `shared_fuse_fma` | wrong | refuted, with the operands of 29B10 |
| `shared_drop` | correct | refuted: the sum is at the place of the product |

## Expected results

[fused_cases.py](../../tests/fused_cases.py) has the MIR. The expected results were written
from the texts of the pin before the first run. The first run of the executor agreed
with each of them. The observation is always the bits of the results. No conclusion uses a comparison
of values.

| ID | Pairs | Result |
| --- | --- | --- |
| 29B10 | `fuse_to_fma`, `fuse_to_fma_f64`, `split_fma` | refuted. The `f32` operands are 1 + 2⁻²³, 1 − 2⁻²³ and −1. The results are +0 and −2⁻⁴⁶ |
| 29B11 | 13 pairs | `G_FMAD` and the two instructions: proved in each direction. `G_FMA` and `G_FMAD`: refuted in each direction, and proved for the exact operands 2, 3 and 4 |
| 29B12 | 104 pairs | each ordered pair of different operations (56), and six pairs for each operation |
| 29B13 | 4 pairs | see the table above |

Of the 56 replacements, 2 are proved and 4 depend on the open points. The other 50 are
refuted, each with a pair of operands: (1, 2) for a changed direction, and (quiet NaN, 1)
or (signaling NaN, 1) for a changed NaN rule.

## Evidence

[float_ledger.py](../../tests/float_ledger.py) has one row for each ID. It keeps four kinds
of evidence apart: production verdicts, theorems about imported functions, theorems
about mathematics, and tests against an independent reference. `Ledger` in
[test_region_fused.py](../../tests/test_region_fused.py) tests that each name exists.

| Reference | Operands |
| --- | --- |
| `fmaf` of the C library for `f32`, `math.fma` for `f64` | boundary patterns, random operands, and sums that cancel |
| Exact product, sum rounded to odd, then `f16` | the same |
| Two operations of the host processor for `G_FMAD` | the same |
| Host comparison of values and signs for minimum and maximum | pairs of boundary patterns and random patterns, in each format |
| A table from the texts of the pin for NaN operands | a quiet and a signaling NaN in the two positions, and two NaNs in the two orders |

A second test compares the Lean functions with the executor.

## Limits

- Function verdicts and strict replay for these operations: WAITS FOR 2.6 C2.
- Other denormal modes: WAITS FOR 2.9 A3. FP flags, also `contract`: [fast-math.md](fast-math.md).
  Vectors: [vectors-memory.md](vectors-memory.md).
- `G_FMA` and `G_FMAD` in `bf16`: WAITS FOR a source, 29G.
- `min(x, y)` and `min(y, x)` have no verdict, for the reason that arithmetic.md gives
  for `x + y`.

## Commands

```sh
lake build
lake env lean tests/RegionFused.lean
python3 -B -S -m unittest discover -s tests -p test_region_fused.py
```
