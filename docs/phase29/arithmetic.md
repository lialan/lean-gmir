# Floating-point comparison, classes and basic arithmetic

This document gives the meaning of the sign operations, the comparisons, the class
test and the basic arithmetic in the GMIR program model (Phase 2.9, B1 and B2,
29B01 to 29B09). The formats and the NaN rules are in [formats.md](formats.md).

| Part | File |
| --- | --- |
| Relations, classes, signs, `bf16` | [FPCompare.lean](../../GMIR/FPCompare.lean) |
| The tactic for these operations | [FPFold.lean](../../GMIR/FPFold.lean), [float_proof.py](../../integration/float_proof.py) |
| Rounding, arithmetic, square root | [FPArith.lean](../../GMIR/FPArith.lean) |
| An operation with two operands as a choice site | [FPArithSite.lean](../../GMIR/FPArithSite.lean) |
| Proof rules for a function | [FPArithRules.lean](../../GMIR/FPArithRules.lean) |
| Import and executor | [region_float.py](../../integration/region_float.py), [float_ops.py](../../integration/float_ops.py) |

## Status

| Function | `gmir diff` and strict replay |
| --- | --- |
| It has only `G_FCMP`, `G_IS_FPCLASS`, `G_FCOPYSIGN`, the other bit operations and integer operations | `PROVED` or `REFUTED`, by the function theorem |
| It has `G_FADD`, `G_FSUB`, `G_FMUL`, `G_FDIV` or `G_FSQRT` | no function verdict: WAITS FOR 2.6 C2 |

An arithmetic operation has a choice, because it can return a NaN. The function
theorems for these operations are in [RegionArith.lean](../../tests/RegionArith.lean).
They are about the imported programs, for each `FPEnv`.

## Operations without a choice

The model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.

`G_FCMP` has a relation of two values: EQ 1, GT 2, LT 4 or UNORDERED 8. The number of
a predicate is the set of relations that give true. For example `oge` is 3 and `ult`
is 12. The relation is UNORDERED if one operand is a NaN, and the two zeros have the
relation EQ. `order_units` proves that the relation of two finite values is the
relation of their exact values.

`G_IS_FPCLASS` tests the class bits of `llvm.is.fpclass`, from bit 0 for a signaling
NaN to bit 9 for positive infinity. `G_FCOPYSIGN` changes the sign bit only. Its
operands can have different formats.

| Operation | Environment that it needs |
| --- | --- |
| `G_FCMP` | the default one. A mode that flushes inputs compares a subnormal value as zero |
| `G_IS_FPCLASS` | none. `LangRef.md` line 26843: it does not flush its operand |
| `G_FCOPYSIGN` | none. It is not a "floating-point math operation" |

The primitives of `FPBits` select a format by its width, so they have no `bf16`. The
import writes a `bf16` operand of `G_FCMP` or `G_IS_FPCLASS` as the upper half of an
`i32` value. `class_bfloat` and `units_bfloat` prove that the class and the value stay
the same.

The result of `G_FCMP` and `G_IS_FPCLASS` must be `i1`. For another result type the
value for true depends on the target, and the import stops with
`fp-comparison-result`.

## Arithmetic

The environment is the default one: round to nearest even, subnormals preserved. The
result is the exact result with one rounding.

| Operation | Special operands |
| --- | --- |
| `G_FADD`, `G_FSUB` | inf − inf is invalid. An exact zero from different signs is +0 |
| `G_FMUL` | 0 × inf is invalid |
| `G_FDIV` | 0/0 and inf/inf are invalid. x/0 is an infinity. No division is undefined behavior |
| `G_FSQRT` | the root of −0 is −0. The root of another negative value is invalid |

An invalid operation, and an operation on a NaN, returns a NaN. `arithRun_nan_iff` and
`rootRun_nan_iff` prove that the possible results are the set of `LangRef.md`, "Behavior
of Floating-Point NaN values": the preferred NaN, each NaN operand, its quiet form, and
an extra payload of the target. The sign is free.

| Theorem | Statement |
| --- | --- |
| `roundQuotient_nearest` | the selected integer is nearest, and an equal distance gives an even one |
| `FPFormat.round_units` | each finite pattern is the rounding of its own value |
| `rootProxy_order` | the integer proxy of a square root has the order of the real root at each limit |
| `round_pack_half`, `round_pack_single`, `round_pack_double` | the rounding is that of `FloatingFold.pack` |
| `add_zero_valid`, `sub_zero_valid`, `mul_one_valid`, `div_one_valid` | `x + -0`, `x - +0`, `x * 1` and `x / 1` can become `x`, for each format and each `x` |

`FPFormat.roundSign` uses `FloatingFold.roundQuotient`. `roundSign_eq` states that it is the rounding
`FPFormat.round` of the conversions. It adds the format as an argument,
because `FloatingFold.pack` has no `bf16`. This checkout has no dependency on
lean-rj-arith. `isqrt` has the algorithm of `RjArith.Float.Exact.isqrt`. If a later stage
adds the dependency, replace `isqrt` with that definition.

## Expected results

The tables were written from `LangRef.md` before the first run.
[float_arith_cases.py](../../tests/float_arith_cases.py) has the MIR. The observation is
always the bits of the result, not a comparison of values.

| ID | Pairs | Proved | Refuted |
| --- | --- | --- | --- |
| 29B01 | `copysign_*`; the pairs of `float_site_cases.py` for `G_FNEG` and `G_FABS` | the lowering to masks for equal and different widths, `copysign x, x` | a removed or inverted sign, the wrong half of an `f64` sign |
| 29B02 | `swap_*`, `not_*`, `unordered_*`, `negated_operands`, `zero_operand` | exchanged operands and the inverse for each predicate, −0 as +0 | an ordered predicate as an unordered one, one changed relation, an integer test for zero |
| 29B03 | `self_*` | `oeq x, x` as `ord x, x`, and as true if `x` is not a NaN | `oeq x, x` as true |
| 29B04 | `class_*` | NaN and zero tests, a union, an inverse, a negated operand | each of the ten masks without one class |
| 29B05 | `add_*`, `sub_*`, `cancel_f16` | `x + -0`, `x - +0` | `x + +0` at −0, `x - x` as 0 at infinity |
| 29B06 | `mul_*`, `fold_mul_*` | `x * 1`, an overflow, an underflow to −0 | `x * 0` as 0 at infinity and at −1 |
| 29B07 | `div_*`, `fold_div_neg_zero`, `fold_third`, `truncated_two_thirds`, `reciprocal_f16` | `x / 1`, 1/−0 as −inf, 1/3 | `x / x` as 1 at 0, 1/0 as undefined, `x / 3` as a product |
| 29B08 | `sqrt_of_abs`, `fold_sqrt_*` | the root of 2 and of −0 | the root of an absolute value at −4 |
| 29B09 | `add_values`, `mul_values`, `div_values`, `root_values` | exact and rounded results in each format | |

For 29B03 the test for a NaN is a `G_ORDERED` comparison with a `G_SELECT`. A test in a
branch needs the path facts of 2.7.

## Independent references

`HostArithmetic`, `HostRoot` and `HostCompare` in
[test_region_arith.py](../../tests/test_region_arith.py) compare the executor with the
arithmetic of the host processor. The executor uses exact fractions, so the two have no
common rounding code. A second test compares the Lean functions with the executor, and
`FloatingFold.binary` with both.

| Test | Operands |
| --- | --- |
| Square root of `f16` | each of the 65536 patterns |
| Square root of `bf16` | each nonnegative pattern, and four negative ones |
| Square root of `f32` and `f64` | boundary patterns and random ones |
| Add, subtract, multiply, divide in each format | each pair of boundary patterns, and 2500 random pairs |

The host has no `bf16` and no `f16` arithmetic. The reference calculates in binary64 and
rounds once more. The significand of binary64 has more than twice the bits of `f16`,
`bf16` and `f32`, so the second rounding does not change a result. The NaN bits of the host
are not a reference. `test_nan_results` has the permitted sets from `LangRef.md`.

## Limits

- Function verdicts and strict replay for arithmetic: WAITS FOR 2.6 C2.
- A NaN test in a branch as a fact for another block: WAITS FOR 2.7.
- Other denormal modes for arithmetic and `G_FCMP`: WAITS FOR 2.9 A3. FP flags: [fast-math.md](fast-math.md).
  Vectors: [vectors-memory.md](vectors-memory.md). `G_FMA`, `G_FMAD` and the minimum and maximum operations: [fused.md](fused.md).
- `x + y` and `y + x` have no verdict. The set of extra NaN payloads can depend on the
  operands in their order, and the pin does not say that it is symmetric.
- `!fpmath` metadata has no form in MIR. A pass that uses it before the instruction
  selection is not visible here.

## Commands

```sh
lake build
lake env lean tests/RegionArith.lean
python3 -S -m unittest discover -s tests -p test_region_arith.py
```
