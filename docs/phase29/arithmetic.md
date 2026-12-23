# Comparison, classes and basic arithmetic (29B01 to 29B09)

Declaration: [floats.py](../../integration/families/floats.py). Family page: [floats.md](../families/floats.md).
Expected results and status: [ledger.json](ledger.json). Cases: [float_arith_cases.py](../../tests/float_arith_cases.py).
The formats and the NaN rules are in [formats.md](formats.md).

| Part | File |
| --- | --- |
| Relations, classes, signs, `bf16` | [FPCompare.lean](../../GMIR/FPCompare.lean) |
| The tactic for these operations | [FPFold.lean](../../GMIR/FPFold.lean), [float_proof.py](../../integration/float_proof.py) |
| Rounding, arithmetic, square root | [FPArith.lean](../../GMIR/FPArith.lean) |
| An operation with two operands as a choice site | [FPArithSite.lean](../../GMIR/FPArithSite.lean) |
| Proof rules for a function | [FPArithRules.lean](../../GMIR/FPArithRules.lean) |
| Import and executor | [region_float.py](../../integration/region_float.py), [float_ops.py](../../integration/float_ops.py), [float_arith.py](../../integration/float_arith.py) |

The other part of batch B is in [fused.md](fused.md).

## Meaning

The model pin is `37a1706d0eac1774701a0a44d9fb4fa542f56fde`.

| Opcodes | Meaning | Lean |
| --- | --- | --- |
| `G_FCMP` | A function of the bits. Exactly one of equal, greater, less and unordered is true. The predicate is a set of these | `FPBits.orderBit`, `order_units` |
| `G_IS_FPCLASS` | A function of the bits. The mask is a set of ten classes | `FPBits.classBit` |
| `G_FCOPYSIGN` | The magnitude bits of the first operand and the sign bit of the second one. The two formats can differ | `copy_same`, `copy_narrow`, `copy_wide` |
| `G_FADD`, `G_FSUB`, `G_FMUL`, `G_FDIV` | One rounding of the exact result, to nearest with ties to even. A NaN operand or an invalid operation gives one of the NaN results of LangRef.md | `FPFormat.arith`, `arithRun` |
| `G_FSQRT` | The same for the square root. The root of −0 is −0. The root of a negative number is invalid | `FPFormat.root`, `rootRun` |

- The relations have the numbers EQ 1, GT 2, LT 4 and UNORDERED 8. The number of a predicate is the set of relations that give
  true. For example `oge` is 3 and `ult` is 12.
- The class bits are those of `llvm.is.fpclass`, from bit 0 for a signaling NaN to bit 9 for positive infinity.
- `order_units` proves that the relation of the bits is the order of the exact values. The two zeros are equal.
- `roundQuotient_nearest` and `rootProxy_order` prove that the selected value is a nearest one. `round_pack_half`,
  `round_pack_single` and `round_pack_double` prove that the rounding is the one of `FloatingFold`.
- `FPFormat.round_units` proves that each finite pattern is the rounding of its own value.
- `arithRun_nan_iff` and `rootRun_nan_iff` prove that the NaN results are exactly the set of LangRef.md, for each set of
  extra payloads.
- `add_zero_valid`, `sub_zero_valid`, `mul_one_valid` and `div_one_valid` prove that `x + -0`, `x - +0`, `x * 1` and `x / 1` can
  become `x`, for each format and each `x`.
- A division by zero has a result. It is no undefined behavior.
- A `bf16` operand of a comparison or of a class test becomes the upper half of an `i32` value. `class_bfloat` and
  `units_bfloat` prove that the class and the value stay the same.
- An `i32` result of `G_FCMP` is the zero extension of the `i1` result. LangRef does not give this value. It comes from
  `ZeroOrOneBooleanContent` in `SIISelLowering.cpp`, so it is valid for AMDGPU only, and for scalar `f16` and `f32` only.
  Each other result type that is not `i1` stops with `fp-comparison-result`.

| Operation | Special operands |
| --- | --- |
| `G_FADD`, `G_FSUB` | inf − inf is invalid. An exact zero from different signs is +0 |
| `G_FMUL` | 0 × inf is invalid |
| `G_FDIV` | 0/0 and inf/inf are invalid. x/0 is an infinity |
| `G_FSQRT` | The root of −0 is −0. The root of another negative value is invalid |

| Operation | Environment that it needs |
| --- | --- |
| Arithmetic and `G_FSQRT` | The default one: round to nearest even, subnormals preserved |
| `G_FCMP` | The default one. A mode that flushes inputs compares a subnormal value as zero |
| `G_IS_FPCLASS` | None. LangRef.md: it does not flush its operand |
| `G_FCOPYSIGN` | None. It is not a "floating-point math operation" |

An arithmetic operation is a choice site, as a conversion is. All readers of one result see the same bits, and two equal
operations can have two different NaN results. A comparison, a class test and a copied sign have no choice. A function that has
only these operations keeps the claim `GMIR.Program.Refines`.

`FPFormat.roundSign` uses `FloatingFold.roundQuotient`. `roundSign_eq` states that it is the rounding `FPFormat.round` of the
conversions. It adds the format as an argument, because `FloatingFold.pack` has no `bf16`. This checkout has no dependency on
lean-rj-arith. `isqrt` has the algorithm of `RjArith.Float.Exact.isqrt`. If a later stage adds the dependency, replace `isqrt`
with that definition.

## Rules

| Rule of a step `float` | Use |
| --- | --- |
| `fold` | An operation on two constants. The proof names one choice that each target has |
| `constant` | The same for `G_FSQRT` |
| `keep`, `keepLeft` | `x + -0`, `-0 + x`, `x - +0`, `x * 1`, `1 * x` and `x / 1` give `x`. For a NaN operand, LangRef permits the unchanged NaN |
| `newFold` | A new operation on two constants that has one number as its result |
| `twin` | A second equal operation repeats the choice of the first one |
| `old`, `new` | No later instruction needs the result |

Two operations with a partner are a step `site`. The strategy `float` ([float_proof.py](../../integration/float_proof.py))
proves the regions of the operations on bits. It runs after the bitwise tactic and the case split, so a statement that one of
them proves keeps its certificate. No rule reads the name of a case.

A refutation excludes each result of the source. The kernel runs the source with a variable for each free bit of a NaN
(`FPProgram.refutes`), so the answer holds for each set of extra payloads.

## Evidence

| ID | Proofs | Refutations | Examples of refutations |
| --- | --- | --- | --- |
| 29B01 | 10 | 18 | A removed `G_FNEG` for each class, the sign of the wrong operand |
| 29B02 | 41 | 38 | An ordered predicate for its unordered form, with a NaN on the left, on the right and on both sides |
| 29B03 | 3 | 2 | `x == x` as true, at a NaN |
| 29B04 | 19 | 24 | A mask without one of the ten classes |
| 29B05 | 14 | 10 | `x + +0` as `x`, at −0. `x - x` as 0, at infinity |
| 29B06 | 20 | 8 | `x * 0` as 0. A NaN outside the permitted set |
| 29B07 | 8 | 5 | `x / x` as 1. 1/3 with the truncated value. A trap after 1/0 |
| 29B08 | 12 | 5 | The root of an absolute value, at −4 |
| 29B09 | 9 | 3 | 1/3 with the pattern below the nearest one, in `f16`, `bf16` and `f64` |

A pair can belong to one ID only. Other pairs test arithmetic in larger functions: a chain, two readers, equal and dead
operations, and other code that also changes. Strict replay repeats each verdict.

[arith_site_cases.py](../../tests/arith_site_cases.py) has a second set of pairs.
[RegionArithSites.lean](../../tests/RegionArithSites.lean) has a function theorem for each arithmetic pair of it, about the
imported programs and for each `FPEnv`. [test_arith_sites.py](../../tests/test_arith_sites.py) compares the lists.

| Reference | Compared with |
| --- | --- |
| [float_reference.py](../../tests/float_reference.py), exact fractions | The arithmetic, the comparisons and the classes of the product. The square root for each pattern of `f16` and `bf16` |
| [float_model.py](../../tests/float_model.py), an executor of the MIR text | The expected verdict of each pair, for four targets |
| The Lean definitions, in the kernel | The Python functions, for boundary patterns and random ones, with each choice number |
| The arithmetic of the host processor: `HostArithmetic`, `HostRoot` and `HostCompare` in [test_arith_sites.py](../../tests/test_arith_sites.py) | The executor. It uses exact fractions, so the two have no common rounding code |

The host has no `bf16` and no `f16` arithmetic. The host reference calculates in binary64 and rounds once more. The significand
of binary64 has more than twice the bits of `f16`, `bf16` and `f32`, so the second rounding does not change a result. The NaN bits
of the host are not a reference. `test_nan_results` has the permitted sets from LangRef.md.

## Limits

These forms get no verdict.

- `x + y` and `y + x`. The set of extra NaN payloads can depend on the order of the operands, and the pin does not say more.
- An invalid operation with another quiet payload than zero. Only some targets have it.
- Another environment than the default one, for a comparison and for arithmetic (`fp-environment`). `G_IS_FPCLASS` and
  `G_FCOPYSIGN` do not need the environment.
- A flag on an arithmetic operation, a rewrite flag or `nsz` (`fp-flags`). [fast-math.md](fast-math.md) has the value flags of a
  comparison.
- An undef operand (`fp-undef-operand`), a type without a format (`fp-format-unknown`).
- Another environment than the default one, for a comparison and for arithmetic (`fp-environment`). The denormal modes of
  [floats.md](../families/floats.md) are for conversions and `G_FCANONICALIZE` only. `G_IS_FPCLASS` and `G_FCOPYSIGN` do not
  need the environment.
- A flag (`fp-flags`), an undef operand (`fp-undef-operand`), a type without a format (`fp-format-unknown`).
- `G_FMA`, `G_FMAD`, the minimum and maximum operations and the other operations of batch B (`unmodeled-opcode`).
  [fused.md](fused.md) has the theorems for them.
- Arithmetic in a function with floating-point lanes. [vectors-memory.md](vectors-memory.md) has the vector forms.
- The new side adds an operation that no old operation covers, and `gmir diff` finds no counterexample.
- An arithmetic operation in a function with a memory access (`unmodeled-opcode`), because a memory program has no
  floating-point site. A comparison there is a value, so it gets a verdict.
- `gmir verify FILE` does not use this family.
- `!fpmath` metadata has no form in MIR. A pass that uses it before the instruction selection is not visible here.

`WAITS FOR 29-Dcore`: the vector form of the case 29B02.i32, and the vector forms of each arithmetic opcode here (29D01).
`WAITS FOR 29-A`: other denormal modes. `WAITS FOR 29-C`: flags on arithmetic. `WAITS FOR 2.7`: a NaN test in a branch as a fact
for another block.
`WAITS FOR 29-Dcore`: the vector form of the case 29B02.i32, the vector forms of each opcode here (29D01), and other denormal modes
for a comparison and for arithmetic (`openForms` in the ledger). `WAITS FOR 29-C`: flags.

## Commands

```sh
lake build
lake env lean tests/RegionArith.lean
lake env lean tests/RegionArithSites.lean
PYTHONPATH=tests:region-core/tests python3 -B -S -m unittest test_region_arith test_arith_sites
```
