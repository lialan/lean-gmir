# Dynamic bit fields and fixed point

This document gives the rules, the owner of each rule, and the limits of the verdicts for `G_UBFX`,
`G_SBFX` and the eight fixed-point operations.

| Form | Function model | Verdict |
|---|---|---|
| `G_UBFX`, `G_SBFX` with constants in the range | `Expr.bfx` | PROVED or REFUTED |
| `G_UBFX`, `G_SBFX` with constants outside the range | None (`bitfield-range`) | None |
| `G_UBFX`, `G_SBFX` with an operand from a register | `Expr.field` | PROVED or REFUTED if all readings agree |
| `G_[SU]MULFIX`, `G_[SU]MULFIXSAT` with the scale 0 | `Expr.fix` | PROVED or REFUTED if all readings agree |
| Each other legal scale, and each fixed-point division | `Expr.fix` with a choice site for the rounding direction, in `ChoiceProgram` | None (`fixed-point-rounding`). A verdict needs the two readings of `edge` |
| An illegal scale | None (`fixed-point-scale`) | None |

## Bit fields

`GMIR/BitRange.lean` defines `dynamicField`. The source and the result have one width. The offset and
the size have one other width. GenericOpcode.md, "G_SBFX, G_UBFX", gives this range, with unsigned values:

    0 <= lsb < lsb + width <= source bitwidth

- The range check uses natural numbers. Thus a sum that wraps in the operand width is outside the range.
- A size of zero is outside the range.
- In the range, `dynamicField` is the existing `bitField`, so the field rule has one owner.

## Fixed point

`GMIR/FixedPoint.lean` defines the eight operations. The scale `s` is the number of fraction bits. The exact
result, in units of the last place, is `x * y / 2^s` for a multiplication and `x * 2^s / y` for a division.

| Rule | Source in the pin |
|---|---|
| The scale is less than the width if signed, and at most the width if unsigned | Verifier.cpp:7011-7033 |
| An inexact result is rounded up or down. The direction is unspecified | LangRef.md:19744, 19797, 19848, 19911, 19972, 20025, 20077, 20137 |
| Without saturation, a result that does not fit is undefined behavior | LangRef.md:19748, 19801, 19976, 20029 |
| A zero divisor is undefined behavior, also with saturation | LangRef.md:19976, 20029, 20085, 20145 |

The permitted set is each integer that differs from the exact result by less than one unit. `within_unit`
states that this set is the floor and the ceiling. Each execution takes one direction. All uses of the result
read the same value. The model never selects a direction for the user:

- With the scale 0 a product is exact, and `FixOp.value_scale_zero` proves that the direction does not count.
- Each other form gets a choice site, also when a specific quotient is exact.

## Points that the pin does not decide

1. GenericOpcode.md:1139 lists the generic opcodes as "Unlisted". The rules come from the intrinsics.
2. `MachineVerifier.cpp` has no check for the scale. Only the IR verifier limits it. A larger scale gets no verdict.
3. The pin does not say what a field outside its range does.
4. `smul.fix` and `umul.fix` are `IntrSpeculatable` (Intrinsics.td:1816-1824), but LangRef.md gives them
   undefined behavior. The two statements do not agree.
5. If only one of the floor and the ceiling fits, the pin does not say if the result fits. The parameter `edge`
   selects the reading. A `ChoiceProgram` verdict must hold for the two values of `edge`.
6. LangRef.md:19934 gives 7 for `umul.fix.sat.i4(2, 4, 0)`. LangRef.md:19915 clamps to the largest unsigned
   value, which is 15, so the rule gives 8. The rule applies.

## Verdicts for operations without a result (points 3 and 4)

The Lean model gives poison. The other reading is immediate undefined behavior.
`integration/region_partial.py` permits a function verdict only if the readings agree. It can only remove a
verdict.

- PROVED: each such operation of the new side has the operands of one on the old side, in the same step of the
  composition. Thus the new side has a result in each execution where the old side has one.
- REFUTED: on the input of the counterexample, each such operation of the old side has a result. A field on the
  new side must also be in its range.

The search prefers a counterexample that has this property (`decisive` in region_program.py).

If this condition is false, the reason is `unspecified-result`. For example, the replacement of a dynamic field
by its shifts is PROVED, and the opposite replacement has no verdict.

A local statement with such an operation starts with the line `partial results`. A text without this line is
unsupported.

## Tests

    python3 tests/test_bcore_semantics.py
    python3 tests/test_fields.py
    python3 tests/test_fixed_point.py

- `test_bcore_semantics.py` has the oracle: exact fractions and lists of bits. It compares the Lean definitions
  with the oracle for all operands and legal scales at small widths, and for samples at widths up to 128.
- `Production` in the other two files runs the pairs of `field_cases.py` and `fixed_cases.py` through
  `gmir diff` and strict replay.
- `Choices` and `Lean` in `test_fixed_point.py` cover the inexact forms at four bits. They compare all behaviors
  with the oracle, and the kernel checks a refutation of each wrong pair. This is model evidence. It is not a
  function verdict of `gmir diff`.

The finite checks supplement the theorems. They do not replace them.
