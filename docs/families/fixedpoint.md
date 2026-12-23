# Fixed point

Declaration: [fixedpoint.py](../../integration/families/fixedpoint.py). Manual: [Instruction families](../families.md).

| Opcodes | Value |
| --- | --- |
| `G_SMULFIX`, `G_UMULFIX` | The product divided by 2^scale. LLVM gives no value if the result does not fit |
| `G_SMULFIXSAT`, `G_UMULFIXSAT` | The same, limited to the type |
| `G_SDIVFIX`, `G_UDIVFIX` | The dividend times 2^scale, divided by the divisor. LLVM gives no value if the result does not fit |
| `G_SDIVFIXSAT`, `G_UDIVFIXSAT` | The same, limited to the type |

The immediate is the scale. A product with the scale 0 is exact, so only this form is an operation of the table. Each
other form has a rounding direction (`Operation.rounding`), and `region_choice.py` gives it a choice site. A scale outside
the limits of the IR verifier is `fixed-point-scale`. A zero divisor is immediate undefined behavior, and so is a quotient
that does not fit, if the operation does not saturate. `traps.py` does not write this condition into a local statement.

The strategy `ranges` uses `GMIR/RangeFolds.lean`. [Fields and fixed point](../phase27/fields-and-fixed-point.md) has the
sources and the range that a function claim needs.
