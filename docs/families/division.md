# Division and remainder

Declaration: [division.py](../../integration/families/division.py). Manual: [Instruction families](../families.md).

| Opcodes | Value |
| --- | --- |
| `G_UDIV`, `G_SDIV` | The quotient, rounded toward zero. `exact` gives poison if there is a remainder |
| `G_UREM`, `G_SREM` | The remainder. It has the sign of the dividend |
| `G_UDIVREM`, `G_SDIVREM` | Both results from one evaluation |

A zero divisor, a poison divisor and a signed overflow are immediate undefined behavior.
The strategy `division` uses `GMIR/DivisionFolds.lean`. The step `narrowDiv` proves a division in a narrower type.
[Division](../phase26/divisions.md) has the exceptional operands and the sources.
