# Counts of bits

Declaration: [counts.py](../../integration/families/counts.py). Manual: [Instruction families](../families.md).

The result can have any width. A count that does not fit is truncated.

| Opcodes | Value |
| --- | --- |
| `G_CTPOP` | The number of ones |
| `G_CTLZ`, `G_CTTZ` | The number of leading or trailing zeros. A zero operand gives the width |
| `G_CTLZ_ZERO_POISON`, `G_CTTZ_ZERO_POISON` | The same, but a zero operand gives poison |
| `G_CTLS` | The number of bits below the sign bit that are equal to it |
