# Counts of bits

Declaration: [counts.py](../../integration/families/counts.py). Manual: [Instruction families](../families.md).

The result can have any width that holds the largest count of a defined input: `N` for a source of `N`
bits, and `N - 1` for `G_CTLS` and the two `ZERO_POISON` opcodes. LLVM does not say what a count that does
not fit gives. A function with such a type is `UNSUPPORTED` (`AMB.COUNT_NARROW` in the
[inventory](../phase26/coverage.json)).

| Opcodes | Value |
| --- | --- |
| `G_CTPOP` | The number of ones |
| `G_CTLZ`, `G_CTTZ` | The number of leading or trailing zeros. A zero operand gives the width |
| `G_CTLZ_ZERO_POISON`, `G_CTTZ_ZERO_POISON` | The same, but a zero operand gives poison |
| `G_CTLS` | The number of bits below the sign bit that are equal to it |
