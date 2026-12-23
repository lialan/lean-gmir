# Comparisons and select

Declaration: [compare.py](../../integration/families/compare.py). Manual: [Instruction families](../families.md).

| Opcodes | Value |
| --- | --- |
| `G_ICMP` | One bit for ten predicates. The predicate is a part of the operation key: `G_ICMP:eq`. `samesign` gives poison for operands with different signs |
| `G_UCMP`, `G_SCMP` | -1, 0 or 1. The result has two bits or more |
| `G_SELECT` | One of two values. Only the condition and the selected value can give poison |

The flag `unpredictable` of `G_SELECT` is about speed only, so it does not change the value (LangRef.md).
A comparison result or a condition with more than one bit is in [truths](truths.md).
[Control flow](../phase26/control.md) has the poison rules of `G_SELECT`.
