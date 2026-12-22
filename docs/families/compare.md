# Comparisons and select

Declaration: [compare.py](../../integration/families/compare.py). Manual: [Instruction families](../families.md).

| Opcodes | Value |
| --- | --- |
| `G_ICMP` | One bit for ten predicates. The predicate is a part of the operation key: `G_ICMP:eq` |
| `G_UCMP`, `G_SCMP` | -1, 0 or 1. The result has two bits or more |
| `G_SELECT` | One of two values. Only the condition and the selected value can give poison |

The function model does not state the flag `samesign`.
[Control flow](../phase26/control.md) has the poison rules of `G_SELECT`.
