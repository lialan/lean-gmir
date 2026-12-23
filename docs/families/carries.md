# Overflow and carry

Declaration: [carries.py](../../integration/families/carries.py). Manual: [Instruction families](../families.md).

| Opcodes | Results |
| --- | --- |
| `G_UADDO`, `G_USUBO`, `G_UMULO`, `G_SADDO`, `G_SSUBO`, `G_SMULO` | The wrapped value, and one bit for the overflow |
| `G_UADDE`, `G_USUBE`, `G_SADDE`, `G_SSUBE` | The same, with a carry or a borrow as the third operand |

A carry with more than one bit is in [truths](truths.md). The strategy `words` proves sums and differences that a
chain of carries splits into words ([integer flows](../phase27/integer-flows.md#words)). The strategy `pairs` ([pairs.py](../../integration/pairs.py)) also
proves statements with `G_UDIVREM` and `G_SDIVREM`. [Multi-result](../phase26/multi-result.md) has the sources.
