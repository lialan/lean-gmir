# Bitwise logic and permutations

Declaration: [logic.py](../../integration/families/logic.py). Manual: [Instruction families](../families.md).

| Opcodes | Value |
| --- | --- |
| `G_AND`, `G_OR`, `G_XOR` | Each bit. `disjoint` on `G_OR` gives poison if the operands have a common bit |
| `G_BSWAP` | The bytes in the opposite order. The width is a multiple of 16 |
| `G_BITREVERSE` | The bits in the opposite order |
| `G_ORC_B` | Each byte that is not zero becomes 255 |

[Arithmetic flags](../phase26/flags.md) has the flag `disjoint`.
