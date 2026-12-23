# Assertions

Declaration: [assertions.py](../../integration/families/assertions.py). Manual: [Instruction families](../families.md).

| Opcodes | Value |
| --- | --- |
| `G_ASSERT_ZEXT`, `G_ASSERT_SEXT` | The operand, or poison if it is not the extension of its low bits. The immediate is the width of the smaller type |
| `G_ASSERT_ALIGN` | The operand, or poison if it does not have the alignment. The immediate is a power of two and at most 2^w |

`expand` gives the value with other operations, so Lean has no constructor for them. `mir.py` reads the assertions of a
local statement with its own rule, and `fixed.py` writes the same nodes. The family [pointers](pointers.md) writes the pointer
form of `G_ASSERT_ALIGN` in the function path. [Joins and assertions](../phase27/joins.md) has the sources and the meaning of a wrong
promise.
