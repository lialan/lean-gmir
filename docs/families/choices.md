# Nondeterministic values

Declaration: [choices.py](../../integration/families/choices.py). Manual: [Instruction families](../families.md).

| Opcodes | Choice |
| --- | --- |
| `G_IMPLICIT_DEF` | One arbitrary value for each execution of the definition |
| `IMPLICIT_DEF` | One arbitrary value for each MIR instruction that uses the register |
| `G_FREEZE` | An arbitrary value if the operand is poison |
| `G_ANYEXT` | Arbitrary high bits |

[Choices](../phase26/choices.md) has the sources, the placement of the sites and the limits.
