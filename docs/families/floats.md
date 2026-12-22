# Floating point

Declaration: [floats.py](../../integration/families/floats.py). Manual: [Instruction families](../families.md).

| Opcodes | Value |
| --- | --- |
| `G_FCMP` | The comparison with one of the 16 predicates |
| `G_IS_FPCLASS` | One bit: the value is in a class of the mask |
| `G_FCOPYSIGN` | The first operand with the sign of the second one |

These three are `derived`: the reader gives them no meaning, and only the hook `project` writes them, after
`region_float.py` read the formats and the environment. `project` also writes the sign operations, the constants and
`G_BITCAST` as integer operations. The sites `call`, `call2` and `call3` are the NaN choices of `FPProgram`. The production
path gives no verdict for an operation with such a choice.

The strategy `float` uses `float_proof.py`. The sources and the limits are in
[Formats](../phase29/formats.md), [Environment](../phase29/environment.md), [Arithmetic](../phase29/arithmetic.md),
[Fused operations](../phase29/fused.md) and [Fast-math flags](../phase29/fast-math.md).
