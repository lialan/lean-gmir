# Changes of the width and copies

Declaration: [casts.py](../../integration/families/casts.py). Manual: [Instruction families](../families.md).

| Opcodes | Value |
| --- | --- |
| `G_TRUNC` | The low bits. `nuw` and `nsw` give poison if the value changes |
| `G_ZEXT`, `G_SEXT` | A wider value. `nneg` on `G_ZEXT` gives poison for a negative operand |
| `G_SEXT_INREG` | The sign extension of the low bits. The number of bits is an immediate |
| `G_TRUNC_SSAT_S`, `G_TRUNC_SSAT_U`, `G_TRUNC_USAT_U` | The value, limited to the narrow type |
| `COPY`, `G_BITCAST`, `G_CONSTANT_FOLD_BARRIER` | The same bits. The Lean instruction is a copy of the operand |
| `COPY`, `G_BITCAST` | The same bits. The Lean instruction is a copy of the operand |
| `G_CONSTANT_FOLD_BARRIER` | The same bits, and no freeze. The barrier is also a contract of the passes, which no claim covers |

`G_ANYEXT` has a choice, so it is in [choices](choices.md).
