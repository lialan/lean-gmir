# Integer arithmetic

Declaration: [arithmetic.py](../../integration/families/arithmetic.py). Manual: [Instruction families](../families.md).

Each operation has one result. The operands and the result have one width. A poison operand gives poison.

| Opcodes | Value |
| --- | --- |
| `G_ADD`, `G_SUB`, `G_MUL` | Modulo 2^w. `nuw` and `nsw` give poison if the exact value does not fit |
| `G_UMULH`, `G_SMULH` | The high half of the exact product |
| `G_UMIN`, `G_UMAX`, `G_SMIN`, `G_SMAX` | Minimum and maximum |
| `G_UADDSAT`, `G_USUBSAT`, `G_SADDSAT`, `G_SSUBSAT` | The exact value, limited to the type |
| `G_UAVGFLOOR`, `G_UAVGCEIL`, `G_SAVGFLOOR`, `G_SAVGCEIL` | The average without overflow |
| `G_ABDU`, `G_ABDS` | The absolute difference |
| `G_CLMUL`, `G_CLMULH`, `G_CLMULR` | The product without carries, its high part, and the reversed product |
| `G_ABS` | The absolute value. The signed minimum stays the same |

[Arithmetic flags](../phase26/flags.md) has the sources and the proofs of the flags.

The strategy `special` ([_special.py](../../integration/families/_special.py)) uses `GMIR/SpecialFolds.lean`. It proves the
forms that LLVM lowers to a short sequence: averages, saturating truncations, three-way comparisons, `G_CTLS`, and
carry-less products with a literal.
