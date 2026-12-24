# Truth values with more than one bit

Declaration: [truths.py](../../integration/families/truths.py). Manual: [Instruction families](../families.md).

A condition, a comparison result, an overflow bit or a carry can have a register with more than one bit. AMDGPU has
these forms with 32 bits after the register bank selection.

| Place | Value in the model |
| --- | --- |
| The result of `G_ICMP`. The second result of an overflow or carry operation | The zero extension of the one-bit result: 0 or 1 |
| The condition of `G_SELECT` and `G_BRCOND`. A carry input | `TRUTH`: bit 0 of a register that must be 0 or 1 |

`TRUTH` is no opcode of LLVM. `lower` writes it into the graph after the reader, and the MIR reader does not accept it.

## Source

- `GenericOpcode.md` says that a condition is "zero or non-zero", and that the target decides the content of a boolean register.
- `SITargetLowering` and `AArch64TargetLowering` call `setBooleanContents(ZeroOrOneBooleanContent)` for scalars. So a
  producer writes 0 or 1. For another target the reader keeps its gap, and there is no verdict.
- The pin gives no single answer for a consumer that reads another value. Value tracking can read bit 0 only, and a
  lowering can compare the register with zero.

## Range

A claim about a program with `TRUTH` also says that no execution reads a value that is not 0 or 1. It uses the
[range](../phase27/fields-and-fixed-point.md#range) of the bit fields: `Expr.truth`, with its condition in `GMIR/InRange.lean`.

- A register from a comparison, a carry, `G_ZEXT` of one bit or `G_AND` with 1 has a proof. A PHI in a loop has one too.
- A register that can have another value gives no verdict. The reason starts with `unspecified-result`.
- A counterexample cannot have such a value either.
- Poison stays poison. A branch on it is undefined behavior.
- `TRUTH` and the operation behind it are one MIR instruction. If both read one register of `IMPLICIT_DEF`, they read one value
  ([choices](../phase26/choices.md#one-instruction-in-several-parts)).

## Proofs

- [TruthFolds.lean](../../GMIR/TruthFolds.lean) has the lemmas. The strategy `pairs` uses them for the overflow of a sum,
  a difference or a product against the exact result at two times the width.
- The strategy `orders` ([_orders.py](../../integration/families/_orders.py)) proves that the signed and the unsigned order
  are equal for operands with equal signs. The signs are equal because of the flag `samesign` or a zero extension.

## Limits

- A wide truth value has at most 256 bits.
- A lane of a vector has the same rule on AMDGPU ([lanes](../phase27/vector-operations.md#lanes-of-truth-values)). On AArch64 a true
  lane is all ones, and the reader keeps its gap. One wide scalar condition can select between two vectors on both targets.

`tests/test_truths.py` has the tests. The pairs are in `tests/truth_cases.py`.
