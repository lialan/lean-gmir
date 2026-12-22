# Mandatory scalar forms

[test_scalar_forms.py](../../tests/test_scalar_forms.py) holds the list of the mandatory scalar
opcodes and their states. The tests compare the list with the production reader and the program
model. This document explains the states.

## States

| State | Meaning |
|---|---|
| Supported | The function model accepts the legal forms at 1, 7, 8, 16, 24, 32, 64, 96 and 128 bits, where LLVM permits the width |
| `PARTIAL` | The function model accepts only some legal forms |
| `OPEN` | The function model gives no verdict. The entry names the missing work |
| `ABSENT` | The pinned LLVM revision does not have the opcode |

"Supported" is a statement about the reader and the model. The production evidence for each opcode is one
correct rewrite to other operations and one wrong variant, through `gmir diff` and strict replay. The pairs are in
[scalar_cases.py](../../tests/scalar_cases.py) and in the case files of the fields, the fixed-point operations, the
flags, the shifts and the divisions. `Inventory` in `test_scalar_pairs.py` fails if a supported opcode has no such
pair. The pairs of `G_UNMERGE_VALUES` and the scalar `G_BITCAST` are in [bit_cases.py](../../tests/bit_cases.py)
([Bit-level composition](../phase26/bit-composition.md)). There are four exceptions:

- `G_IMPLICIT_DEF`, `G_FREEZE` and `G_ANYEXT` are choices. `Inventory` has a proof for `G_ANYEXT` only. The other
  proofs and refutations are in the choice tests ([Choices](../phase26/choices.md)).
- The pairs of the twelve instructions with two results are in
  [test_multi_result.py](../../tests/test_multi_result.py). `G_SADDE` and `G_SSUBE` are there only on the new side of
  a proof, and the refutation of `G_UMULO` has it on the new side.
- The 17 opcodes that are in `operations` but not in `stable` (integration/region_opcodes.json) have a refutation
  and no proof. Their meaning can depend on the LLVM revision, and `gmir diff` on two supplied files does not know
  that revision (`opcode-not-revision-stable`). They are the ABD, AVG, CLMUL, three-way comparison and saturating
  truncation operations, `G_CTLS`, `G_CTLZ_ZERO_POISON` and `G_CTTZ_ZERO_POISON`. A proof WAITS FOR B4. It needs a
  capture that the pinned compiler wrote.
- The pairs of `G_ASSERT_ZEXT` and `G_ASSERT_SEXT` are in [join_cases.py](../../tests/join_cases.py)
  ([Assertions](joins.md)). `G_ASSERT_SEXT` is there only on the new side of a refutation.

`GMIR/ScalarFolds.lean` has the tactics for the rewrites that the earlier strategies do not prove: `insertFold`
for a statement with `G_EXTRACT` or `G_INSERT`, and `scalarFold` for the other statements.

## Families that are not complete

| Opcodes | State | Missing work |
|---|---|---|
| `G_SMULFIX`, `G_UMULFIX`, `G_SMULFIXSAT`, `G_UMULFIXSAT` | `PARTIAL` | The scale 0 is supported. Each other scale has a choice model only. A verdict needs the two readings of `edge` (`fixed-point-rounding`) |
| The four fixed-point divisions | `OPEN` | A choice model only. A verdict needs the two readings of `edge` (`fixed-point-rounding`) |
| `G_ASSERT_ALIGN` | `OPEN` | Assertions about pointers in the function model (F0 and A5) |
| `G_CONSTANT_FOLD_BARRIER` | `OPEN` | B5 |
| `G_UMULL`, `G_SMULL` | `ABSENT` | None |

## Extract and insert

The offset of `G_EXTRACT` and `G_INSERT` is an immediate. The rules come from `MachineVerifier.cpp`:

- The result of `G_EXTRACT` is smaller than the source.
- The inserted value of `G_INSERT` is smaller than the result.
- The offset plus the size of the field is at most the width of the larger register.

A form that breaks one of these rules is invalid input. An offset with another spelling, for example
a negative number, gives no verdict. The model never changes a width.

If an operand is poison, the complete result is poison. Thus the replacement of a direct use of `%b`
by an insertion of `%b` and an extraction is not a refinement of the local statement: the new code also reads
the base value. The default contract of a function permits poison in an input register, so the function does not
refine either. The search uses defined entry values only. The state is then `REGIONS_REFUTED`, and the tool gives no
verdict for the function.

## Run the tests

    python3 tests/test_scalar_forms.py
    python3 tests/test_fields.py Meaning Forms Cases
    python3 tests/test_scalar_pairs.py
    python3 tests/test_fields.py Production

The first two commands do not start Lean. `Production` runs `gmir diff` and strict replay.
