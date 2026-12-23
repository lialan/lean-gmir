# Mandatory scalar forms

[test_scalar_forms.py](../../tests/test_scalar_forms.py) has the list of the mandatory scalar opcodes of section 8
and their states. The tests compare the list with the production reader and the program model. The
[inventory](../phase26/coverage.json) stays the authority for the forms.

## States

| State | Meaning |
|---|---|
| Supported | The function model accepts the legal forms at 1, 7, 8, 16, 24, 32, 64, 96 and 128 bits, where LLVM permits the width |
| `OPEN` | The function model has no meaning for the opcode, so there is no verdict. The entry names the owner stage |
| `ABSENT` | The pinned LLVM revision does not have the opcode (`G_UMULL`, `G_SMULL`) |

"Supported" is a statement about the reader and the model only. The production evidence for each supported opcode is one
correct rewrite to other operations and one wrong variant, through `gmir diff` and strict replay. The pairs are in
[scalar_cases.py](../../tests/scalar_cases.py) and in the case files of the fields, the fixed-point operations, the
flags, the shifts, the divisions, the bits and the operations with two results. `Inventory` in
[test_scalar_pairs.py](../../tests/test_scalar_pairs.py) fails if a supported opcode has no such pair. An identity does not count.

Each supported opcode with operands of a checked width also has an illegal form with a wrong width. The reader must
refuse it. The model never changes a width.

## Opcodes whose meaning can depend on the revision

17 opcodes are not `stable` in [integration/families](../families.md). They are the ABD, AVG and CLMUL operations, the
three-way comparisons, the saturating truncations, `G_CTLS`, `G_CTLZ_ZERO_POISON` and `G_CTTZ_ZERO_POISON`.

- `gmir diff` on two supplied files does not know the revision that wrote them. A wrong pair is REFUTED, and a
  correct pair has no proof (`opcode-not-revision-stable`).
- A capture whose record names the pinned revision gets a proof. `Pinned` in `test_scalar_pairs.py` runs the pairs
  through `gmir offline` with such a record. The record is a statement of the test. No compiler wrote these texts.

More pairs of `G_ASSERT_ZEXT`, `G_ASSERT_SEXT` and `G_ASSERT_ALIGN` are in [join_cases.py](../../tests/join_cases.py)
([Assertions](joins.md)). `G_ASSERT_SEXT` is there only on the new side of a refutation. The pairs of
`G_CONSTANT_FOLD_BARRIER` and of the merges with more than eight parts are in
[wide_cases.py](../../tests/wide_cases.py) ([Integer flows](integer-flows.md)).

`GMIR/ScalarFolds.lean` has the tactics for the rewrites that the earlier strategies do not prove: `insertFold`
for a statement with `G_EXTRACT` or `G_INSERT`, and `scalarFold` for the other statements.

## Open entries

No opcode has the state `OPEN`. These forms of supported opcodes are open:

| Entry | State |
|---|---|
| `S.OVERFLOW.wide`, `S.CARRY.wide`, `S.ICMP.wide`, `S.SELECT.wide`, `S.BRCOND.wide`: a truth value of more than one bit (27B08, 27B13) | WAITS FOR 27-B |
| The flag `unpredictable` of `G_SELECT`, and the flag `samesign` of `G_ICMP` | WAITS FOR 27-B |
| A function that needs [contextual facts](facts.md) and has choices and an operation with a [range](fields-and-fixed-point.md#combinations-with-other-parts-of-the-function-model) | WAITS FOR 27-B |
| A function that has a floating-point operation with a [site](../families/floats.md) and an operation with a range | WAITS FOR 27-B |
| A function that has a [memory access](../phase28/memory.md) and an operation with a range | WAITS FOR 27-B |
| A function that needs another order of its instructions, for example for the lanes of a [vector](vectors.md), and has choices and an operation with a range | WAITS FOR 27-B |

Each entry gives no verdict now, and the report has the reason. Stage D closes all entries of the phase.
## Closed entries

Stage 27-B closed all entries that waited for it.

| Entry | Evidence |
|---|---|
| `G_CONSTANT_FOLD_BARRIER` in a function (27B15) | [Integer flows](integer-flows.md#constant-fold-barrier), `barrier_*` in wide_cases.py |
| `G_MERGE_VALUES` with more than eight parts (27B14) | [Integer flows](integer-flows.md#merge-and-unmerge), `pieces_*` in wide_cases.py |
| `S.OVERFLOW.wide`, `S.CARRY.wide`, `S.ICMP.wide`, `S.SELECT.wide`, `S.BRCOND.wide`: a truth value of more than one bit (27B08, 27B13) | [Truth values](../families/truths.md), test_truths.py |
| The flag `unpredictable` of `G_SELECT`, and the flag `samesign` of `G_ICMP` | `unpredictable_*` and `samesign_*` in truth_cases.py |
| A proof of a 64-bit or wider operation from parts (27B14) | [Integer flows](integer-flows.md#words), test_integer_flows.py |
| An operation with a range together with contextual facts, a floating-point site, a memory access or another order | [Combinations](fields-and-fixed-point.md#combinations-with-other-parts-of-the-function-model), test_range_facts.py |

A legal form of a supported opcode can still have no proof, for example a 64-bit product as 32-bit products (27B14).
[integer-flows.md](integer-flows.md) lists the known cases.

## Extract and insert

The offset of `G_EXTRACT` and `G_INSERT` is an immediate. The rules come from `MachineVerifier.cpp`:

- The result of `G_EXTRACT` is smaller than the source.
- The inserted value of `G_INSERT` is smaller than the result.
- The offset plus the size of the field is at most the width of the larger register.

A form that breaks one of these rules is invalid input. An offset with another spelling, for example
a negative number, gives no verdict.

If an operand is poison, the complete result is poison. Thus the replacement of a direct use of `%b`
by an insertion of `%b` and an extraction is not a refinement of the local statement, because the new code also reads
the base value. The default contract of a function permits poison in an input register, so the function does not
refine either. The search uses defined entry values only. The state is then `REGIONS_REFUTED`, and the tool gives no
verdict for the function (`READS_MORE` in [field_cases.py](../../tests/field_cases.py)).

## Tests

    python3 tests/test_scalar_forms.py
    python3 tests/test_scalar_pairs.py
    python3 tests/test_special_folds.py
    python3 tests/test_fields.py
    python3 tests/test_scalar_domains.py
    python3 tests/test_truths.py
    python3 tests/test_integer_flows.py
