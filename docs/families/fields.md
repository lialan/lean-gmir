# Bit fields and composition

Declaration: [fields.py](../../integration/families/fields.py). Manual: [Instruction families](../families.md).

| Opcodes | Value |
| --- | --- |
| `G_MERGE_VALUES`, `G_UNMERGE_VALUES` | Equal parts. The first part has the least significant bits |
| `G_EXTRACT`, `G_INSERT` | A part at a bit offset. The offset is an immediate |
| `G_UBFX`, `G_SBFX` | A field with an offset and a size. Each one is a constant of the function or a register |

A field of `G_UBFX` or `G_SBFX` has one bit at least and ends inside the source. LLVM gives no result outside
this range, so a function with such constants is `UNSUPPORTED` (`AMB.BFX_RANGE` in the
[inventory](../phase26/coverage.json)). If the offset or the size is a register, the claim needs a proof that
no execution leaves the range ([Range](../phase27/fields-and-fixed-point.md#range)).

A merge has at most 64 parts. The strategy `fieldFacts` proves two fields equal under the premises of a statement
(`GMIR/FieldFolds.lean`).

The strategy `fields` uses `GMIR/Fields.lean`. The strategy `scalars` (`_scalars.py`) uses `GMIR/ScalarFolds.lean` for
small statements that the general case split does not prove. The steps `bufferMask` and `bitField` prove single outputs.
[Bit-level composition](../phase26/bit-composition.md) has the restrictions and the sources.
