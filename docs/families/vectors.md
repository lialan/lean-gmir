# Fixed-length vectors

Declaration: [vectors.py](../../integration/families/vectors.py). Manual: [Instruction families](../families.md).

The family declares no operation. The hook `lower` gives each lane the scalar operation of its family
([region_vector.py](../../integration/region_vector.py), `region_vector_ops.py`). It runs after the hook of the family [pointers](pointers.md). The byte order
of a conversion comes from the data layout of the module, and only the little-endian order has a meaning.

An operation without a rule there stays one opaque instruction, and
its function has no verdict. [region_vector_ops.py](../../integration/region_vector_ops.py) has the lane-wise operations, the
nine reductions and the bit conversions. A new scalar operation gets its vector form when its opcode is in a set of that file,
with the shape rule of MachineVerifier.

For integer vectors, `G_EXTRACT` and `G_INSERT` use a bit offset.
At the LLVM pin, `LegalizerHelper.cpp` lines 9986–10110 select a run
of whole elements by dividing this offset by the element width.
`region_vector_ops.field` requires a little-endian layout, an exact
division, an in-range smaller part and equal element widths. It copies
the selected lanes in order and preserves each untouched lane on insertion.
The scalar case is a single lane. See `VectorOp.lower_sound` and
`subvector_insert` in `GMIR/Vector.lean`.

The hook `pair` refuses two functions that read a register at the entry with different shapes, or that observe a register
with different shapes, or that return virtual registers of different shapes. The strategy `indexed` proves
a statement with a variable index. It runs after the case split.

[Vectors](../phase27/vectors.md) and [Operations on vectors](../phase27/vector-operations.md) have the operations, the sources
and the limits. [Vectors across blocks](../phase27/vector-flow.md) has the facts, the choices, the views of one register and
the real passes. [Batch C](../phase27/batch-c.md) has the results of the acceptance cases.
