# Transfers

Declaration: [transfers.py](../../integration/families/transfers.py). Manual: [Instruction families](../families.md).

The family declares no operation. The hook `lower` replaces `G_MEMCPY`, `G_MEMCPY_INLINE`, `G_MEMMOVE`, `G_MEMSET`,
`G_MEMSET_INLINE` and `G_BZERO` with a fixed length by instructions that already have a meaning
([region_bulk.py](../../integration/region_bulk.py)). It runs after the family [pointers](pointers.md), because it needs the
integer types of the addresses.

A form that the hook does not know stays as it is, and `region_memory.py` names its gap.

[Bulk](../phase28/bulk.md) has the meaning, the theorems, the sources and the limits.
