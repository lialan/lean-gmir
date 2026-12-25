# Pointers

Declaration: [pointers.py](../../integration/families/pointers.py). Manual: [Instruction families](../families.md).

The family declares no operation. Its `lower` replaces each supported pointer operation by integer operations on the
address, before all later steps. [region_pointer.py](../../integration/region_pointer.py) is the reader. It needs the text of
the module, and the other side for the objects that both sides share.

| Opcodes | Value |
| --- | --- |
| `G_PTR_ADD`, `G_PTRMASK` | Addition (with `nuw` and `nusw`) and AND of addresses |
| `G_PTRTOINT`, `G_INTTOPTR` | The same bits, a truncation or a zero extension |
| `G_ADDRSPACE_CAST` | Between the spaces 0, 1, 3 and 4, with the null value of each space and `nonnull` |
| `G_FRAME_INDEX`, `G_GLOBAL_VALUE` | The address of an object: an input of the function |
| `G_EXTRACT`, `G_INSERT`, `G_UNMERGE_VALUES`, `G_MERGE_VALUES` | Scalar fields of an integral address in the declared layout, least significant bits first. [Field lemmas](../../GMIR/Fields.lean) preserve whole-value poison. This gives no access permission. |
| `G_ASSERT_ALIGN` | The operand, or poison |

`refutation` rejects a counterexample that needs an impossible place of an object, or whose difference depends on this place.
The proofs are in `GMIR/Pointer.lean`. [Pointers](../phase28/pointers.md) has the rules, the assumptions, the limits and
the sources.
