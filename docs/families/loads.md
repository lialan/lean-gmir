# Loads

Declaration: [loads.py](../../integration/families/loads.py). Manual: [Instruction families](../families.md).

The family declares no operation. Its `lower` replaces each indexed load by instructions
that already have a meaning, before the families `pointers` and `vectors` read the graph.
[region_load.py](../../integration/region_load.py) is the reader. In a function with a memory effect, it also gives each lane its
value, because a vector access needs the lanes. A form that it does not know stays as it is, and `region_memory.py` names its gap.

| Opcodes | Instructions |
| --- | --- |
| `G_INDEXED_LOAD`, `G_INDEXED_ZEXTLOAD`, `G_INDEXED_SEXTLOAD` | `G_PTR_ADD`, then the load at the new address (pre-indexed) or at the base (post-indexed) |

Scalar loads and vector accesses need no rewrite: `region_memory.py` gives them their effect ([Loads](../phase28/loads.md),
[Stores](../phase28/stores.md)). The proofs are in
`GMIR/MemoryForms.lean` and `GMIR/MemoryVector.lean`. [Forms](../phase28/forms.md) has the rules, the limits and the acceptance.
[Resize](../phase28/resize.md) has vector stores.

[Byte packing](../phase210/packing.md) uses [the family rule](../../integration/families/_packing.py)
and `GMIR/PackedStore.lean` to compare a vector store with a masked, shifted scalar store.
The sequential proof uses the defined physical entry contract and excludes interference by other agents.
