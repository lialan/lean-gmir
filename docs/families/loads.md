# Loads

Declaration: [loads.py](../../integration/families/loads.py). Manual: [Instruction families](../families.md).

The family declares no operation. Its `lower` replaces each indexed load, each vector load and each vector store by instructions
that already have a meaning, before the families `pointers` and `vectors` read the graph.
[region_load.py](../../integration/region_load.py) is the reader. In a function with a memory effect, it also gives each lane its
value, because a vector store needs the lanes. A form that it does not know stays as it is, and `region_memory.py` names its gap.

| Opcodes | Instructions |
| --- | --- |
| `G_INDEXED_LOAD`, `G_INDEXED_ZEXTLOAD`, `G_INDEXED_SEXTLOAD` | `G_PTR_ADD`, then the load at the new address (pre-indexed) or at the base (post-indexed) |
| `G_LOAD` with a vector result | One load of the complete range, one load for each lane, `G_BUILD_VECTOR` |
| `G_STORE` of a vector | One store of 0 to the complete range, one store for each lane |

Scalar loads need no rewrite: `region_memory.py` gives them their effect ([Loads](../phase28/loads.md)). The proofs are in
`GMIR/MemoryForms.lean` and `GMIR/MemoryLanes.lean`. [Forms](../phase28/forms.md) has the rules, the limits and the acceptance.
[Resize](../phase28/resize.md) has vector stores.
