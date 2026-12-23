# Loads

Declaration: [loads.py](../../integration/families/loads.py). Manual: [Instruction families](../families.md).

The family declares no operation. The hook `lower` replaces an indexed load, a vector load and a vector store by
instructions that already have a meaning (`region_load.py`): an address and an ordinary load, or one ordinary access for the
complete range and one for each lane. It runs before the families [pointers](pointers.md) and [vectors](vectors.md). In a
function with a memory effect, it also gives each lane its value, because a vector store needs the lanes.

A form that the hook does not know stays as it is, and `region_memory.py` names its gap.

[Forms](../phase28/forms.md) has the meaning, the theorems and the limits. [Resize](../phase28/resize.md) has vector stores.
[Loads](../phase28/loads.md) has the ordinary loads.
