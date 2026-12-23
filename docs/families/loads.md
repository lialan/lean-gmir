# Loads

Declaration: [loads.py](../../integration/families/loads.py). Manual: [Instruction families](../families.md).

The family declares no operation. The hook `lower` replaces an indexed load and a vector load by instructions that
already have a meaning (`region_load.py`): an address and an ordinary load, or one ordinary load for each lane. It runs
before the families [pointers](pointers.md) and [vectors](vectors.md), which then read these instructions.

A form that the hook does not know stays as it is, and `region_memory.py` names its gap.

[Forms](../phase28/forms.md) has the meaning, the theorems and the limits. [Loads](../phase28/loads.md) has the ordinary
loads.
