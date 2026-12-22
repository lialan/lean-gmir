# Pointers

Declaration: [pointers.py](../../integration/families/pointers.py). Manual: [Instruction families](../families.md).

The family declares no operation. The hook `lower` replaces a pointer operation of AMDGPU by integer operations on
addresses (`region_pointer.py`). It needs the text of the module, and the other side for the objects that both sides share.

The hook `refutation` accepts a counterexample only if the objects can have these addresses, and only if the difference
does not depend on the place of an object. A refutation thus never uses the address of a stack or global object.

[Pointers](../phase28/pointers.md) has the address spaces, the sources and the limits.
