"""Byte conversion declarations of amdgpu-gmir-v1. See docs/families/amdgpu_ubyte.md."""
from family import TargetOperation

# SIInstructions.td defines exactly four selectors with a common type0.
OPERATIONS = tuple(TargetOperation(f"G_AMDGPU_CVT_F32_UBYTE{k}", 1, (32,)) for k in range(4))
