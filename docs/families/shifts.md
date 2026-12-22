# Shifts and rotations

Declaration: [shifts.py](../../integration/families/shifts.py). Manual: [Instruction families](../families.md).

The amount can have any width.

| Opcodes | Value |
| --- | --- |
| `G_SHL`, `G_LSHR`, `G_ASHR` | A shift. An amount of the width or more gives poison. Flags: `nuw`, `nsw`, `exact` |
| `G_USHLSAT`, `G_SSHLSAT` | A left shift, limited to the type |
| `G_ROTL`, `G_ROTR` | A rotation. The amount is modulo the width |
| `G_FSHL`, `G_FSHR` | A shift of two joined values. The amount is modulo the width |

[Shifts](../phase26/shifts.md) has the sources and the proofs.
