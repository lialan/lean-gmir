# Conversions between integers and floating point

Declaration: [conversions.py](../../integration/families/conversions.py). Manual: [Instruction families](../families.md).

| Opcodes | Value |
| --- | --- |
| `G_SITOFP`, `G_UITOFP` | The rounded value of the integer |
| `G_FPTOSI`, `G_FPTOUI` | The integer part, or poison if it does not fit |
| `G_FPTOSI_SAT`, `G_FPTOUI_SAT` | The integer part, limited to the type. A NaN gives zero |

The operations are `derived`: the types of a graph do not name a floating-point format, so only the family
[floats](floats.md) writes them. The step `conversion` uses the rules of `region_convert.py`.
[Conversions](../phase29/conversions.md) has the widths, the sources and the limits.
