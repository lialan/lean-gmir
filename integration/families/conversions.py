"""Conversions between integers and floating point. integration/region_convert.py has the rules and the sources.

For original MIR, `floats.project` checks formats and the environment before emitting these derived keys.
The checked UBYTE expansion in _expansion.py also emits G_UITOFP with an i32 result. `ubyte_steps` fixes binary32.
"""
import region_convert
from family import Family, Operation, Step, Strategy


def operation(name):
    return Operation(
        name, 1, lambda outs, ins, extra: region_convert.legal(name, outs[0], ins[0]), region_convert.SHAPES[name][1],
        lambda shape: region_convert.function(name, shape.outs[0], shape.ins[0]), True, derived="floats")


FAMILY = Family(
    name="conversions",
    operations=tuple(map(operation, region_convert.KEYS)),
    # Before the general premise tactics: they have no lemma about a conversion.
    strategies=(Strategy("roundTrip", 15, region_convert.trip_candidate, region_convert.trip_theorem),),
    steps=(Step("conversion", lambda dag, src, dst: region_convert.rule(dag["nodes"], src, dst)),),
    tests=("test_region_convert", "tests/RegionConvert.lean"),
    document="docs/families/conversions.md",
    lemmas=("GMIR/FPInteger.lean", "GMIR/FPConvert.lean"),
)
