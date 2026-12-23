"""Indexed loads and vector loads as ordinary loads. integration/region_load.py is the reader and has the sources.

The family declares no operation: `lower` replaces each form by instructions that already have a meaning. It runs before the
families `pointers` and `vectors`, because the hooks run in the order of the names. These two then read the new address
and the lanes.
"""
from family import Family


def lower(graph, source):
    import region_load     # It reads the families.
    return region_load.lower(graph)


FAMILY = Family(
    name="loads",
    operations=(),
    tests=("test_forms", "test_historical_loads", "test_memory_lanes", "tests/RegionForms.lean"),
    document="docs/families/loads.md",
    lemmas=("GMIR/MemoryForms.lean", "GMIR/MemoryMerge.lean", "GMIR/MemoryFlow.lean"),
    lower=lower,
)
