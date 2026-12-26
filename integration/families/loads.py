"""Indexed loads as ordinary accesses, and the lanes of each vector access. integration/region_load.py is the reader and has the sources.

The family declares no operation: `lower` replaces each form by instructions that already have a meaning. It runs before the
families `pointers` and `vectors`, because the hooks run in the order of the names. `pointers` then reads the new addresses.
"""
from family import Family
from . import _packing as packing


def lower(graph, source):
    import region_graph     # Both read the families.
    import region_load
    return region_load.lower(graph, source=source, **region_graph.lane_rules(source))


FAMILY = Family(
    name="loads",
    operations=(),
    tests=("test_memory_forms", "test_historical_loads", "test_memory_context", "test_memory_lanes", "test_vector_stores", "tests/RegionForms.lean",
           "test_store_packing", "tests/RegionPacking.lean", "test_preisel_memory"),
    document="docs/families/loads.md",
    lemmas=("GMIR/MemoryForms.lean", "GMIR/MemoryVector.lean", "GMIR/MemoryMerge.lean", "GMIR/MemoryFlow.lean",
            "GMIR/MemoryContext.lean", "GMIR/MemoryWeave.lean", "GMIR/Packing.lean", "GMIR/PackedStore.lean"),
    lower=lower,
)
