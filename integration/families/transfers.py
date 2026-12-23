"""Copies, moves and fills of a fixed length as ordinary accesses. integration/region_bulk.py is the reader and has the sources.

The family declares no operation: `lower` replaces each form by instructions that already have a meaning. It runs after the
family `pointers`, because the hooks run in the order of the names. So the addresses have their integer types.
"""
from family import Family


def lower(graph, source):
    import region_bulk      # It imports the modules that read the families.
    return region_bulk.lower(graph)


FAMILY = Family(
    name="transfers",
    operations=(),
    tests=("test_bulk", "test_bulk_legalizer", "tests/RegionBulk.lean"),
    document="docs/families/transfers.md",
    lemmas=("GMIR/MemoryBulk.lean", "GMIR/MemoryBulkSpec.lean"),
    lower=lower,
)
