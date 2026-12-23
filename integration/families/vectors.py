"""Fixed-length integer vectors: one value for each lane. integration/region_vector.py is the reader and has the sources.
integration/region_vector_ops.py has the lane-wise operations, the reductions and the bit conversions.

The family declares no operation: `lower` gives each lane the scalar operation of its family. It runs after the family
`pointers`, because the hooks run in the order of the names.
"""
import indexed
from family import Family, Strategy


def lower(graph, source):
    import region_graph     # Both read the families.
    import region_vector
    if source is None:
        return region_vector.lower(graph, index=None, little=None)
    return region_vector.lower(graph, region_graph.index_width(source.text), region_graph.little_endian(source.text))


def pair(old, new):
    """Both functions use the register of a vector with one name and one shape, and return values of the same shapes."""
    import region_vector
    from region_core.storage import units
    for places in (region_vector.entries, region_vector.observed):
        region_vector.check_views(places(old), places(new), units)
    region_vector.check_returns(old.doc, new.doc)


FAMILY = Family(
    name="vectors",
    operations=(),
    # It runs after the case split (`Strategy.order`).
    strategies=(Strategy("indexed", 110, indexed.candidate, indexed.theorem),),
    tests=("test_vector", "test_vector_ops", "test_vector_flow", "test_register_views"),
    document="docs/families/vectors.md",
    lemmas=("GMIR/Vector.lean", "GMIR/VectorLanes.lean", "GMIR/VectorCast.lean", "GMIR/VectorPairs.lean", "GMIR/Indexed.lean"),
    lower=lower,
    pair=pair,
)
