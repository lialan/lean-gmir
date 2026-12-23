"""Pointers of AMDGPU as addresses. integration/region_pointer.py is the reader and has the sources.

The family declares no operation: `lower` replaces a pointer operation by integer operations.
"""
from family import Family


def lower(graph, source):
    import region_graph     # Both read the families.
    import region_pointer
    if source is None:
        return region_pointer.lower(graph, None)
    other = source.other() if source.other else None
    return region_pointer.lower(graph, region_graph.pointers(source.text, source.function, other))


def refutation(graphs, inputs, sides):
    """The witness needs a possible place of the objects, and a difference that no other place removes.

    The answer is True if the kernel must show the difference for each value of the registers without an input.
    """
    import region_pointer
    from region_program import location
    objects = region_pointer.require_layout(graphs, inputs)
    region_pointer.require_each_place(sides["old"].blocks, sides["new"].blocks, {location(x): x for x in objects})
    return bool(region_pointer.fixed(graphs))


FAMILY = Family(
    name="pointers",
    operations=(),
    tests=("test_pointers", "test_objects", "test_placement"),
    document="docs/families/pointers.md",
    lemmas=("GMIR/Pointer.lean", "GMIR/Above.lean"),
    lower=lower,
    refutation=refutation,
)
