"""G_ASSERT_ZEXT, G_ASSERT_SEXT and the integer form of G_ASSERT_ALIGN. integration/region_asserts.py has the meaning.

A local statement has the same meaning, but integration/mir.py reads it with its own rule (`ASSERTIONS`). The family `pointers`
writes the pointer form of G_ASSERT_ALIGN with other operations.
"""
import region_asserts
from family import Family, Immediate, Operation


def assertion(name, number):
    def key(extra):
        return f"{name}:{extra}"

    return Operation(
        name, 1, lambda outs, ins, extra: ins[0] == outs[0] and region_asserts.legal(key(extra), outs[0]), None,
        lambda shape: region_asserts.evaluate(key(shape.extra), shape.outs[0]), True,
        immediate=Immediate("last", f"({number})", number), limits=lambda outs, ins, extra, args: args[0][0] == "in",
        expand=lambda w, args, extra: region_asserts.tree(key(extra), w, args))


FAMILY = Family(
    name="assertions",
    operations=(assertion("G_ASSERT_ZEXT", "[1-9][0-9]{0,2}"), assertion("G_ASSERT_SEXT", "[1-9][0-9]{0,2}"),
                assertion("G_ASSERT_ALIGN", "[1-9][0-9]{0,18}")),
    tests=("test_joins",),
    document="docs/families/assertions.md",
    lemmas=("GMIR/JoinFacts.lean",),
)
