"""Floating-point formats, the environment, comparisons and the operations with a NaN choice.

integration/region_float.py reads the formats and the environment: `project` rewrites the graph of the production path.
integration/float_ops.py has the three operations with an expression of their own. The reader never writes their keys
(`derived`), so an operation that region_float.py did not read has no meaning.
"""
import float_ops
import float_proof
from family import POISON, Family, Immediate, Operation, Site, Strategy


def project(graph, source):
    import region_float     # It imports the modules that read the families.
    if source is None:
        return region_float.projected(graph)
    return region_float.projected(
        graph, lambda: region_float.environment(source.text, source.function, default=True),
        lambda: region_float.environment(source.text, source.function, conversion=True))


def operation(name, operands, immediate=None):
    def key(extra):
        return f"{name}:{extra}" if immediate else name

    return Operation(
        name, operands, lambda outs, ins, extra: float_ops.shape(key(extra), outs[0], ins),
        lambda texts, args, extra, slot: float_ops.lean(key(extra), texts),
        # LangRef.md defines these from the bits of the operands, in each revision.
        lambda shape: float_ops.function(key(shape.extra), shape.ins, shape.outs[0]), True,
        immediate=immediate, planned=False, derived=True)


def no_text(x):
    raise LookupError("GMIR/FPProgram.lean has this site, and region_float.py writes its Lean text")


def call(kind, *operands):
    """`GMIR.fpSite` with one, two or three operands. region_float.py gives the function of the operands and the number."""
    def values(x, read):
        found = [read(x.v, getattr(x, name)) for name in operands]
        return None if POISON in found else found

    def run(x, read, number):
        found = values(x, read)
        return POISON if found is None else x.call(*found, number % (1 << x.coins))

    def numbers(x, read):
        found = values(x, read)
        return range(1) if found is None else x.call.numbers(*found)

    return Site(kind, ("v", "w", "coins", "dst", *operands, "tmp", "call"), lambda x: [(x.v, getattr(x, n)) for n in operands],
                no_text, 0, run, numbers, lambda x, number: {(x.coins, x.tmp): number % (1 << x.coins)})


FAMILY = Family(
    name="floats",
    operations=(
        operation("G_FCMP", 2, Immediate("first", r"floatpred\((\w+)\)", r"\w+", float_ops.PREDICATES, "floatpred({})")),
        # The mask has ten bits (`float_ops.known`).
        operation("G_IS_FPCLASS", 1, Immediate("last", "(0|[1-9][0-9]{0,3})", "0|[1-9][0-9]{0,2}|10[01][0-9]|102[0-3]")),
        operation("G_FCOPYSIGN", 2),
    ),
    sites=(call("call", "src"), call("call2", "a", "b"), call("call3", "a", "b", "c")),
    strategies=(Strategy("float", 35, float_proof.candidate, float_proof.theorem),),
    tests=("test_region_float", "test_float_env", "test_region_arith", "test_region_fused", "test_region_fastmath",
           "tests/RegionFloatMode.lean"),
    document="docs/families/floats.md",
    lemmas=("GMIR/FPCompare.lean", "GMIR/FPFold.lean", "GMIR/FPProgram.lean", "GMIR/FPFlags.lean", "GMIR/FPLicence.lean"),
    project=project,
)
