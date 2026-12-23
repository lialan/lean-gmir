"""Floating-point formats, the environment, comparisons and the operations with a NaN choice.

integration/region_float.py reads the formats and the environment: `project` rewrites the graph of the production path.
integration/float_ops.py has the three operations with an expression of their own. The reader never writes their keys
(`derived`), so an operation that region_float.py did not read has no meaning.

* G_FNEG, G_FABS and G_FCONSTANT are bit operations, so they become integer instructions (`neg_xor`, `abs_and` and
  `sign_masks` in GMIR/FPProgram.lean). They keep each NaN bit except the sign.
* G_FPEXT, G_FPTRUNC and G_FCANONICALIZE keep a choice, because LangRef permits a set of NaN results. Their key names the
  formats, as in `G_FPEXT:f16:f32`. region_float.py gives them a site.
* A vector operation is one operation for each lane (region_float_lanes.py). A load or a store of a floating-point value is an
  access of bits (region_float_access.py). So neither one has a meaning of its own.

A form without a stated meaning keeps an unknown effect, and its reason names the gap. So it blocks each verdict: a type
without a format, an undef operand, a conversion in a function with floating-point lanes, or an environment that is not the default
one (float_env.py).
"""
import float_ops
import float_proof
from family import POISON, Choice, Family, Immediate, Operation, Site, Strategy
from float_format import FORMATS, fixed

CONVERSIONS = ("G_FPEXT", "G_FPTRUNC", "G_FCANONICALIZE")


def lower(graph, source):
    """An access of a floating-point value becomes an access of bits and a conversion, before the family `loads` reads it."""
    import region_float_access
    return region_float_access.lower(graph)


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
    """`ChoiceInst.call`, `call₂` or `call₃`: one, two or three operands. region_float.py gives the function of the operands and the number."""
    def values(x, read):
        found = [read(x.v, getattr(x, name)) for name in operands]
        return None if POISON in found else found

    def run(x, read, number):
        found = values(x, read)
        return POISON if found is None else x.call(*found, number % (1 << x.coins))

    def numbers(x, read):
        found = values(x, read)
        return range(1) if found is None else x.call.numbers(*found)

    return Site(kind, ("v", "w", "coins", "dst", *operands, "call"), lambda x: [(x.v, getattr(x, n)) for n in operands],
                no_text, 0, run, numbers)


def formats(x):
    return FORMATS[x.a], FORMATS[x.b] if hasattr(x, "b") else None


def run(x, read, number):
    """One result for a target without extra payloads and without one canonical NaN. Only tests execute a site."""
    value = read(FORMATS[x.a].width, x.src)
    if value == POISON:
        return POISON
    a, b = formats(x)
    number %= 1 << (b or a).coins   # As `lean_value` does.
    if b is None and a.is_nan(value):
        return a.nan(number & 1, 1, a.payload(value))
    return fixed(a, b, value, number if number >> 1 & 3 != 3 else number & 1)


def numbers(x, read):
    value = read(FORMATS[x.a].width, x.src)
    if value == POISON or not FORMATS[x.a].is_nan(value):
        return range(1)
    return tuple({run(x, read, n): n for n in reversed(range(6 if hasattr(x, "b") else 2))}.values())


def lean_value(x):
    a, b = formats(x)
    call = f"canonRun env {a.lean}" if b is None else f"castRun env {a.lean} {b.lean}"
    return f"fun s n => siteValue {x.w} ({call}) (n % 2 ^ {(b or a).coins}) (s {a.width} {x.src})"


FAMILY = Family(
    name="floats",
    operations=(
        operation("G_FCMP", 2, Immediate("first", r"floatpred\((\w+)\)", r"\w+", float_ops.PREDICATES, "floatpred({})")),
        # The mask has ten bits (`float_ops.known`).
        operation("G_IS_FPCLASS", 1, Immediate("last", "(0|[1-9][0-9]{0,3})", "0|[1-9][0-9]{0,2}|10[01][0-9]|102[0-3]")),
        operation("G_FCOPYSIGN", 2),
    ),
    # `project` gives these opcodes a key with the formats. Without it they have no site and thus no meaning.
    choices=tuple(Choice(name, 1, None) for name in CONVERSIONS),
    sites=(
        # A conversion from the format `a` to the format `b` (`FPInst.cast`). `w` is the width of the result.
        Site("cast", ("a", "b", "w", "dst", "src"), lambda x: [(FORMATS[x.a].width, x.src)], lean_value, 2, run, numbers),
        # G_FCANONICALIZE (`FPInst.canon`).
        Site("canon", ("a", "w", "dst", "src"), lambda x: [(x.w, x.src)], lean_value, 2, run, numbers),
        call("call", "src"), call("call2", "a", "b"), call("call3", "a", "b", "c")),
    strategies=(Strategy("float", 35, float_proof.candidate, float_proof.theorem),),
    tests=("test_region_float", "test_float_sites", "test_float_env", "test_region_arith", "test_region_fused",
           "test_region_fastmath", "test_float_vectors", "test_float_matrix", "test_float_memory", "tests/RegionFloat.lean",
           "tests/RegionFloatMode.lean", "tests/RegionFloatVector.lean", "tests/RegionFloatMatrix.lean",
           "tests/RegionFloatMemory.lean"),
    document="docs/families/floats.md",
    lemmas=("GMIR/FPSemantics.lean", "GMIR/FPRound.lean", "GMIR/FPRoundTrip.lean", "GMIR/FPProgram.lean", "GMIR/FPRefute.lean",
            "GMIR/FPCompare.lean", "GMIR/FPFold.lean", "GMIR/FPFlags.lean", "GMIR/FPLicence.lean", "GMIR/FPLane.lean",
            "GMIR/FPMemory.lean"),
    lower=lower,
    project=project,
)
