"""Floating-point formats, the environment, comparisons, classes, basic arithmetic and the other operations with a NaN choice
(Phase 2.9).

integration/region_float.py reads the formats and the environment: `project` rewrites the graph of the production path.
integration/float_ops.py has the three operations with an expression of their own. The reader never writes their keys
(`derived`), so an operation that region_float.py did not read has no meaning.

* G_FNEG, G_FABS and G_FCONSTANT are bit operations, so they become integer instructions (`neg_xor`, `abs_and` and
  `sign_masks` in GMIR/FPProgram.lean). They keep each NaN bit except the sign.
* G_FPEXT, G_FPTRUNC and G_FCANONICALIZE keep a choice, because LangRef permits a set of NaN results. Their key names the
  formats, as in `G_FPEXT:f16:f32`. In a denormal mode that is not the default one it also names the modes, as in
  `G_FPTRUNC:f32:f16:preservesign:preservesign:ieee:ieee`. region_float.py gives them a site.
* G_FADD, G_FSUB, G_FMUL, G_FDIV and G_FSQRT also have a site, with a key such as `G_FADD:f32`. They never trap: a division
  by zero has a result. The site records the denormal modes.
* G_FMA and the eight minimum and maximum operations also have a site (float_wide.py). The key of a minimum or maximum operation
  names its modes, as in `G_FMINNUM:f32:preservesign:preservesign`. The pin does not say if the operation obeys them (the open point
  `flush-minmax` of tests/data/float-forms.json), so a claim holds for both readings. In `bf16` the legalizer makes three steps with
  three flushes, so another mode is refused there (see openForms in tests/data/float-ledger.json).
  The other formats use FPModed for arithmetic and G_FMA.
* G_FMAD is G_FMUL and then G_FADD, with one rounding each (GenericOpcodes.td, `LegalizerHelper::lowerFMad`). So it becomes these
  two instructions (`fmad_steps` in GMIR/FPWideRules.lean). They read a register without a value one time: `ChoiceProgram.uses` in
  region_choice.py gives the sum the value that the product selected.
* G_FCMP, G_IS_FPCLASS and G_FCOPYSIGN are functions of the bits of their operands (float_ops.py). An operand of `bf16` in
  the first two becomes the upper half of an `i32` value with the same number (`class_bfloat` and `units_bfloat` in
  GMIR/FPCompare.lean). An `i32` result of G_FCMP is the zero extension of the `i1` result (AMDGPU only).
* A vector operation is one operation for each lane (region_float_lanes.py). A load or a store of a floating-point value is an
  access of bits (region_float_access.py). So neither one has a meaning of its own.
* A conversion between an integer and a format has one result. For `f16`, `f32` and `f64` it stays one instruction of the
  family `conversions`. For `bf16` it becomes instructions with binary32 (`region_convert.bfloat_steps`), or the site
  `G_SITOFP:i32:bf16` if the integer is too wide for them.

A form without a stated meaning keeps an unknown effect, and its reason names the gap. So it blocks each verdict: a type
without a format, an undef operand, an environment that is
dynamic or not known (float_env.py), and an instruction that reads or changes the environment.
"""
import float_arith
import float_env
import float_ops
import float_proof
import float_wide
import region_convert
from family import POISON, Choice, Family, Immediate, Operation, Site, Strategy
from float_format import FORMATS, READINGS, fixed, nan_result, value_at

CONVERSIONS = ("G_FPEXT", "G_FPTRUNC", "G_FCANONICALIZE")
# Their operands and their result have one format.
ARITHMETIC = {**dict.fromkeys(float_wide.ROUNDING, 1), **dict.fromkeys(float_arith.BINARY, 2), "G_FSQRT": 1, "G_FMA": 3, "G_FMAD": 3, **dict.fromkeys(float_wide.EXTREMA, 2)}
MODES = {"ieee": ".ieee", "preservesign": ".preserveSign", "positivezero": ".positiveZero"}     # `GMIR.Flush`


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
        lambda: region_float.environment(source.text, source.function),
        region_float.architecture(source.text) == "amdgcn", lambda: float_env.read(source.text, source.function))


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


def modes(x):
    return (x.given, x.wide, x.mid, x.out) if hasattr(x, "wide") else (x.given, x.out) if hasattr(x, "given") else ()


def run(x, read, number):
    """One result for a target without extra payloads and without one canonical NaN, in the first reading of the open points.
    Only tests execute a site."""
    value = read(FORMATS[x.a].width, x.src)
    if value == POISON:
        return POISON
    a, b = formats(x)
    number %= 1 << (b or a).coins   # As `lean_value` does.
    if b is None and a.is_nan(value):
        return a.nan(number & 1, 1, a.payload(value))
    if not a.is_nan(value):
        return value_at(a, b, value, number, modes(x), READINGS[0])
    return fixed(a, b, value, number if number >> 1 & 3 != 3 else number & 1)


def numbers(x, read):
    value = read(FORMATS[x.a].width, x.src)
    if value == POISON or not FORMATS[x.a].is_nan(value):
        return range(1 if value == POISON or run(x, read, 0) == run(x, read, 1) else 2)
    return tuple({run(x, read, n): n for n in reversed(range(6 if hasattr(x, "b") else 2))}.values())


def integer_run(x, read, number):
    """The one result of G_SITOFP or G_UITOFP."""
    value = read(x.v, x.src)
    return POISON if value == POISON else region_convert.from_integer(x.op, FORMATS[x.a], x.v, value)


def integer_value(x):
    call = f"fun x _ => intValue {region_convert.lean(region_convert.signed(x.op))} {x.v} {FORMATS[x.a].lean} x"
    return f"fun s n => siteValue {x.w} ({call}) (n % 2 ^ 0) (s {x.v} {x.src})"


def lean_value(x):
    a, b = formats(x)
    name, given = "canon" if b is None else "cast", [MODES[m] for m in modes(x)]
    call = " ".join([name + ("In" if given else "Run"), "env", *given, a.lean, *([b.lean] if b else [])])
    return f"fun s n => siteValue {x.w} ({call}) (n % 2 ^ {(b or a).coins}) (s {a.width} {x.src})"


def operands(x):
    return [(FORMATS[x.a].width, r) for r in ((x.x, x.y) if hasattr(x, "op") else (x.src,))]


def mark_run(x, read, number):
    """One result of an instruction that stands for a flag, for a target without a rewrite. Only tests execute a site."""
    f, value = FORMATS[x.a], read(FORMATS[x.a].width, x.src)
    if value != POISON and not hasattr(x, "flags") and number & 1 and not value % f.signbit:
        return value ^ f.signbit
    return value


def mark_lean(x):
    from region_float import lean_mark      # It reads the families.
    f = FORMATS[x.a]
    inst = ("hole", x.op, x.flags, x.a, x.w, x.dst, x.src) if hasattr(x, "flags") else ("flip", x.a, x.w, x.dst, x.src)
    coins = 3 + f.width if hasattr(x, "flags") else 1
    return f"fun s n => siteValue {x.w} (FPMark.run env {lean_mark(inst)}) (n % 2 ^ {coins}) (s {x.w} {x.src})"


def rewrite_run(x, read, number):
    """The ordinary value, for a target without a rewrite. Only tests execute a site."""
    values = [read(w, r) for w, r in wide_operands(x)]
    return POISON if POISON in values else values[0]


def rewrite_lean(x):
    from region_float import lean_rewrite   # It reads the families.
    text = lean_rewrite(("rewrite", x.flags, x.text, x.a))
    return (f"fun s n => siteValue₃ {x.w} (FPRewrite.run env {text}) (n % 2 ^ {2 + FORMATS[x.a].width}) "
            f"{' '.join(f'(s {w} {r})' for w, r in wide_operands(x))}")


def arith_run(x, read, number):
    """One result for a target without extra payloads. Only tests execute a site."""
    values = [read(w, r) for w, r in operands(x)]
    if POISON in values:
        return POISON
    f, inst = FORMATS[x.a], site(x)
    value = float_arith.exact(inst, (f,), values)
    return nan_result(f, (), float_arith.nans(f, values), number % (1 << f.coins)) if value is None else value


def site(x):
    """The first fields of the site tuple, as float_arith.py reads them."""
    return ("arith", x.op) if hasattr(x, "op") else ("root",)


def arith_numbers(x, read):
    values = [read(w, r) for w, r in operands(x)]
    if POISON in values:
        return range(1)
    return tuple({arith_run(x, read, n): n for n in reversed(float_arith.choices(site(x), (FORMATS[x.a],), values))}.values())


def arith_lean(x):
    f, regs = FORMATS[x.a], " ".join(f"(s {w} {r})" for w, r in operands(x))
    call = f"siteValue₂ {x.w} (arithRun env .{x.op} {f.lean})" if hasattr(x, "op") else f"siteValue {x.w} (rootRun env {f.lean})"
    return f"fun s n => {call} (n % 2 ^ {f.coins}) {regs}"


def wide_operands(x):
    return [(FORMATS[x.a].width, r) for r in (x.x, x.y, x.z)]


def wide_run(x, read, number):
    """One result for a target without extra payloads, in the first reading of the open points. Only tests execute a site."""
    values = [read(w, r) for w, r in wide_operands(x)]
    return POISON if POISON in values else float_wide.run(x.op, FORMATS[x.a], values, number, modes(x))


def wide_numbers(x, read):
    values = [read(w, r) for w, r in wide_operands(x)]
    if POISON in values:
        return range(1)
    return tuple({wide_run(x, read, n): n for n in reversed(float_wide.choices(x.op, FORMATS[x.a], values, modes(x)))}.values())


def wide_lean(x):
    f, given = FORMATS[x.a], [MODES[m] for m in modes(x)]
    if given and x.op in float_wide.INTEGRAL.values():
        op = f"(FPWide.integral {' '.join(given)} {float_wide.integral_lean(x.op)} {f.lean})"
        return (f"fun s n => siteValue₃ {x.w} ({op}.run env) (n % 2 ^ {f.coins}) "
                f"{' '.join(f'(s {w} {r})' for w, r in wide_operands(x))}")
    if given and x.op in float_wide.COUNT:
        from region_float import moded
        return (f"fun s n => siteValue₃ {x.w} ((FPWide.moded {' '.join(given)} {moded(x.op)} {f.lean}).run env) (n % 2 ^ {f.coins + 2}) "
                f"{' '.join(f'(s {w} {r})' for w, r in wide_operands(x))}")
    op = f"(FPWide.{' '.join(['extremeIn', *given]) if given else 'extreme' if x.op != 'fma' else ''}{' .' * (x.op != 'fma')}{x.op} {f.lean})"
    return f"fun s n => siteValue₃ {x.w} ({op}.run env) (n % 2 ^ {f.coins + (x.op != 'fma') + bool(given)}) {' '.join(f'(s {w} {r})' for w, r in wide_operands(x))}"


FAMILY = Family(
    name="floats",
    operations=(
        operation("G_FCMP", 2, Immediate("first", r"floatpred\((\w+)\)", r"\w+", float_ops.PREDICATES, "floatpred({})")),
        # The mask has ten bits (`float_ops.known`).
        operation("G_IS_FPCLASS", 1, Immediate("last", "(0|[1-9][0-9]{0,3})", "0|[1-9][0-9]{0,2}|10[01][0-9]|102[0-3]")),
        operation("G_FCOPYSIGN", 2),
    ),
    # `project` gives these opcodes a key with the formats. Without it they have no site and thus no meaning.
    choices=tuple(Choice(name, count, None) for name, count in (*dict.fromkeys(CONVERSIONS, 1).items(), *ARITHMETIC.items())),
    sites=(
        # A conversion from the format `a` to the format `b` (`FPInst.cast`). `w` is the width of the result.
        Site("cast", ("a", "b", "w", "dst", "src"), lambda x: [(FORMATS[x.a].width, x.src)], lean_value, 2, run, numbers),
        # G_FCANONICALIZE (`FPInst.canon`).
        Site("canon", ("a", "w", "dst", "src"), lambda x: [(x.w, x.src)], lean_value, 2, run, numbers),
        # An operation of float_arith.BINARY on the format `a` (`FPInst.arith`).
        Site("arith", ("op", "a", "w", "dst", "x", "y"), operands, arith_lean, 3, arith_run, arith_numbers),
        # G_FSQRT (`FPInst.root`).
        Site("root", ("a", "w", "dst", "src"), operands, arith_lean, 2, arith_run, arith_numbers),
        # G_FMA, or a minimum or maximum operation (`FPInst.wide`). The last one has its second operand two times.
        Site("wide", ("op", "a", "w", "dst", "x", "y", "z"), wide_operands, wide_lean, 4, wide_run, wide_numbers),
        # A minimum or maximum operation in a denormal mode that is not the default one (`FPWide.extremeIn`).
        Site("wideIn", ("given", "out", "op", "a", "w", "dst", "x", "y", "z"), wide_operands, wide_lean, 4, wide_run, wide_numbers),
        # G_SITOFP or G_UITOFP from `v` bits to the format `a` (`FPInst.int`).
        Site("int", ("op", "v", "a", "w", "dst", "src"), lambda x: [(x.v, x.src)], integer_value, 2, integer_run,
             lambda x, read: range(1)),
        # The same operations in a denormal mode that is not the default one (`FPInst.castIn`, `FPInst.canonIn`).
        Site("castIn", ("given", "wide", "mid", "out", "a", "b", "w", "dst", "src"), lambda x: [(FORMATS[x.a].width, x.src)],
             lean_value, 2, run, numbers),
        Site("canonIn", ("given", "out", "a", "w", "dst", "src"), lambda x: [(x.w, x.src)], lean_value, 2, run, numbers),
        call("call", "src"), call("call2", "a", "b"), call("call3", "a", "b", "c"),
        # `nsz` for one operand, and the rewrite flags of one result (`FPInst.mark`).
        Site("flip", ("a", "w", "dst", "src"), lambda x: [(x.w, x.src)], mark_lean, 2, mark_run, lambda x, read: range(2)),
        Site("hole", ("op", "flags", "a", "w", "dst", "src"), lambda x: [(x.w, x.src)], mark_lean, 2, mark_run,
             lambda x, read: range(1)),
        # A rewrite without a rule of the value `x` with the operands `y` and `z` (`FPInst.rewrite`).
        Site("rewrite", ("flags", "text", "a", "w", "dst", "x", "y", "z"), wide_operands, rewrite_lean, 4, rewrite_run,
             lambda x, read: range(1)),
    ),
    strategies=(Strategy("float", 110, float_proof.candidate, float_proof.theorem),),
    tests=("test_dround", "test_dfp", "test_region_float", "test_float_modes", "test_float_sites", "test_float_env", "test_region_arith", "test_region_fused",
           "test_float_minmax", "test_fastmath", "test_region_fastmath", "test_float_vectors", "test_float_matrix", "test_float_memory",
           "test_float_joined", "test_float_release", "test_arith_sites", "tests/RegionFloat.lean", "tests/RegionArith.lean", "tests/RegionArithSites.lean",
           "tests/RegionFloatMode.lean", "tests/RegionFloatVector.lean", "tests/RegionFloatMatrix.lean",
           "tests/RegionFloatUnary.lean", "tests/RegionFloatMemory.lean", "tests/RegionFused.lean", "tests/RegionFastMath.lean"),
    document="docs/families/floats.md",
    lemmas=("GMIR/FPSemantics.lean", "GMIR/FPMode.lean", "GMIR/FPRound.lean", "GMIR/FPRoundTrip.lean", "GMIR/FPProgram.lean", "GMIR/FPCanonical.lean",
            "GMIR/FPModeTrip.lean", "GMIR/FPRefute.lean", "GMIR/FPSquare.lean", "GMIR/FPCompare.lean", "GMIR/FPFold.lean", "GMIR/FPArith.lean",
            "GMIR/FPArithRules.lean", "GMIR/FPExtreme.lean", "GMIR/FPExtremeMode.lean", "GMIR/FPFused.lean", "GMIR/FPWide.lean",
            "GMIR/FPWideRules.lean", "GMIR/FPFlag.lean", "GMIR/FPFlagRules.lean", "GMIR/FPGuard.lean", "GMIR/ChoiceGhost.lean",
            "GMIR/FPFacts.lean", "GMIR/FPLane.lean", "GMIR/FPMemory.lean", "GMIR/FPMemoryRefute.lean", "GMIR/FPModed.lean", "GMIR/FPIntegral.lean"),
    lower=lower,
    project=project,
)
