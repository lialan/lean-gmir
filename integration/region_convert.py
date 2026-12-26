"""Conversions between integers and floating point: legal forms, Lean shapes and execution (Phase 2.9, C1).

    G_SITOFP, G_UITOFP            round to nearest, ties to even. Zero gives +0.
    G_FPTOSI, G_FPTOUI            round toward zero. A NaN, an infinity or a result out of range is poison.
    G_FPTOSI_SAT, G_FPTOUI_SAT    round toward zero, then clamp. A NaN gives 0.

Each one is deterministic: no operand and no result is a NaN with free bits. A function with only these
operations and bit operations is thus a `Program`, and the production path gives it a function verdict.
G_FPEXT and G_FPTRUNC have a choice. They are in region_float.py.

The width of the FP value selects the format in the Lean evaluator (`FloatingFold`, `fromInteger`): 16 is
binary16. A `bf16` value never reaches it. `bfloat_steps` writes such a conversion with binary32, and an integer that is too
wide for that gets one site with one rounding (`intValue` in GMIR/FPSemantics.lean).

Semantic sources at the model pin: LangRef.md, `fptoui`, `fptosi`, `uitofp`, `sitofp`, `llvm.fptoui.sat.*` and
`llvm.fptosi.sat.*`; GenericOpcodes.td. GMIR/FPInteger.lean has the theorems.
"""
from fractions import Fraction

from float_format import DOUBLE, HALF, SINGLE, rounded

FROM_INTEGER = ("G_SITOFP", "G_UITOFP")
TO_INTEGER = ("G_FPTOSI", "G_FPTOUI")
SATURATING = ("G_FPTOSI_SAT", "G_FPTOUI_SAT")
# These revision-independent keys are derived. For original MIR, floats.project checks formats and the environment.
# Among these keys, families/_expansion.py admits only G_UITOFP with an i32 result. The theorem fixes binary32.
KEYS = (*FROM_INTEGER, *TO_INTEGER, *SATURATING)
# The constructors of `GMIR.Expr`, as (operands, `Operation.lean`).
SHAPES = {
    "G_SITOFP": (1, ".toFP true {0}"), "G_UITOFP": (1, ".toFP false {0}"),
    "G_FPTOSI": (1, ".fromFP true {0}"), "G_FPTOUI": (1, ".fromFP false {0}"),
    "G_FPTOSI_SAT": (1, ".fromFPSat true {0}"), "G_FPTOUI_SAT": (1, ".fromFPSat false {0}")}
WIDTHS = (16, 32, 64)
# The users of `rule`. Their other operands stay the same.
RESIZE = ("G_ZEXT", "G_SEXT", "G_TRUNC")
BINARY = {"G_ADD": "add", "G_SUB": "sub", "G_MUL": "mul", "G_AND": "and", "G_OR": "or", "G_XOR": "xor"}
# `castValue` and `fromInteger` round an integer of this width to bf16 in one step, because binary32 is exact.
BFLOAT_INTEGER = 24


def legal(key, out, operand):
    """The widths that the evaluator models. The FP side is binary16, binary32 or binary64."""
    fp, integer = (out, operand) if key in FROM_INTEGER else (operand, out)
    return fp in WIDTHS and 1 <= integer <= 64


def sides(key, out, operand):
    """(type of the integer, type of the FP value)."""
    return (operand, out) if key in FROM_INTEGER else (out, operand)


def signed(key):
    return "SI" in key


def bounds(key, w):
    """The least and the greatest integer of the result type."""
    return (-(1 << w - 1), (1 << w - 1) - 1) if signed(key) else (0, (1 << w) - 1)


def from_integer(key, f, v, x):
    """The pattern of format `f` for the `v`-bit integer `x`."""
    value = x - (1 << v) if signed(key) and x >> v - 1 else x
    return rounded(f, Fraction(value), int(value < 0))


def to_integer(key, f, w, x):
    """The `w`-bit result for the pattern `x` of format `f`, or None for poison."""
    low, high = bounds(key, w)
    if f.is_nan(x):
        return 0 if key in SATURATING else None
    if f.exponent(x) == f.top:
        value = low - 1 if f.sign(x) else high + 1
    else:
        value = f.value(x)
        value = -(-value.numerator // value.denominator) if value < 0 else value.numerator // value.denominator
    if key in SATURATING:
        value = min(max(value, low), high)
    return value % (1 << w) if low <= value <= high else None


def apply(key, f, integer, x):
    """One conversion. `f` is the format and `integer` the width of the integer."""
    return from_integer(key, f, integer, x) if key in FROM_INTEGER else to_integer(key, f, integer, x)


def function(key, out, operand):
    """The evaluator of region_semantics.py. It returns None for a form that the model does not have."""
    if not legal(key, out, operand):
        return None
    integer, fp = sides(key, out, operand)
    f = {16: HALF, 32: SINGLE, 64: DOUBLE}[fp]
    return lambda x: apply(key, f, integer, x)


def rule(nodes, src, dst, depth=4):
    """The proof term of `src` refines `dst`, if they differ only by conversion rules below `depth` users, or None.

    A user is a resize or a strict binary operation: a 16-bit result, for example, goes through G_ZEXT to a register.
    """
    if term := root(nodes, src, dst):
        return term
    if not depth or src[0] != "n" or dst[0] != "n":
        return None
    (op, widths, args), (other, widths2, args2) = nodes[src[1]], nodes[dst[1]]
    if (op, widths) != (other, widths2) or op not in RESIZE and op not in BINARY or args == args2:
        return None
    terms = ["sameValue _" if a == b else rule(nodes, a, b, depth - 1) for a, b in zip(args, args2, strict=True)]
    if not all(terms):
        return None
    if op in RESIZE:
        return f"mono1 (f := resizeVal {lean(op == 'G_SEXT')}) rfl ({terms[0]})"
    return f"refineBin .{BINARY[op]} ({terms[0]}) ({terms[1]})"


def root(nodes, src, dst):
    """The proof term of `src` refines `dst` for one conversion rule, or None. The theorems are in GMIR/FPInteger.lean.

    `saturate`: the saturating conversion refines the ordinary one. The opposite direction has no rule.
    `trip_width` and `trip_masked`: an integer that the format has exactly comes back. The width or the mask of a
    G_AND is the fact. `trip_bfloat_width` and `trip_bfloat_masked` are the same for the sequence of
    `bfloat_steps`. The conditions stay for `decide`. A bound from another equation or from a
    premise is the subject of the strategy `roundTrip`.
    """
    def node(ref):
        return nodes[ref[1]] if ref[0] == "n" else (None, None, None)
    op, widths, args = node(src)
    other, widths2, args2 = node(dst)
    if op in TO_INTEGER and other == op + "_SAT" and widths == widths2 and args == args2:
        return f"FPConvert.saturate e {lean(signed(op))} _"
    for (key, ws, xs), x, equal in ((node(src), dst, "refineEq ({})"), (node(dst), src, "refineEq ({}).symm")):
        if key not in (*TO_INTEGER, *SATURATING):
            continue
        single = through_bfloat(nodes, xs[0])
        there, middle, ys = node(single or xs[0])
        if there not in FROM_INTEGER or signed(there) != signed(key) or ys != [x]:
            continue
        flags, v, f = f"e {lean(key in SATURATING)} {lean(signed(key))}", ws[0], middle[0]
        limit = 8 if single else {16: 11, 32: 24, 64: 53}[f]
        name, more = ("trip_bfloat", "") if single else ("trip", " (by decide)")
        if not single:
            flags += f" (f := {f})"
        if v <= limit + signed(key):
            return equal.format(f"FPConvert.{name}_width {flags} _{more} (by decide)")
        inner, _, zs = node(x)
        if inner == "G_AND" and zs[1][0] == "lit":
            mask = int(zs[1][2], 16)
            if mask <= 1 << limit and (not signed(key) or 2 * mask < 1 << v):
                return equal.format(f"FPConvert.{name}_masked {flags} _ 0x{zs[1][2]}{more} (by decide) (by decide)")
    return None


def trip_candidate(dag, layout):
    """A round trip int -> FP -> int in the budget of a case split: each input adds a poison case."""
    if layout and "scalable" in layout or "nodes" not in dag or dag["guard"] != ["true"]:
        return False
    names = {op for op, _, _ in dag["nodes"]}
    return (1 <= len(dag["inputs"]) <= 4 and len(dag["nodes"]) <= 32 and bool(names & set(FROM_INTEGER))
            and bool(names & {*TO_INTEGER, *SATURATING}))


def trip_theorem(dag):
    """The bound of the integer comes from its value or from a premise of the statement (`boundFact`)."""
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.all false in
open GMIR.DivisionFolds GMIR.FactFolds GMIR.FPConvert GMIR.FloatingFold in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval]
    {cases}
  roundTrips
"""


def through_bfloat(nodes, ref):
    """The binary32 value `x` if `ref` is `throughBFloat x` of GMIR/FPInteger.lean: to bf16 and back. Else None."""
    def lit(value):
        return ["lit", 32, format(value, "08x")]

    def args(ref, op, w, *fixed):
        """The first operand of a node, if the operation, the width and the other operands agree."""
        if ref and ref[0] == "n":
            key, widths, found = nodes[ref[1]]
            if (key, widths) == (op, [w]) and found[1:] == list(fixed):
                return found[0]
        return None
    top = args(args(args(ref, "G_SHL", 32, lit(16)), "G_ZEXT", 32), "G_TRUNC", 16)
    total = args(top, "G_LSHR", 32, lit(16))
    if not total or total[0] != "n" or len(nodes[total[1]][2]) != 2:
        return None
    odd = nodes[total[1]][2][1]
    single = args(args(total, "G_ADD", 32, odd), "G_ADD", 32, lit(0x7FFF))
    other = args(args(odd, "G_AND", 32, lit(1)), "G_LSHR", 32, lit(16))
    return single if single and single == other else None


def lean(flag):
    return str(flag).lower()


def bfloat_steps(ins, key):
    """The integer and binary32 instructions of one conversion with a bf16 side. `ins` has integer types.

    bf16 is the upper half of binary32 (`castValue`). An integer of BFLOAT_INTEGER bits is exact in binary32, so
    the step from there is the only rounding (`bfloatFrom_eq`). `bfloatTo_eq` is the other direction. The operand
    has one read. The last instruction has the name of `ins`, so each user of the result stays the same.
    """
    def lit(value):
        return dict(imm=format(value, "08x"), type="i32")

    def step(op, *reads):
        name = f"{ins['id']}.{len(steps)}"
        steps.append(dict(ins, id=name, opKey=op, defs=["i32"], reads=list(reads), effects=None, valueIdentity="structural"))
        return dict({"def": name + "#0"}, type="i32")

    def last(op, read):
        return [*steps, dict(ins, opKey=op, reads=[read], effects=None, valueIdentity="structural")]
    steps, (operand,) = [], ins["reads"]
    if key not in FROM_INTEGER:
        return last(key, step("G_SHL", step("G_ZEXT", operand), lit(16)))
    single = step(key, operand)
    odd = step("G_AND", step("G_LSHR", single, lit(16)), lit(1))
    return last("G_TRUNC", step("G_LSHR", step("G_ADD", step("G_ADD", single, lit(0x7FFF)), odd), lit(16)))
