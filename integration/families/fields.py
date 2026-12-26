"""Composition and extraction of bit fields (M02). The least significant part comes first."""
from families import _scalars
from family import NUMBER, PARTS, Family, Operation, Step, Strategy, semantic_scope, signed

# The widest packed container needed for sixteen 64-bit lanes.
PACKED_WIDTH = 1024
PACKING = {"G_MERGE_VALUES", "G_UNMERGE_VALUES"}


def packed_result(key, width):
    """Concatenating existing symbolic words needs no fresh variable of this width."""
    return key == "G_MERGE_VALUES" and 1 <= width <= PACKED_WIDTH


def merge_types(outs, ins, extra):
    return len(set(ins)) == 1 and sum(ins) == outs[0]


def merge_text(texts, args, extra, slot):
    pieces = f".last {texts[-1]}"
    for text in reversed(texts[:-1]):
        pieces = f".more {text} ({pieces})"
    return f".merge ({pieces})"


def merge(shape):
    w = shape.ins[0]
    return lambda *xs: sum(x << (w * k) for k, x in enumerate(xs))


def unmerge_types(outs, ins, extra):
    """MachineVerifier: equal result types whose sizes add up to the source."""
    return len(set(outs)) == 1 and outs[0] * len(outs) == ins[0]


def unmerge(shape):
    """Equal parts, the least significant one first (`Expr.part`)."""
    w, count = shape.outs[0], len(shape.outs)
    return lambda a: tuple(a >> (w * k) & (1 << w) - 1 for k in range(count))


def inside(whole, part, extra):
    """MachineVerifier: the part is smaller than the whole and lies inside it. The offset counts bits from the least
    significant one."""
    return extra.isdecimal() and str(int(extra)) == extra and part < whole and int(extra) + part <= whole


def insert(shape):
    at, field = int(shape.extra), (1 << shape.ins[1]) - 1
    return lambda a, b: a & ~(field << at) | b << at


def field(sign):
    def run(shape):
        w = shape.outs[0]

        def extract(a, low, size):
            if not 0 < size <= w - low:
                return None
            x = a >> low & ((1 << size) - 1)
            return signed(x, size) if sign else x
        return extract
    return run


def field_text(sign):
    def text(texts, args, extra, slot):
        if any(a[0] != "lit" for a in args[1:]):
            # `false`: operands outside the range give poison. GMIR/Reading.lean makes the other reading.
            return f".field {sign} false {' '.join(texts)}"
        offset, size = (f"0x{a[2]}#{a[1]}" for a in args[1:])
        return f".bfx {sign} {texts[0]} {offset} {size}"
    return text


def field_limits(outs, ins, extra, args):
    """`bfx` takes the offset and the size as literals if each one is a constant of the function (`literals`). `field` reads registers.

    LLVM gives the range of the two operands and no result outside it, and `bitField` of the Lean model would give one. So
    constants outside the range are refused. An operand from a register needs the range proof of `region_partial`."""
    offset, size = (int(a[2], 16) if a[0] == "lit" else None for a in args[1:])
    if size == 0 or (offset or 0) + (size or 1) > outs[0]:
        return False
    return args[0][0] == "in" and ins[1] == ins[2]


NAMES = PACKING | {"G_EXTRACT", "G_INSERT"}
# The rewrite lemmas of GMIR/Fields.lean. None of them has a `match` on its right side, so `split` finds each `if`
# of a poison condition, also below a merge or an insertion.
LEMMAS = """extractBits_val, extractBits_poison, insertBits_val, insertBits_left, insertBits_right,
        resizeVal_val, resizeVal_poison, mergeStep_val, mergeStep_left, mergeStep_right,
        refines_poison, refines_val, refines_val_poison, Bool.false_eq_true, ite_false, ite_true, true_implies"""


def round_trip_widths(dag):
    """For a wide vector, rewrite a split/merge locally before expanding Expr.eval."""
    nodes = dag.get("nodes", [])
    if not nodes or len(nodes) > 96 or len(dag["outputs"]) > 64 or dag["guard"] != ["true"]:
        return []
    widths = set()
    for op, outs, args in nodes:
        if op == "G_UNMERGE_VALUES" and len(outs) == 2:
            widths.add(outs[0])
        elif op != "G_MERGE_VALUES" or len(args) != 2:
            return []
    return sorted(widths)


def candidate(dag, layout):
    """Bit-level composition (M02): merges, parts, extractions and insertions or independent split/merge round trips."""
    return (not (layout and "scalable" in layout) and (semantic_scope(dag) or bool(round_trip_widths(dag)))
            and bool({op.partition(":")[0] for op, _, _ in dag["nodes"]} & NAMES))


def theorem(dag):
    """Split poison cases before comparing bits. A guarded choice has only its defined case."""
    if not semantic_scope(dag) and (widths := round_trip_widths(dag)):
        rules = ", ".join(f"merge_parts (w := {w})" for w in widths)
        return f"""
private theorem evalPart {{w u : Nat}} (a : Expr u) (i : Nat) (e : Env) :
    (Expr.part a i : Expr w).eval e = extractBits (i * w) (a.eval e) := rfl

theorem verified : rewrite.Valid := by
  intro e he hg o ho
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [evalPart, {rules}]
    exact refineEq rfl
"""
    intro = ""
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    if len(dag["inputs"]) == 1 and dag["guard"] == ["defined", dag["inputs"][0], 0]:
        intro = f"""
  simp only [rewrite, Guard.holds] at hg
  cases pick : e.read {dag["inputs"][0]} 0
  case poison => simp [pick] at hg"""
        cases = "simp -failIfUnchanged (disch := decide +kernel) only [pick, repeatedHalves]"
    return f"""
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem verified : rewrite.Valid := by
  intro e he hg o ho{intro}
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Pieces.eval_more, Pieces.eval_last, Op.eval]
    {cases} <;>
      simp only [{LEMMAS}, band, bor, bxor, add, sub, strict, requireBit, choose, compareVal, Overflow.eval]
  all_goals repeat' (split <;> simp only [{LEMMAS}])
  all_goals try trivial
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [getLsbD_insertWord, getElem_insertWord, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_and, hk]
    try grind
"""


def premise_candidate(dag, layout):
    """A statement with premises about a field with operands from registers. Each input adds a poison case."""
    ops = [(op, args) for op, _, args in dag["nodes"]]
    return (not (layout and "scalable" in layout) and dag["guard"] == ["true"] and 1 <= len(dag["inputs"]) <= 4
            and any(op == "require" for op, _ in ops)
            and any(op in ("G_UBFX", "G_SBFX") and any(a[0] != "lit" for a in args[1:]) for op, args in ops))


def premise_theorem(dag):
    """The operands of the two fields are equal under the premises (GMIR/FieldFolds.lean)."""
    cases = " <;> ".join(f"cases e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.all false in
open GMIR.DivisionFolds GMIR.FactFolds GMIR.FieldFolds in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  clear he hg
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [Expr.eval, Op.eval]
    {cases}
  all_goals divisionCases
  all_goals fieldFold
"""


def buffer_mask(dag, src, dst):
    nodes = dag["nodes"]

    def match(ref, op, widths, slot=0):
        if ref[0] == "n" and ref[2] == slot and nodes[ref[1]][:2] == [op,widths]:
            return nodes[ref[1]][2]

    lhs = match(src, "G_AND", [128])
    rhs = match(dst, "G_MERGE_VALUES", [128])
    if not lhs or not rhs or len(rhs) != 2 or lhs[0][0] != "in":
        return None
    p, padded = lhs
    low, high = rhs
    wide = match(padded, "G_OR", [128])
    masked = match(low, "G_AND", [64])
    if not wide or wide[1] != ["lit",128,"ffffffffffffffffffff000000000000"] or not masked:
        return None
    if match(high, "G_UNMERGE_VALUES", [64,64], 1) != [p] or masked[0] != ["n",high[1],0]:
        return None
    ext = match(wide[0], "G_ZEXT", [128])
    pad = match(masked[1], "G_OR", [64])
    if not ext or not pad or pad[1] != ["lit",64,"ffff000000000000"]:
        return None
    m = pad[0]
    if ext[0][0] == "in" and ext[0][2] == 48 and match(m, "G_ZEXT", [64]) == ext:
        return f"bufferIndexMask e (.input {p[1]}) (.input {ext[0][1]})"
    if m[0] == "in" and match(ext[0], "G_TRUNC", [48]) == [m]:
        mask = f"(.input {m[1]})"
    elif m[0] == "lit" and ext[0] == ["lit",48,m[2][-12:]]:
        mask = f"(.lit 0x{m[2]})"
    else:
        return None
    return f"bufferMask e (.input {p[1]}) {mask}"


def field_step(dag, src, dst):
    from mir import INTRINSIC     # mir.py reads the families.
    nodes = dag["nodes"]
    if src[0] != "n":
        return None
    op, widths, args = nodes[src[1]]
    if op not in ("G_UBFX", "G_SBFX", INTRINSIC+"ubfe", INTRINSIC+"sbfe"):
        return None
    w, = widths
    x, off, size = args
    if x[0] != "in" or size[0] != "lit":
        return None
    k = int(size[2],16)
    val = f"(e.read {w} {x[1]})"
    if op.startswith(INTRINSIC):
        if k % w or dst[0] != "lit" or int(dst[2],16) or off[0] == "n":
            return None
        offset = f"(e.read 32 {off[1]})" if off[0] == "in" else f"(.val 0x{off[2]})"
        signed = str(op.endswith("sbfe")).lower()
        return (f"zeroMaskedField {signed} {val} {offset} (.val {k}) "
                "(by intro v h; cases h; decide)")
    if off[0] != "lit" or int(off[2],16):
        return None
    if k == w and x == dst:
        return f"fullBitField {str(op == 'G_SBFX').lower()} {val}"
    if op != "G_UBFX" or dst[0] != "n":
        return None
    kind, _, operands = nodes[dst[1]]
    if kind != "G_AND" or operands[0] != x:
        return None
    mask = operands[1]
    if mask[0] == "n":
        shift, _, refs = nodes[mask[1]]
        if shift != "G_LSHR" or refs[0][0] != "lit" or refs[1][0] != "n":
            return None
        sub, _, amounts = nodes[refs[1][1]]
        if (int(refs[0][2],16) != (1 << w)-1 or sub != "G_SUB" or w >= 1 << size[1] or
                amounts[0][0] != "lit" or int(amounts[0][2],16) != w or amounts[1] != size):
            return None
    elif mask[0] != "lit" or int(mask[2],16) != (1 << k)-1:
        return None
    return f"refineEq (lowField {val} {k} {(1 << k)-1} (by decide))"


FAMILY = Family(
    name="fields",
    operations=(
        Operation("G_MERGE_VALUES", 2, merge_types, merge_text, merge, True, variadic=True, defined=True, planned=False,
                  limits=lambda outs, ins, extra, args: len(ins) <= PARTS),
        # N equal parts are N instructions `.part a k` of the Lean program, next to each other and with the same operand
        # (GMIR/Region.lean: `extractBits (k * w)`). The operation is deterministic, so the parts come from one value.
        Operation("G_UNMERGE_VALUES", 1, unmerge_types, ".part {0} {slot}", unmerge, True, defined=True,
                  outs=lambda first, w: [w] * (first // w if w else 0),
                  limits=lambda outs, ins, extra, args: len(outs) <= PARTS),
        Operation("G_EXTRACT", 1, lambda outs, ins, extra: inside(ins[0], outs[0], extra), ".extract {extra} {0}",
                  lambda shape: lambda a, at=int(shape.extra): a >> at, True, defined=True, immediate=NUMBER),
        Operation("G_INSERT", 2, lambda outs, ins, extra: ins[0] == outs[0] and inside(outs[0], ins[1], extra),
                  ".insert {extra} {0} {1}", insert, True, defined=True, immediate=NUMBER),
        # GenericOpcodes.td gives one type to the offset and the size.
        *(Operation(name, 3, lambda outs, ins, extra: ins[0] == outs[0] and ins[1] == ins[2],
                    field_text(str(sign).lower()), field(sign), True,
                    defined=True, planned=False, literals=1, limits=field_limits)
          for name, sign in (("G_UBFX", False), ("G_SBFX", True))),
    ),
    strategies=(Strategy("fieldFacts", 45, premise_candidate, premise_theorem), Strategy("fields", 60, candidate, theorem),
                Strategy("scalars", 110, _scalars.candidate, _scalars.theorem)),
    steps=(Step("bufferMask", buffer_mask), Step("bitField", field_step)),
    tests=("test_bits", "test_fields"),
    document="docs/families/fields.md",
    lemmas=("GMIR/Fields.lean", "GMIR/Parts.lean", "GMIR/FieldRules.lean", "GMIR/BitFieldBounds.lean", "GMIR/ScalarFolds.lean",
            "GMIR/FieldFolds.lean"),
)
