"""Lane-wise operations, integer reductions and bit conversions of fixed-length vectors.

region_vector.py calls `accepts` and `emit` for each operation with a vector operand or
result that it does not know. Nothing here says what an operation computes:

* A lane-wise operation becomes one scalar instruction for each lane, with the key and
  the flags of the vector operation. The scalar rules of region_program.py then decide.
  `LaneOp.lower_sound` in GMIR/VectorLanes.lean is about these instructions. An operation with two
  results has one instruction with two results for each lane (`LanePair.lower_sound` in GMIR/VectorPairs.lean).
* A reduction becomes a chain of the scalar operation, first lane first
  (`Reduction.lower_sound`).
* `G_BITCAST` and `G_UNMERGE_VALUES` split each lane into equal pieces and join them
  with `G_MERGE_VALUES` (`Cast.lower_sound` in GMIR/VectorCast.lean).

Semantic sources at the model pin 37a1706d0eac1774701a0a44d9fb4fa542f56fde:

* GenericOpcodes.td gives the operands that have one type. MachineVerifier.cpp gives the
  rules for the number of lanes: the extensions and truncations, G_ICMP, G_SCMP, G_UCMP,
  G_SELECT, and "all scalars or all vectors" for a shift and a rotate. G_MERGE_VALUES has no vector form. G_UBFX and
  G_SBFX have no vector result, and the source has the type of the result. The verifier accepts a vector offset and size
  of a scalar result, and no source gives them a meaning (AMB.BFX_VECTOR_RANGE of docs/phase27/forms.md).
* Utils.cpp, canCreateUndefOrPoison: no lane-wise operation here creates poison, except for
  a shift amount that is too large and for a flag. LangRef.md: these apply to each lane.
* LangRef.md, udiv, sdiv, urem and srem: "For vectors, if any element of the divisor is zero, the operation has
  undefined behavior", and a signed overflow has it too. So the operation traps if one lane traps
  (`LaneOp.lower_traps`). A lane that the function does not use counts too.
* GenericOpcodes.td, G_UADDO to G_SSUBE, G_UMULO, G_SMULO, G_UDIVREM and G_SDIVREM: the values have one type, and the
  carries have one type. No source says what a carry with another number of lanes than the values means.
* GenericOpcode.md, G_ICMP and G_SELECT: a truth value is zero or non-zero, and the target decides the content of a lane.
  `setBooleanVectorContents(ZeroOrOneBooleanContent)` in SIISelLowering.cpp makes it 0 or 1 for AMDGPU, as for a scalar.
  AArch64 has 0 or all ones for a lane, and a consumer that reads another value has no single meaning. So the rules of
  families/truths.py apply to each lane only if `Values.truth` is true. Without it such a form stays opaque.
* A G_SELECT with a scalar condition selects one of the two vectors (MachineVerifier.cpp,
  "Scalar condition select on a vector is valid").
* GenericOpcode.md, "Integer/bitwise reductions": the reduction uses the element type. If the
  result is wider, its high bits are unspecified, as for G_ANYEXT. A narrower result has no
  rule. The order of the lanes does not matter (`Lanes.reduce_perm`).
* LangRef.md, vector type and bitcast: in a little-endian layout lane 0 has the lowest bits,
  and in a big-endian layout the highest. The split/merge tree always works low bits first.
* LangRef.md, bitcast: "as if the value had been stored to memory and read back". So a result
  lane is poison if one of its bits comes from a poison lane.

A gap. For two vectors whose elements are not whole bytes, the sources do not say if a poison
lane spreads to the other lanes of a byte or of the complete value: LangRef.md goes through an
integer of the total width, `LegalizerHelper::lowerBitcast` goes through one integer for some
shapes and through single lanes for others. These forms stay opaque, so they get no verdict.
"""
from math import gcd
import re

from families.fields import PACKED_WIDTH
from family import PARTS
from mir import Invalid, Unsupported
import families
from pairs import CARRY, DIVREM, PAIRS
import region_vector_types as rv
import traps

SAME = frozenset(f"G_{x}" for x in (
    "ADD SUB MUL AND OR XOR SMIN SMAX UMIN UMAX ABS ABDS ABDU SAVGCEIL SAVGFLOOR UAVGCEIL UAVGFLOOR SADDSAT UADDSAT "
    "SSUBSAT USUBSAT SMULH UMULH CLMUL CLMULH CLMULR BSWAP BITREVERSE SEXT_INREG").split())
TRAPS = frozenset(("G_SDIV", "G_UDIV", "G_SREM", "G_UREM", *DIVREM))
CASTS = frozenset(f"G_{x}" for x in "TRUNC ZEXT SEXT ANYEXT TRUNC_SSAT_S TRUNC_SSAT_U TRUNC_USAT_U".split())
COMPARES = frozenset(("G_ICMP", "G_SCMP", "G_UCMP"))
SHIFTS = frozenset(f"G_{x}" for x in "SHL LSHR ASHR ROTL ROTR".split())
# The last operand has its own type, and the verifier has no rule for its number of lanes.
AMOUNTS = SHIFTS | {"G_USHLSAT", "G_SSHLSAT", "G_FSHL", "G_FSHR"}
COUNTS = frozenset(f"G_{x}" for x in "CTPOP CTLZ CTTZ CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON".split())
LANEWISE = SAME | TRAPS | CASTS | COMPARES | AMOUNTS | COUNTS | PAIRS | {"G_SELECT"}
SCALAR_ONLY = frozenset(("G_UBFX", "G_SBFX", "G_MERGE_VALUES"))
REDUCTIONS = {f"G_VECREDUCE_{x}": f"G_{x}" for x in "ADD MUL AND OR XOR SMAX SMIN UMAX UMIN".split()}
# These have no rule for a register of a floating-point type. region_graph.py gives such an instruction two gaps, so
# `accepts` rejects it.
INTEGER = LANEWISE | REDUCTIONS.keys() | {"G_BITCAST", "G_UNMERGE_VALUES"}


def accepts(ins):
    """The operation belongs to this file, and its import found no other gap than the vector types."""
    op = ins["opKey"].partition(" ")[0].partition(":")[0]
    unknowns = (ins["effects"] or {}).get("unknowns")
    if op in ("G_EXTRACT", "G_INSERT"):
        return (unknowns == ["unmodeled-type"] and not ins["writes"] and not ins["flags"]
                and not any(v for k, v in ins["effects"].items() if k != "unknowns")
                and bool(re.fullmatch(r"G_(EXTRACT|INSERT):[0-9]+", ins["opKey"])))
    if op in LANEWISE - {"G_ANYEXT"} | SCALAR_ONLY:
        return unknowns == ["unmodeled-type"]
    if op == "G_ANYEXT":
        return ins["opKey"] == op and unknowns == [rv.NONDETERMINISTIC]
    if op in ("G_BITCAST", "G_UNMERGE_VALUES"):
        # An unmerge has two or more results. region_graph.py does not check this for a vector type.
        return ins["opKey"] == op and unknowns == ["unmodeled-type"] and (op == "G_BITCAST" or len(ins["defs"]) > 1)
    return op in REDUCTIONS and ins["opKey"] == op and unknowns == ["unmodeled-opcode"]


def paired(ins):
    """Each lane of the operation has two results."""
    return ins["opKey"] in PAIRS


def wide_carry(ins):
    """The operation has two results, and a lane of the second one is a truth value of more than one bit."""
    return ins["opKey"] in PAIRS - DIVREM and (rv.shape(ins["defs"][-1]) or (0, 1))[1] > 1


def results(ins, n):
    """The lanes of each result of an operation with two results."""
    name = ins["id"]
    return [[f"{name}:{k}#0" for k in range(n)],
            [f"{name}:{n + k}#0" if wide_carry(ins) else f"{name}:{k}#1" for k in range(n)]]


def reinterprets(ins):
    """The operation joins or splits lanes, so the result depends on the layout."""
    op, types = ins["opKey"].partition(" ")[0], [*ins["defs"], *(r["type"] for r in ins["reads"])]
    widths = {rv.shape(t)[1] if rv.shape(t) else rv.scalar(t) for t in types}
    return op in ("G_BITCAST", "G_UNMERGE_VALUES") and accepts(ins) and len(widths) > 1


def emit(ins, known, out):
    """Append the instructions of one operation to the emitter `out`.

    Raise `Invalid` for a form that MachineVerifier rejects, and `Unsupported` for a form without a rule here.
    """
    op = ins["opKey"].partition(":")[0]
    if op in ("G_EXTRACT", "G_INSERT"):
        return field(ins, known, out, op == "G_INSERT")
    if op in ("G_UBFX", "G_SBFX") and len(ins["defs"]) == 1 and len(ins["reads"]) == 3 and rv.scalar(ins["defs"][0]) and \
            ins["reads"][0]["type"] == ins["defs"][0]:
        if ins["reads"][1]["type"] != ins["reads"][2]["type"]:      # GenericOpcodes.td: both are `type1`.
            raise Invalid(f"{op} offset and size types differ: {rv.typed(ins)}")
        raise Unsupported("operand-type")
    if op in SCALAR_ONLY:
        raise Invalid(f"{op} has no vector form: {rv.typed(ins)}")
    if op in LANEWISE:
        return lanewise(op, ins, known, out)
    if ins["flags"]:
        raise Unsupported("unmodeled-flag")
    if len(ins["reads"]) != 1 or not ins["defs"] or len(ins["defs"]) > 1 and op != "G_UNMERGE_VALUES":
        raise Invalid(f"{op} operand list: {rv.typed(ins)}")
    return (reduction if op in REDUCTIONS else unmerge if op == "G_UNMERGE_VALUES" else bitcast)(op, ins, known, out)


def field(ins, known, out, insert):
    """LegalizerHelper.cpp:9986-10110. Project only complete, equal-width integer elements."""
    if known.little is not True or len(ins["defs"]) != 1 or len(ins["reads"]) != 1 + insert:
        raise Unsupported("operand-type")
    to, source = ins["defs"][0], ins["reads"][0]
    if not rv.shape(source["type"]) or insert and to != source["type"]:
        raise Unsupported("operand-type")
    n, width = rv.shape(source["type"])
    part = ins["reads"][1]["type"] if insert else to
    size, bits = rv.shape(part) or (1, rv.scalar(part))
    start, rem = divmod(int(ins["opKey"].split(":")[1]), width)
    if rem or bits != width or size >= n or start + size > n:
        raise Unsupported("unaligned or unsupported vector field")
    lanes = known.lanes(source)
    if insert:
        value = ins["reads"][1]
        lanes = [*lanes[:start], *(known.lanes(value) if size > 1 else [value]), *lanes[start + size:]]
    else:
        lanes = lanes[start:start + size]
    if rv.shape(to):
        for k, read in enumerate(lanes):
            out.lane(k, "COPY", f"i{width}", read)
    else:
        out.add(ins["id"], "COPY", to, lanes)


def lanewise(op, ins, known, out):
    from region_graph import check_operands  # region_graph.py imports region_vector.py.

    def invalid(text):
        raise Invalid(f"{op} {text}: {rv.typed(ins)}")
    if op in PAIRS:
        return two_results(op, ins, known, out, invalid)
    if len(ins["defs"]) != 1:
        invalid("needs one result")
    types = [ins["defs"][0], *(r["type"] for r in ins["reads"])]
    shapes = [rv.shape(t) for t in types]
    if any(s is None and rv.scalar(t) is None for s, t in zip(shapes, types)):
        raise Unsupported("unmodeled-type")
    # The operands for which the verifier has no rule that connects them with the result.
    free = {len(types) - 1} if op in AMOUNTS else {1} if op in COUNTS else set()
    whole = op == "G_SELECT" and len(types) > 1 and shapes[1] is None
    lanes = (shapes[0] or next(s for s in shapes if s))[0]
    for k, s in enumerate(shapes):
        if whole and k == 1 or s and s[0] == lanes:
            continue
        if k in free and (s or op not in SHIFTS):
            raise Unsupported("operand-type")
        invalid("operands need the same number of lanes")
    elements = [f"i{s[1]}" if s else t for s, t in zip(shapes, types)]
    # The place of a truth value in `types`: the result of a comparison, or the condition of a selection.
    at = {"G_ICMP": 0, "G_SELECT": 1}.get(op)
    wide = at is not None and shapes[at] and shapes[at][1] > 1 and known.truth and elements[at]
    if wide:
        elements[at] = "i1"
    if op == "G_ANYEXT":
        if len(types) != 2 or ins["flags"]:
            raise Unsupported("unmodeled-opcode")
        if shapes[1][1] >= shapes[0][1]:
            invalid("operand types")
    else:
        rule = families.OPERATIONS[op]
        reason = rule.gap and rule.gap(*([int(t[1:]) for t in ts] for ts in (elements[:1], elements[1:])))
        if reason:
            raise Unsupported(reason)
        check_operands(ins["opKey"], elements[:1], elements[1:])
    reads = [[r] * lanes if s is None else known.lanes(r) for r, s in zip(ins["reads"], shapes[1:])]
    for k in range(lanes):
        if wide and op == "G_ICMP":
            bit = out.add(f"{ins['id']}:b{k}", ins["opKey"], "i1", [r[k] for r in reads], flags=ins["flags"])
            out.lane(k, "G_ZEXT", wide, bit)
            continue
        if wide:
            reads[0][k] = out.aux(f"t{k}", "TRUTH", "i1", reads[0][k])
        out.lane(k, ins["opKey"], elements[0], *(r[k] for r in reads), flags=ins["flags"],
                 unknowns=[rv.NONDETERMINISTIC] if op == "G_ANYEXT" else None)
        if op in TRAPS:
            # As region_graph.py writes a scalar division. `settle` removes the effect for a harmless divisor.
            out.out[-1].update(effects=dict(ins["effects"], unknowns=[], mayTrap=True))


def two_results(op, ins, known, out, invalid):
    from region_graph import check_operands
    defs, reads = ins["defs"], ins["reads"]
    if len(defs) != 2 or len(reads) != 2 + (op in CARRY):
        invalid("operand list")
    values = [defs[0], *(r["type"] for r in reads[:2]), *defs[1:] * (op in DIVREM)]
    carries = [] if op in DIVREM else [defs[1], *(r["type"] for r in reads[2:])]
    if len(set(values)) != 1 or len(set(carries)) > 1:
        invalid("operand types")
    if rv.shape(values[0]) is None:
        raise Unsupported("unmodeled-type")
    n, w = rv.shape(values[0])
    if carries and (rv.shape(carries[0]) or (0,))[0] != n or wide_carry(ins) and not known.truth:
        raise Unsupported("operand-type")
    second = f"i{w}" if op in DIVREM else "i1"
    check_operands(op, [f"i{w}", second], [f"i{w}"] * 2 + ["i1"] * (op in CARRY))
    lanes = [known.lanes(r) for r in reads]
    for k in range(n):
        row = [x[k] for x in lanes]
        if wide_carry(ins):
            row[2:] = [out.aux(f"t{k}", "TRUTH", "i1", x) for x in row[2:]]
        bit = dict(out.lane(k, op, f"i{w}", *row, also=[second]), type=second, **{"def": f"{ins['id']}:{k}#1"})
        if wide_carry(ins):
            out.lane(n + k, "G_ZEXT", f"i{rv.shape(carries[0])[1]}", bit)
        if op in DIVREM:
            out.out[-1].update(effects=dict(ins["effects"], unknowns=[], mayTrap=True))


def settle(instrs):
    """Two facts about constants, which region_graph.py has for scalar instructions.

    A lane that is a copy of a constant is read as this constant. The definition of the constant dominates the copy
    and so each reader. The search then sees the constant, as in a scalar instruction. A lane division by a constant
    for which it never traps has no effect.
    """
    rows = {f"{i['id']}#0": i for i in instrs if i["opKey"] in ("const", "COPY") and i["defs"]}
    copies = {name for name, i in rows.items() if i["opKey"] == "COPY" and (rv.computes(i) or rv.moves(i))}

    def constant(read):
        """The name and the value of the constant that the read gives, or None. A block that never runs can have a cycle of copies."""
        name, seen = read.get("def"), set()
        while name in rows and name not in seen and rows[name]["opKey"] == "COPY":
            seen.add(name)
            name = rows[name]["reads"][0].get("def")
        return (name, int(rows[name]["reads"][0]["imm"], 16)) if name in rows and name not in seen else None
    for i in instrs:
        found = [constant(r) for r in i["reads"]]
        if rv.computes(i) and (i["effects"] or {}).get("mayTrap") and traps.safe(
                i["opKey"], int(i["defs"][0][1:]), found[1] and found[1][1]):
            i["effects"] = None
        i["reads"] = [dict(r, **{"def": c[0]}) if c and r["def"] in copies else r for r, c in zip(i["reads"], found)]


def reduction(op, ins, known, out):
    to, source = ins["defs"][0], ins["reads"][0]
    if rv.scalar(to) is None:
        if rv.shape(to):
            raise Invalid(f"{op} needs a scalar result: {rv.typed(ins)}")
        raise Unsupported("unmodeled-type")
    if rv.shape(source["type"]) is None:
        raise Unsupported("unmodeled-type")
    n, w = rv.shape(source["type"])
    if rv.scalar(to) < w:
        raise Unsupported("operand-type")
    wide, (last, *rest) = rv.scalar(to) > w, known.lanes(source)
    for k, x in enumerate(rest, 1):
        name = ins["id"] if k == n - 1 and not wide else f"{ins['id']}:r{k}"
        last = out.add(name, REDUCTIONS[op], f"i{w}", [last, x])
    if wide:
        out.add(ins["id"], "G_ANYEXT", to, [last], [rv.NONDETERMINISTIC])


def parts(ty, known, read=None):
    """(number of lanes, width of a lane, reads). An integer is one lane."""
    if rv.shape(ty):
        return *rv.shape(ty), read and known.lanes(read)
    # A scalar container can be as wide as a complete v16s64. This
    # does not change the lane width or enable general wide arithmetic.
    match = re.fullmatch(r"i([1-9][0-9]{0,3})", ty)
    if not match or int(match[1]) > PACKED_WIDTH:
        raise Unsupported("unmodeled-type")
    return 1, int(match[1]), read and [read]


def bitcast(op, ins, known, out):
    to, source = ins["defs"][0], ins["reads"][0]
    (m, w, _), (n, v, lanes) = parts(to, known), parts(source["type"], known, source)
    if m * w != n * v:
        raise Invalid(f"{op} sizes must match: {rv.typed(ins)}")
    if to == source["type"]:
        raise Invalid(f"{op} must change the type: {rv.typed(ins)}")

    def place(k, key, *reads):
        return out.lane(k, key, f"i{w}", *reads) if rv.shape(to) else out.add(ins["id"], key, to, reads)
    if v == w:
        # `<2 x s16>` and `<2 x i16>` are two types of LLVM with equal lanes. The byte order does not matter.
        for k, x in enumerate(lanes):
            place(k, "COPY", x)
    else:
        regroup(out, known, lanes, v, w, m, place)


def unmerge(op, ins, known, out):
    """The parts of a vector: smaller vectors, or integers of any width with the same total size."""
    to, source = ins["defs"][0], ins["reads"][0]
    if len(set(ins["defs"])) != 1:
        raise Invalid(f"{op} result types differ: {rv.typed(ins)}")
    (m, w, _), (n, v, lanes) = parts(to, known), parts(source["type"], known, source)
    if m * w * len(ins["defs"]) != n * v or rv.shape(to) and (not rv.shape(source["type"]) or v != w):
        raise Invalid(f"{op} operand types: {rv.typed(ins)}")

    def place(k, key, *reads):
        return out.lane(k, key, f"i{w}", *reads)
    if v == w:
        for k, x in enumerate(lanes):
            place(k, "COPY", x)
    else:
        regroup(out, known, lanes, v, w, m * len(ins["defs"]), place)


def fans(count):
    """The levels of G_MERGE_VALUES for `count` pieces, or None."""
    out = []
    while count > PARTS:
        step = next((p for p in range(PARTS, 1, -1) if count % p == 0), None)
        if step is None:
            return None
        out.append(step)
        count //= step
    return out + [count] * (count > 1)


def regroup(out, known, lanes, v, w, m, place):
    """Put the bits of `lanes`, which have the width `v`, in `m` lanes of the width `w`. `place` writes one result."""
    if known.little is None:
        raise Unsupported("vector-layout")
    if not known.little:
        # GMIR.Cast.lower_sound_endian. Reverse whole source lanes, then
        # name the result slots in logical order. Keep each piece LSB first.
        lanes = lanes[::-1]
        emit = place

        def place(k, key, *reads):
            return emit(m - 1 - k, key, *reads)
    if len(lanes) > 1 and m > 1 and (v % 8 or w % 8):
        raise Unsupported("bitcast-poison")
    g = gcd(v, w)
    q, levels = v // g, fans(w // g)
    if levels is None:
        raise Unsupported("bitcast-pieces")
    if v > rv.MAX_WIDTH and g == w and q <= PARTS:
        # Keep a wide scalar in the packing domain. Each projection reads
        # the same word, including its whole-word poison.
        ty = f"i{w}"
        name = out.ins["id"] + ":parts"
        out.add(name, "G_UNMERGE_VALUES", ty, lanes, also=[ty] * (q - 1))
        for k in range(q):
            place(k, "COPY", {"def": f"{name}#{k}", "type": ty})
        return
    if q > 1:
        amounts = [out.const(f"a{j}", j * g, v.bit_length()) for j in range(1, q)]
        shifted = [[x, *(out.aux(f"h{i}x{j}", "G_LSHR", f"i{v}", x, a) for j, a in enumerate(amounts, 1))]
                   for i, x in enumerate(lanes)]
        pieces = [x for row in shifted for x in row]
        lanes = [out.aux(f"p{k}", "G_TRUNC", f"i{g}", x) if levels else place(k, "G_TRUNC", x)
                 for k, x in enumerate(pieces)]
    for level, p in enumerate(levels):
        g *= p
        groups = [lanes[k:k + p] for k in range(0, len(lanes), p)]
        lanes = [out.aux(f"m{level}x{k}", "G_MERGE_VALUES", f"i{g}", *row) if level < len(levels) - 1 else
                 place(k, "G_MERGE_VALUES", *row) for k, row in enumerate(groups)]
