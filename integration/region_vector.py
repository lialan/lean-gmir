"""Fixed-length vectors: one value for each lane.

`lower` changes one FlowGraph/v1 document in which a register can have a type
such as `<4 x i32>` to a document in which each value is a scalar. A lane is
an ordinary value with its own poison. So the search, the certificates, the
function theorem, the refutation and strict replay need no rule for vectors,
and each lane operation has the meaning of the scalar operation.

GMIR/Vector.lean states the typed operations and proves that the instructions
below compute them. `VectorOp.lower` there writes the same instructions in the
same order. tests/test_vector.py compares the two.

region_vector_ops.py has the lane-wise operations, the reductions and the bit
conversions. region_float_lanes.py has the operations on floating-point lanes. A lane
of `<2 x f16>` has the type `f16`, so its format is not lost. Each instruction with such a
type keeps the gap `unmodeled-type` until region_float.py reads it.

Names. Lane `k` of a vector that instruction `I` defines is

    I~k#0    COPY and G_PHI, which only move a value
    I:k#0    each other operation. If `I` has several results, `k` counts the lanes of all of them. An
             operation of `region_vector_ops.PAIRS` has one instruction with two results for each lane: `I:k#0`, `I:k#1`.
    I#k      an operation that this file does not know. It stays one opaque
             instruction, its key gets the vector types, and there is no claim.
    I:dk#0   the value that instruction I reads from an IMPLICIT_DEF register, or from a lane of one

An IMPLICIT_DEF register has no value, and each instruction that uses it reads a new one. All operands of
one instruction with this register read the same value (region_choice.py has the sources). The lanes of an
operation are several instructions here, so `lower` writes this value as one instruction before them.

Lane `k` of the physical location `$r` with the type `<n x iw>` is the location
`$r[k:nxiw]`. The name has the shape, so two shapes of one register are never
the same lane. `check_views` rejects a pair of functions that differ in it, for the entry registers and for the exits.

Semantic sources at the model pin 37a1706d0eac1774701a0a44d9fb4fa542f56fde:

* MachineVerifier.cpp gives the legal operand types, subvector indices and masks.
  An index register has the type VectorIdxTy: AMDGPUISelLowering.cpp, getVectorIdxWidth, gives 32 bits.
  AArch64ISelLowering.h gives 64 bits for AArch64, including ILP32.
* LangRef.md, insertelement and extractelement: the index is unsigned, and the
  result is poison if the index is not a position of the vector. GlobalISel/Utils.cpp,
  canCreateUndefOrPoison, has the same rule for the generic opcodes: poison only, and
  for each index that is not a constant below the element count. A poison index gives a
  poison result. For an insertion the complete vector is poison, not one lane.
* LangRef.md, shufflevector: an undef mask element gives a poison lane.
  canCreateUndefOrPoison: -1 creates poison and not undef. MachineOperand.cpp prints -1
  as `undef`. No rule gives another negative number a meaning, so it is a gap.
* GenericOpcode.md: G_BUILD_VECTOR_TRUNC and G_SPLAT_VECTOR truncate a larger operand.
  At the pin the verifier permits G_SPLAT_VECTOR with a fixed-length result.
* LangRef.md, freeze: each lane of a vector is frozen on its own.
"""
import re

from indexed import dynamic_element
from mir import Invalid, Unsupported
import region_vector_ops
from region_core.contract import uses_entry
from region_core.graph.model import Graph
from region_core.storage import ALIAS, clashing, view

VECTOR = re.compile(r"<([1-9][0-9]*) x (?:[si]([1-9][0-9]*)|(f16|bf16|f32|f64))>")
# A longer vector stays opaque. The number of instructions is a multiple of the number of lanes.
MAX_LANES = 64
MAX_WIDTH = 256
INDEX_WIDTH = 32
STRUCTURE = ("G_BUILD_VECTOR", "G_BUILD_VECTOR_TRUNC", "G_SPLAT_VECTOR", "G_CONCAT_VECTORS", "G_EXTRACT_SUBVECTOR",
             "G_INSERT_SUBVECTOR", "G_EXTRACT_VECTOR_ELT", "G_INSERT_VECTOR_ELT", "G_SHUFFLE_VECTOR")
FLOATS = frozenset(("f16", "bf16", "f32", "f64"))
# The lanes of these have a nondeterministic value. The function model of region_choice.py states them.
CHOICES = ("G_IMPLICIT_DEF", "G_FREEZE", "IMPLICIT_DEF")
NONDETERMINISTIC = "nondeterministic-value"


def shape(ty):
    """(lanes, element width) of a fixed-length vector that this file models, or None.

    LLT has no vector with one lane: it is a scalar.
    """
    m = VECTOR.fullmatch(ty or "")
    n, w = (int(m[1]), int(m[2] or m[3].lstrip("bf"))) if m else (0, 0)
    return (n, w) if 2 <= n <= MAX_LANES and w <= MAX_WIDTH else None


def lane_type(ty):
    """The type of one lane of a vector type that `shape` accepts. A floating-point lane keeps its format."""
    m = VECTOR.fullmatch(ty)
    return m[3] or f"i{m[2]}"


def scalar(ty):
    """The width of an integer type, or None."""
    m = re.fullmatch(r"i([1-9][0-9]*)", ty)
    return int(m[1]) if m and int(m[1]) <= MAX_WIDTH else None


def place(location, k, n, w):
    return f"{location}[{k}:{n}xi{w}]"


def owner(name):
    """The MIR instruction that an instruction or a definition of a rewritten document belongs to.

    The reader gives a MIR instruction the name `bb.B/K`. The name of each instruction that a family makes from it starts with
    this name (`region_graph.derived` checks it), so `bb.0/3:t0`, `bb.0/3.product` and `bb.0/3!2p` belong to `bb.0/3`.
    """
    m = re.match(r"bb\.\d+/\d+(?!\d)", name)
    return m[0] if m else re.split("[#:~]", name, maxsplit=1)[0]


def shared_read(name):
    """The instruction is the one value that all operands of a vector operation read from an IMPLICIT_DEF register."""
    return re.fullmatch(r".*:d[0-9]+", name) is not None


def moves(ins):
    """The instruction is a lane of a vector COPY, so it only passes a value on."""
    return "~" in ins["id"]


def computes(ins):
    """The instruction is a part of a vector operation."""
    return ":" in ins["id"]


def combines(ins):
    """The instruction is a part of an operation that can read one vector register in several operands."""
    return computes(ins) and ins["opKey"] not in CHOICES


def lanes_in(ins):
    """The number of lanes of each result of the MIR operation that this instruction belongs to. A scalar has 1.

    All results of a vector operation have the number of lanes of the first one, whose type is the first in the text.
    """
    m = re.match(r"<(\d+) x ", "".join(ins["origin"]["types"][:1]))
    return int(m[1]) if m else 1


def result(ins, slot):
    """The MIR result that has the value `slot` of this instruction. The lanes of one register have equal answers."""
    m = re.search(r"[~:](\d+)$", ins["id"])
    return slot, int(m[1]) // lanes_in(ins) if m else 0


def check_views(old, new, units):
    """Both functions must use the register of a vector with one name and one shape. `old` and `new` give the entry
    registers of the two functions, or the registers that their exits observe.

    Lanes of two shapes have different names, and so have a vector and a part of its register. Without this check, one
    register would be two independent inputs, and a pair of equal functions could get a counterexample. An entry register
    and an observed register can have two views: `settled` examines the order of the accesses in each function.
    `units` gives the storage units of a register name, or None. Two registers without lanes have the rules
    `register-alias` (region_graph.py) and `register-overlap` (contract.py).
    """
    views, owner = {}, {}
    for name in (*old, *new):
        register, form = view(name) or (name, None)
        if views.setdefault(register, form) != form:
            raise Unsupported("register-view: " + register)
    halves = {"_lo16", "_hi16"}
    for register in sorted(views):
        for unit in units(register) or ():
            for other in owner.setdefault(unit, []):
                if (views[register] or views[other]) and {register[-5:], other[-5:]} != halves:
                    raise Unsupported(f"register-view: {other} and {register}")
            owner[unit].append(register)


def entries(graph):
    """The locations whose value at the function entry the function uses. An exit can observe it too."""
    return [x for x in graph.locations if uses_entry(graph, x)]


def observed(graph):
    return [o["read"]["loc"] for x in graph.exits for o in x["observes"] if "loc" in o["read"]]


def settled(doc):
    """The gaps of the document after each vector register became lanes.

    A function can use one register with a vector type and with another type. The reader of MIR has the gap
    `register-view` for it. Each view has its own names now. If no read depends on a write to another view, as for a
    function that reads a vector at its start and returns an integer in the same register, the gap goes away. Else no
    region of the function can have a verdict (`ALIAS`).
    """
    from region_graph import separate       # region_graph.py imports this file.
    names, types = {}, {}
    rows = [r for i in doc["instrs"] for r in i["reads"] if "loc" in r]
    rows += [dict(loc=w["location"], type=w["value"]["type"]) for i in doc["instrs"] for w in i["writes"]]
    rows += [o["read"] for x in doc["exits"] for o in x["observes"] if "loc" in o["read"]]
    for r in rows:
        if view(r["loc"]) is None:
            continue    # The address of an object is no register, so it has no second view.
        names.setdefault(view(r["loc"])[0], set()).add(r["loc"])
        types.setdefault(r["loc"], set()).add(r["type"])
    lanes = {reg for reg, row in names.items() if any(view(x)[1] for x in row)}
    if not lanes or any(u["kind"] == ALIAS for u in doc["unknowns"]):
        return doc["unknowns"]
    if clashing(types) and not separate(doc["instrs"], doc["edges"], doc["exits"], clashing):
        return [*doc["unknowns"], dict(kind=ALIAS, at=None, detail=min(lanes))]
    return [u for u in doc["unknowns"] if not (
        u["kind"] == "register-view" and u["detail"] in lanes and all(len(types[x]) == 1 for x in names[u["detail"]]))]


def returned(doc):
    """The number of lanes of each value that an exit observes, one row for each exit in their order. A scalar has 1.

    The contract connects the exits of the two sides in this order (`contract.observations`).

    `leave` gives each lane its own slot, so a vector and as many scalars have equal lists of types. One operation
    can have several results, and the lanes of two results are not one vector.
    """
    lanes, rows = {i["id"]: lanes_in(i) for i in doc["instrs"]}, []
    for x in doc["exits"]:
        row = []
        for o in x["observes"]:
            m, at = re.fullmatch(r"((.+)[~:](\d+))#(\d+)", o["read"].get("def", "")), None
            if m:
                part, k = divmod(int(m[3]), lanes[m[1]])
                at = (m[2], m[4], part), k
            if at and at[1] and row and row[-1][0] == (at[0], at[1] - 1):
                row[-1] = at, row[-1][1] + 1
            else:
                row.append((at, 1))
        rows.append(tuple(n for _, n in row))
    return rows


def check_returns(old, new):
    """Both functions must return virtual registers of the same shapes."""
    if returned(old) != returned(new):
        raise Unsupported("return-shape")


def hexbits(value, w):
    return format(value, f"0{(w + 3) // 4}x")


def constant(value, w):
    return dict(imm=hexbits(value, w), type=f"i{w}")


def immediate(text, op):
    if not re.fullmatch(r"-?\d+", text):
        raise Unsupported(f"unmodeled {op} index {text}")
    return int(text)


def mask_of(text):
    """The mask of a shuffle. None is an `undef` element."""
    m = re.fullmatch(r"shufflemask\((.*)\)", text)
    items = [x.strip() for x in m[1].split(",")] if m else []
    if not items or not all(re.fullmatch(r"undef|-?\d+", x) for x in items):
        raise Unsupported("unmodeled shuffle mask " + text[:80])
    mask = [None if x in ("undef", "-1") else int(x) for x in items]
    if any(x is not None and x < 0 for x in mask):
        raise Unsupported("unmodeled shuffle mask " + text[:80])
    return mask


NO_EFFECTS = dict(mayRead=[], mayWrite=[], mustWrite=[], guardedWrites=[], events=[], unknowns=[])


class Emitter:
    """The instructions of one vector operation."""

    def __init__(self, ins):
        self.ins, self.out = ins, []

    def add(self, name, key, ty, reads, unknowns=None, flags=(), also=()):
        """Append one instruction and return a read of its first result. `also` has the types of the other results."""
        origin = self.ins["origin"]
        if ty in FLOATS and unknowns is None:
            unknowns = ["unmodeled-type"]  # region_float.py removes it.
        elif ty not in FLOATS and origin["types"][:1] and origin["types"][0] in FLOATS:
            # `region_float.declared` reads the format of the result there, and this value is an integer.
            origin = dict(origin, types=[])
        effects = None if unknowns is None else dict(self.ins["effects"] or NO_EFFECTS, unknowns=list(unknowns))
        self.out.append(dict(
            id=name, origin=origin, opKey=key, flags=list(flags), effects=effects, defs=[ty, *also], reads=list(reads),
            valueIdentity="structural" if unknowns is None else "unique", writes=[]))
        return dict({"def": name + "#0"}, type=ty)

    def aux(self, name, key, ty, *reads):
        return self.add(f"{self.ins['id']}:{name}", key, ty, reads)

    def const(self, name, value, w):
        return self.aux(name, "const", f"i{w}", constant(value, w))

    def lane(self, k, key, ty, *reads, unknowns=None, flags=(), also=()):
        return self.add(f"{self.ins['id']}:{k}", key, ty, reads, unknowns, flags, also)

    def undefined(self, ty, w):
        """A poison value of a floating-point type."""
        bits = self.aux("p", "G_SHL", f"i{w}", *self.poison(w))
        return self.add(f"{self.ins['id']}:q", "G_BITCAST", ty, [bits], ["unmodeled-type"])

    def poison(self, w):
        """The operands of a left shift by the width of the value, which is poison."""
        return self.const("z", 0, w), self.const("a", w, w.bit_length())


def typed(ins):
    """The operand and result types of a vector operation. They stay in the key of an opaque instruction."""
    return f"[{', '.join(r['type'] for r in ins['reads'])} -> {', '.join(ins['defs'])}]"


def untyped(key):
    """(key, operand types, result types) of an opaque instruction whose key has the types of `typed`, or None."""
    m = re.fullmatch(r"(.*) \[(.*) -> (.*)\]", key)
    return (m[1], *([t for t in m[k].split(", ") if t] for k in (2, 3))) if m else None


def structural(ins, known):
    """Lower one operation of `STRUCTURE`, of region_vector_ops.py or of region_float_lanes.py. `ins` has vector types and
    `known` gives lanes and constants.

    Raise `Invalid` for a form that MachineVerifier rejects, and `Unsupported` for a form without a rule here.
    """
    op, _, rest = ins["opKey"].partition(" ")
    types, out = [r["type"] for r in ins["reads"]], Emitter(ins)
    if op not in STRUCTURE:
        (region_float_lanes if region_float_lanes.accepts(ins) else region_vector_ops).emit(ins, known, out)
        return out.out
    if ins["flags"]:
        raise Unsupported("unmodeled-flag")
    if len(ins["defs"]) != 1 or not types:
        raise Invalid(f"{op} operand list")
    to = ins["defs"][0]
    shapes = [shape(t) for t in types]
    lanes = [known.lanes(r) if s else None for r, s in zip(ins["reads"], shapes)]

    def want(condition, text):
        if not condition:
            raise Invalid(f"{op} {text}: {typed(ins)}")

    def modeled(*items):
        """A type outside this file. The verifier can permit it."""
        if any(x is None for x in items):
            raise Unsupported("unmodeled-type")

    def immediates(count):
        if bool(rest) != bool(count):
            raise Unsupported("unmodeled-opcode")
    result = shape(to)
    ty = lane_type(to) if result else to
    # The index of an element is an integer. Each other lane and scalar must have the format of the result.
    values = types[:-1] if op in ("G_EXTRACT_VECTOR_ELT", "G_INSERT_VECTOR_ELT") else types
    formats = {ty, *(lane_type(t) if shape(t) else t for t in values)}
    real = not formats.isdisjoint(FLOATS)
    if real and len(formats) != 1:
        raise Unsupported("operand-type")  # The verifier has no rule for the format.
    if op != "G_EXTRACT_VECTOR_ELT":
        modeled(result)
        n, w = result
    if op in ("G_BUILD_VECTOR", "G_BUILD_VECTOR_TRUNC", "G_SPLAT_VECTOR"):
        immediates(0)
        widths = [w] * len(types) if real else [scalar(t) for t in types]
        want(not any(shapes), "needs scalar operands")
        modeled(*widths)
        want(len(set(widths)) == 1, "operand types differ")
        v, splat = widths[0], op == "G_SPLAT_VECTOR"
        want(len(types) == (1 if splat else n), "needs an operand for each element" if not splat else "needs one operand")
        want(v == w if op == "G_BUILD_VECTOR" else v > w or splat and v == w, "element type")
        for k in range(n):
            out.lane(k, "G_TRUNC" if v > w else "COPY", ty, ins["reads"][0 if splat else k])
    elif op == "G_CONCAT_VECTORS":
        immediates(0)
        modeled(*shapes)
        want(len(types) >= 2 and len(set(shapes)) == 1 and n == shapes[0][0] * len(types), "element count")
        if shapes[0][1] != w:
            raise Unsupported("operand-type")  # The verifier has no rule for the element type.
        for k, x in enumerate(x for row in lanes for x in row):
            out.lane(k, "COPY", ty, x)
    elif op in ("G_EXTRACT_SUBVECTOR", "G_INSERT_SUBVECTOR"):
        immediates(1)
        modeled(*shapes)
        insert = op == "G_INSERT_SUBVECTOR"
        want(len(types) == (2 if insert else 1), "operand list")
        at, part = immediate(rest, op), shapes[1] if insert else result
        want(shapes[0][1] == part[1] == w and (not insert or shapes[0] == result), "vector types")
        want(at >= 0 and at % part[0] == 0 and at + part[0] <= shapes[0][0], f"index {at}")
        for k in range(n):
            inside = insert and at <= k < at + part[0]
            out.lane(k, "COPY", ty, lanes[1][k - at] if inside else lanes[0][k if insert else k + at])
    elif op == "G_SHUFFLE_VECTOR":
        immediates(1)
        modeled(*shapes)
        mask = mask_of(rest)
        want(len(types) == 2 and shapes[0] == shapes[1] and shapes[0][1] == w, "vector types")
        want(len(mask) == n, "mask length")
        m = shapes[0][0]
        want(all(x is None or x < 2 * m for x in mask), "mask index")
        nothing = (out.undefined(ty, w) if real else out.poison(w)) if None in mask else None
        for k, x in enumerate(mask):
            if x is None and not real:
                out.lane(k, "G_SHL", ty, *nothing)
            else:
                out.lane(k, "COPY", ty, nothing if x is None else (lanes[0] + lanes[1])[x])
    else:
        insert = op == "G_INSERT_VECTOR_ELT"
        immediates(0)
        want(len(types) == (3 if insert else 2), "operand list")
        want(scalar(types[0]) is None, "needs a vector")
        if known.index is None and scalar(types[-1]) != INDEX_WIDTH:
            raise Unsupported("operand-type")  # Another target can have another VectorIdxTy.
        want(scalar(types[-1]) == (known.index or INDEX_WIDTH), "index type")
        want(not any(shapes[1:]) and types[1:] and (not insert or types[0] == to), "operand types")
        modeled(shapes[0], *(scalar(t) for t in types[1:] if t != ty or not real))
        want(result is None, "needs a scalar result") if not insert else None
        n, w = shapes[0]
        if (types[1] if insert else to) != lane_type(types[0]):
            raise Unsupported("operand-type")  # The verifier has no rule for the element type.
        element(out, insert, lanes[0], ins["reads"][1:], n, w, known.constant(ins["reads"][-1]))
    return out.out


def element(out, insert, vector, reads, n, w, fixed):
    """Read or write one lane. `fixed` is the value of a constant index."""
    index, ty, iw = reads[-1], vector[0]["type"], scalar(reads[-1]["type"])

    def result(k, key, *args):
        # The result of an extraction is a scalar, so it keeps the name of the instruction.
        out.lane(k, key, ty, *args) if insert else out.add(out.ins["id"], key, ty, args)
    if fixed is not None:
        if fixed < n:
            for k in range(n) if insert else (fixed,):
                result(k, "COPY", reads[0] if insert and k == fixed else vector[k])
        else:
            nothing = [out.undefined(ty, w)] if ty in FLOATS else out.poison(w)
            for k in range(n if insert else 1):
                result(k, "COPY" if ty in FLOATS else "G_SHL", *nothing)
        return
    last = out.undefined(ty, w) if ty in FLOATS else out.aux("p", "G_SHL", ty, *out.poison(w))
    if insert:
        inside = out.aux("u", "G_ICMP:ult", "i1", index, out.const("n", n, iw))

    def select(k, x, y):
        same = out.aux(f"c{k}", "G_ICMP:eq", "i1", index, out.const(f"i{k}", k, iw))
        if insert:
            new = out.aux(f"t{k}", "G_SELECT", ty, same, x, y)
            result(k, "G_SELECT", inside, new, last)
        elif k:
            return out.aux(f"s{k}", "G_SELECT", ty, same, x, y)
        else:
            result(k, "G_SELECT", same, x, y)

    dynamic_element(vector, reads[0] if insert else None, select, last, n)


class Values:
    """The lanes of each vector value, and the constants.

    `index` is the width of VectorIdxTy, or None. `little` is True for a little-endian data layout, False for another
    one, and None if it is not known. `truth` says that a lane with a truth value is 0 or 1 on the target.
    """

    def __init__(self, instrs, index=INDEX_WIDTH, little=None, truth=False):
        self.table, self.source, self.index, self.little, self.undefined = {}, {}, index, little, frozenset()
        self.truth = truth
        for ins in instrs:
            if len(ins["defs"]) == 1 and len(ins["reads"]) == 1 and not ins["writes"] and ins["opKey"] in ("const", "COPY"):
                self.source[ins["id"] + "#0"] = ins["reads"][0]

    def lanes(self, read):
        """The reads of the lanes of a vector read."""
        n, w = shape(read["type"])
        if "loc" in read:
            return [dict(loc=place(read["loc"], k, n, w), type=lane_type(read["type"])) for k in range(n)]
        found = self.table.get(read["def"], ())
        if len(found) != n:
            raise Unsupported("inconsistent vector type of " + read["def"])
        return [dict({"def": name}, type=lane_type(read["type"])) for name in found]

    def constant(self, read):
        """The value of a register that a G_CONSTANT defines, also through copies."""
        seen = set()
        while "def" in read and read["def"] in self.source and read["def"] not in seen:
            seen.add(read["def"])
            read = self.source[read["def"]]
        return int(read["imm"], 16) if "imm" in read else None

    def expand(self, read):
        """A scalar read, or the reads of all lanes."""
        if shape(read["type"]):
            return self.lanes(read)
        return [dict(read, **{"def": self.table[read["def"]]}) if read.get("def") in self.table else read]


def kind(ins):
    """How `lower` treats an instruction with a vector operand or result."""
    op = ins["opKey"].partition(" ")[0]
    unknowns = (ins["effects"] or {}).get("unknowns")
    if op == "phi":
        return "phi"
    if ins["opKey"] == "COPY" and unknowns in (None, ["unmodeled-type"]) and not ins["flags"]:
        # A copy between two types, for example to a register class, is not a copy of lanes.
        same = {*ins["defs"], *(r["type"] for r in ins["reads"]), *(w["value"]["type"] for w in ins["writes"])}
        return "copy" if len(same) == 1 else "opaque"
    if op in STRUCTURE and unknowns == ["unmodeled-opcode"]:
        return "structure"
    if op in STRUCTURE and unknowns == ["unmodeled-type"] and region_float_lanes.real(ins):
        # The reader marks a scalar operand of a floating-point type in this way. `declared` gives its format.
        return "structure"
    # An integer operation has no rule for a floating-point lane.
    if region_float_lanes.accepts(ins) or not region_float_lanes.real(ins) and region_vector_ops.accepts(ins):
        return "structure"
    if ins["opKey"] in CHOICES and unknowns == [NONDETERMINISTIC] and not ins["flags"] and len(ins["defs"]) == 1 and \
            [r["type"] for r in ins["reads"]] == ins["defs"] * (ins["opKey"] == "G_FREEZE"):
        return "choice"
    return "opaque"


def declared(doc):
    """Each instruction with the declared formats of its scalar registers. The reader gives them integer types."""
    import region_float     # It imports the modules that import this one.
    return {ins["id"]: ins for ins in region_float.declared(doc)["instrs"]}


def revision_dependent(ins, known):
    """The operation has a meaning at the model pin that another LLVM revision does not have to share.

    The lanes are scalar instructions, and `region_replay.statement_failure` checks those. It cannot see these rules:

    * an undefined mask element gives poison. Older revisions gave an undefined value;
    * an index outside the vector gives poison. A constant index inside the vector does not use this rule;
    * the verifier permits G_SPLAT_VECTOR with a fixed-length result;
    * the high bits of a reduction with a wider result are unspecified.
    """
    op = ins["opKey"].partition(" ")[0]
    if op == "G_SHUFFLE_VECTOR":
        return re.search(r"undef|-", ins["opKey"].partition(" ")[2]) is not None
    if op in ("G_EXTRACT_VECTOR_ELT", "G_INSERT_VECTOR_ELT"):
        at = known.constant(ins["reads"][-1]) if ins["reads"] else None
        n = (shape(ins["reads"][0]["type"]) or (0,))[0] if ins["reads"] else 0
        return at is None or at >= n
    if op in region_vector_ops.REDUCTIONS:
        source = shape(ins["reads"][0]["type"]) if ins["reads"] else None
        return not source or ins["defs"] != [f"i{source[1]}"]
    return op == "G_SPLAT_VECTOR"


def lower(doc, index=INDEX_WIDTH, little=None, pinned=True, truth=False):
    """The document with one value for each lane. A document without vectors does not change.

    `index` is the width of VectorIdxTy. None means that it is not known for the target: then an index register of
    another width is no error, and the operation stays opaque.
    `little` says if the data layout is little-endian. None means that it is not known: then an operation that depends on
    it stays opaque.
    `pinned` is false if the capture names a compiler of another LLVM revision than the model pin.
    `truth` says that a true lane of a comparison is 1 on the target. Else a truth value of more than one bit stays opaque.
    """
    def types(ins):
        return [*ins["defs"], *(r["type"] for r in ins["reads"]), *(w["value"]["type"] for w in ins["writes"])]
    if not any(shape(t) for ins in doc["instrs"] for t in types(ins)):
        return doc
    from region_choice import implicit_definitions, pure_choice, undefined_values    # It imports region_graph.py, which imports this file.
    # The lanes do not read a constant index or an IMPLICIT_DEF register, so the order of these definitions is checked here.
    Graph(doc)
    known, plans, gone, typed = Values(doc["instrs"], index, little, truth), {}, set(), declared(doc)
    known.undefined = implicit_definitions(doc)
    # A register that has no value on some paths only, or through a PHI that stays a PHI. No rule here reads it.
    partial = frozenset().union(*undefined_values(doc)) - known.undefined
    for ins in map(typed.get, (ins["id"] for ins in doc["instrs"])):
        if any(map(shape, types(ins))):
            how = kind(ins)
            plans[ins["id"]] = "opaque" if how == "structure" and any(r.get("def") in partial for r in ins["reads"]) else how
            if little is not True and (region_vector_ops.reinterprets(ins) or region_float_lanes.reinterprets(ins)):
                if little is None:
                    plans[ins["id"]] = "opaque"
                elif ins["opKey"] == "G_UNMERGE_VALUES":
                    # AMB.UNMERGE_BIG_ENDIAN. The pin does not specify the
                    # mapping of different-width scalar results to vector lanes.
                    raise Unsupported(f"vector-layout: ambiguous big-endian vector unmerge at {ins['id']}")
            if little is not True and ins["opKey"].startswith(("G_INSERT:", "G_EXTRACT:")):
                raise Unsupported(f"vector-layout: unsupported vector field at {ins['id']}")
            if not pinned and how == "structure" and revision_dependent(ins, known):
                raise Unsupported(f"opcode-not-revision-stable: {ins['opKey']} at {ins['id']}")
    # The names of all lanes come first, because a PHI reads forward.
    for ins in doc["instrs"]:
        how, name = plans.get(ins["id"]), ins["id"]
        if how == "opaque" or how == "structure" and not lowers(typed[name], index, little, truth):
            plans[name] = "opaque"
            slot = 0
            for k, ty in enumerate(ins["defs"]):
                n = (shape(ty) or (None,))[0]
                known.table[f"{name}#{k}"] = [f"{name}#{slot + i}" for i in range(n)] if n else f"{name}#{slot}"
                slot += n or 1
        elif how and ins["defs"] and (shape(ins["defs"][0]) or len(ins["defs"]) > 1):
            mark, n = "~" if how in ("copy", "phi") else ":", (shape(ins["defs"][0]) or (None,))[0]
            for j in range(len(ins["defs"])):
                if region_vector_ops.paired(ins):
                    known.table[f"{name}#{j}"] = region_vector_ops.results(ins, n)[j]
                else:
                    known.table[f"{name}#{j}"] = [f"{name}{mark}{j * n + k}#0" for k in range(n)] if n else f"{name}:{j}#0"
    instrs, parts = [], {}
    for ins in doc["instrs"]:
        how = plans.get(ins["id"])
        rows = rewrite(typed[ins["id"]] if how == "structure" else ins, how, known, gone)
        parts[ins["id"]] = [i["id"] for i in rows]
        instrs += rows
    region_vector_ops.settle(instrs)
    edges, exits = [edge(e, known) for e in doc["edges"]], [leave(x, known) for x in doc["exits"]]
    # An extraction or shuffle can leave some lanes without a reader. Remove
    # each dead PHI lane together with the assignments on all incoming edges.
    # Keep physical writes, choices with other effects, and flagged definitions.
    phi_inputs = {t["value"].get("def") for e in edges for t in e["transfer"]}

    def removable(i):
        if i["flags"] or i["writes"] or len(i["defs"]) != 1:
            return False
        if i["opKey"] == "phi":
            return moves(i) and not i["effects"]
        if i["opKey"] == "G_IMPLICIT_DEF":
            # Only prune choices that lose their last reader with a PHI lane.
            # Other lanes keep their trace positions and memory unread checks.
            return i["id"] + "#0" in phi_inputs and computes(i) and pure_choice(i)
        # A copy or definition of an IMPLICIT_DEF register can lose its last
        # reader when the operation gets a separate choice for that operand.
        return owner(i["id"]) + "#0" in known.undefined and (
            i["opKey"] == "COPY" or i["opKey"] == "IMPLICIT_DEF" and pure_choice(i))

    ends = [e["condition"]["read"] for e in edges if e["condition"]]
    ends += [o["read"] for x in exits for o in x["observes"]]
    while True:
        seen = {r.get("def") for r in ends}
        seen.update(t["value"].get("def") for e in edges for t in e["transfer"])
        seen.update(r.get("def") for i in instrs for r in i["reads"])
        seen.update(r.get("def") for i in instrs for w in i["writes"] for r in (w["value"], w["guard"]) if r)
        dead = {i["id"] + "#0" for i in instrs if removable(i)} - seen
        if not dead:
            break
        instrs = [i for i in instrs if i["id"] + "#0" not in dead]
        edges = [dict(e, transfer=[t for t in e["transfer"] if t["def"] not in dead]) for e in edges]
    left = {i["id"] for i in instrs}
    blocks = [dict(b, instrs=[x for i in b["instrs"] for x in parts[i] if x in left]) for b in doc["blocks"]]
    doc = dict(doc, blocks=blocks, instrs=instrs, edges=edges, exits=exits,
               unknowns=[u for u in map(lambda u: remaining(u, gone), doc["unknowns"]) if u])
    return dict(doc, unknowns=settled(doc))


def remaining(gap, gone):
    """The gap of the reader after the copy of a vector became copies of its lanes, or None.

    The gap of a floating-point vector stays, with the type of a lane. region_float.py removes it, as for a scalar.
    """
    if gap["kind"] != "unmodeled-type" or gap["at"] not in gone:
        return gap
    ty = lane_type(gap["detail"])
    return dict(gap, detail=ty) if ty in FLOATS else None


def lowers(ins, index=INDEX_WIDTH, little=None, truth=False):
    """The operation has a form that `structural` accepts. An illegal form raises `Invalid`."""
    class Names(Values):
        def lanes(self, read):
            return [dict(read, type=lane_type(read["type"]))] * shape(read["type"])[0]
    try:
        structural(ins, Names([], index, little, truth))
    except Unsupported:
        return False
    except Invalid as exc:
        raise Invalid(f"{exc} at {ins['id']}") from exc
    return True


def undefined_reads(ins, reads, known):
    """One choice for each IMPLICIT_DEF register that the instruction reads, or for each lane of it, and the new reads.

    G_IMPLICIT_DEF has one value for each execution, and only this instruction reads it.
    """
    out, taken, result = Emitter(ins), {}, []
    for r in reads:
        name = r.get("def")
        if name in known.undefined:
            if name not in taken:
                # A floating-point lane or scalar keeps its format, as in `structural`.
                n, ty = (shape(r["type"])[0], lane_type(r["type"])) if shape(r["type"]) else (None, r["type"])
                rows = [out.add(f"{ins['id']}:d{len(out.out)}", "G_IMPLICIT_DEF", ty, (), [NONDETERMINISTIC])["def"]
                        for _ in range(n or 1)]
                taken[name] = f"{ins['id']}:{name}" if n else rows[0]
                if n:
                    known.table[taken[name]] = rows
            r = dict(r, **{"def": taken[name]})
        result.append(r)
    return out.out, result


def rewrite(ins, how, known, gone):
    if how is None:
        return [dict(ins, reads=[x for r in ins["reads"] for x in known.expand(r)],
                     writes=[dict(w, value=known.expand(w["value"])[0]) for w in ins["writes"]])]
    if how == "opaque":
        reads = [x for r in ins["reads"] for x in known.expand(r)]
        defs = [x for t in ins["defs"] for x in ([lane_type(t)] * shape(t)[0] if shape(t) else [t])]
        return [dict(ins, opKey=f"{ins['opKey']} {typed(ins)}", defs=defs, reads=reads)]
    if how == "structure":
        # A scalar operand can be a result of G_UNMERGE_VALUES or of an opaque instruction, which has another name now.
        reads = [r if shape(r["type"]) else known.expand(r)[0] for r in ins["reads"]]
        picks, reads = undefined_reads(ins, reads, known)
        rows = structural(dict(ins, reads=reads), known)
        used = {r["def"] for row in rows for r in row["reads"] if "def" in r}
        return [*(p for p in picks if p["id"] + "#0" in used), *rows]
    if how == "phi":
        n, w = shape(ins["defs"][0])
        return [dict(ins, id=f"{ins['id']}~{k}", defs=[lane_type(ins["defs"][0])]) for k in range(n)]
    out, name = Emitter(ins), ins["id"]
    if how == "choice":
        n, w = shape(ins["defs"][0])
        rows = known.lanes(ins["reads"][0]) if ins["reads"] else None
        for k in range(n):
            out.lane(k, ins["opKey"], lane_type(ins["defs"][0]), *([rows[k]] if rows else ()), unknowns=[NONDETERMINISTIC])
        return out.out
    gone.add(name)
    if not ins["writes"]:
        for k, x in enumerate(known.lanes(ins["reads"][0])):
            out.add(f"{name}~{k}", "COPY", x["type"], [x])
        return out.out
    write, = ins["writes"]
    n, w = shape(write["value"]["type"])
    return [dict(ins, id=f"{name}~{k}", writes=[dict(write, location=place(write["location"], k, n, w), value=x)])
            for k, x in enumerate(known.lanes(write["value"]))]


def edge(e, known):
    transfer = []
    for t in e["transfer"]:
        names, values = known.table.get(t["def"], t["def"]), known.expand(t["value"])
        names = names if type(names) is list else [names]
        if len(names) != len(values):
            raise Unsupported("inconsistent vector type of " + t["def"])
        transfer += [dict({"def": a}, value=b) for a, b in zip(names, values)]
    condition = e["condition"]
    if condition:
        if shape(condition["read"]["type"]):
            raise Invalid("G_BRCOND needs a scalar condition at " + e["id"])
        condition = dict(condition, read=known.expand(condition["read"])[0])
    return dict(e, transfer=transfer, condition=condition)


def leave(x, known):
    """One observation for each lane, in the order of the lanes."""
    reads = [r for o in x["observes"] for r in known.expand(o["read"])]
    return dict(x, observes=[dict(slot=k, read=r, type=r["type"]) for k, r in enumerate(reads)])


import region_float_lanes  # noqa: E402  It uses the names above.
