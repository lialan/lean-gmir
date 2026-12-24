"""Copies and fills of a fixed length as ordinary accesses. Trusted part.

`lower` changes one FlowGraph/v1 document after the pointers got their integer types. Each result is an instruction that
region_memory.py or region_program.py already gives a meaning. So the function theorem, the refutation and strict replay
have one semantics of memory. GMIR/MemoryBulkSpec.lean states what the operations mean and proves that these instructions
compute it. `n` is the length in bytes.

* G_MEMMOVE becomes one load of `n` bytes at the source and one store of the value at the destination. The load is
  complete before the store starts, so the ranges can overlap.
* G_MEMCPY and G_MEMCPY_INLINE are the same after a test. Ranges with some but not all bytes in common are undefined. The
  test is a comparison and a division by its result (GMIR/MemoryBulk.lean), because a division by 0 is undefined.
* G_MEMSET and G_MEMSET_INLINE become one store of the repeated byte.
* With `n` = 0 the operation is nothing. It reads no byte, so its pointers can be null, poison or not aligned.

The memory operands of these opcodes have the size 1, whatever the length is (IRTranslator.cpp:2608-2614). So this file
takes only the alignment and the address space from them, and the range from the length operand.

An operation with a detail that this file does not know stays as it is, and region_memory.py gives it the gap
`unmodeled-bulk-operation`: a length that is not constant or is more than `MAX_BYTES`, a volatile operand, another
attribute, or two parts of one frame object that overlap or have an unknown distance. G_BZERO is also one: no part of
the AMDGPU backend has a rule for it (row bulk-bzero of coverage.json).

**Equal ranges of an inline copy.** LangRef does not permit an overlap for llvm.memcpy.inline, and it also says that the
behavior is that of llvm.memcpy, which permits equal ranges (row bulk-copy-inline-equal of coverage.json). So no verdict
can depend on them. `lower` writes the test of a G_MEMCPY. `reading` then removes the case of equal ranges from the side
for which it would help the verdict: from the new side of a proof, and from the old side of a refutation. A copy between
ranges that are known to be equal keeps the gap.

**An undefined byte in the source.** LangRef copies each byte alone, so one poison byte would make one poison byte. The
instructions here make the complete destination poison. Without this, the expansion of LLVM would have no proof: it loads
and stores 4, 8 or 16 bytes as one value, and one poison byte makes this value poison. Thus a claim says less about an
entry state in which a part of a copied range is undefined. The contract states it (`copies` of `region_memory.MODEL`).
The program itself can also write a poison value to a part of the range, for example the result of an `add nuw` that
overflows. A new side could detect this case and write anything to the other bytes. `partly_undefined` finds each
source function in which this is possible, and such a function gets no proof.

A refutation does not need the rule. The new side of a counterexample reads no poison byte
(`MemoryProgram.readsDefined`), and the old side only permits more.

Sources at the model pin 37a1706d0eac1774701a0a44d9fb4fa542f56fde:

* GenericOpcodes.td:1854-1897: the operands. `$tailcall` says how a call can be made, and has no other meaning.
* MachineVerifier.cpp:2086-2156: the number, the kind and the address space of the memory operands, and the flag 0 or 1.
* LangRef.md:16755-16762, memcpy.inline: the two sentences about equal ranges.
* LangRef.md:16697-16709, memcpy: the locations "must either be equal or non-overlapping". A length of 0 "is no-op modulo
  the behavior of attributes attached to the arguments". Otherwise both pointers must be well-defined.
* LangRef.md:16805-16817, memmove: the locations can overlap. LangRef.md:16859-16870, memset.
* LegalizerHelper.cpp:11482: the legalizer erases an operation of length 0. 11265-11363 and 11365-11470: the expansions.
"""
import re

import region_pointer

# The complete range is one register of the model, as for a vector.
MAX_BYTES = 128
COPIES = ("G_MEMCPY", "G_MEMCPY_INLINE", "G_MEMMOVE")
FILLS = ("G_MEMSET", "G_MEMSET_INLINE")
MODELED = COPIES + FILLS
OPERATIONS = (*MODELED, "G_BZERO")
OPERAND = (r"\({} \(s([1-9][0-9]*)\)(?: {} (?:%ir\.(?:[-\w$.]+|\"[^\"]*\")|@(?:[-\w$.]+|\"[^\"]*\")|%stack\.[0-9]+(?:\.[-\w$.]+)?|"
           r"unknown-address)(?: [+-] [0-9]+)?)?(?:, align ([1-9][0-9]*))?(?:, addrspace ([1-9][0-9]*))?\)")
STORE, LOAD = OPERAND.format("store", "into"), OPERAND.format("load", "from")
BULK = re.compile(rf"({'|'.join(MODELED)})( [01])? :: {STORE}(?:, {LOAD})? \[ <- ([^\[\]]*)\]")
# The name of the load of a copy, and of the store of a fill. Each opcode has its own name, so a pair in which only the opcode
# changes is a changed pair with a proof, and not `NO_GMIR_CHANGE`. `partly_undefined` finds the copies by the name.
SOURCE = dict(G_MEMCPY="!copied", G_MEMCPY_INLINE="!inlined", G_MEMMOVE="!moved")
FILLED = dict(G_MEMSET="!written", G_MEMSET_INLINE="!filled")
# The name of the store of a copy.
WRITTEN = "!written"
# The ends of the names of all accesses of this file.
NAMES = (*SOURCE.values(), *FILLED.values(), WRITTEN)
# With defined operands, these operations give a defined value. A shift needs a constant amount (`creates`). A `phi` is the
# move of the edge that the program takes, and `partly_undefined` reads the operands of each edge.
DEFINED = re.compile(r"const|not|COPY|phi|G_(?:ADD|SUB|MUL|AND|OR|XOR|ZEXT|SEXT|TRUNC|SELECT|FREEZE|[SU](?:MIN|MAX)|MERGE_VALUES)|"
                     r"G_ICMP:\w+|G_SEXT_INREG:[0-9]+")
SHIFTS = ("G_SHL", "G_LSHR", "G_ASHR")


def is_access(ins):
    return bool(ins["effects"] and ins["effects"]["events"])


class Values:
    """What the instructions of one document say about a value."""

    def __init__(self, doc):
        self.by_name = {ins["id"] + "#0": ins for ins in doc["instrs"]}

    def constant(self, read):
        """The number that a register holds, or None. It looks through the conversions of the length operand."""
        ins = self.by_name.get(read.get("def"))
        if ins is None or ins["flags"]:
            return None
        if ins["opKey"] == "const":
            return int(ins["reads"][0]["imm"], 16)
        if ins["opKey"] in ("COPY", "G_ZEXT", "G_TRUNC"):
            found = self.constant(ins["reads"][0])
            return None if found is None else found % (1 << region_pointer.bits(ins["defs"][0]))
        return None

    def root(self, read):
        """(name, offset) of an address: a constant offset from another register."""
        ins, offset = self.by_name.get(read.get("def")), 0
        while ins and not ins["flags"] and ins["opKey"] == "G_ADD" and (step := self.constant(ins["reads"][1])) is not None:
            read, offset = ins["reads"][0], offset + step
            ins = self.by_name.get(read.get("def"))
        return read.get("def"), offset

    def object(self, read):
        """(input of a frame object, offset or None) for an address in this object, or None for another address."""
        if "loc" in read:
            found = region_pointer.described(read["loc"])
            return (read["loc"], 0) if found and found[0] == "frame" else None
        ins = self.by_name.get(read.get("def"))
        if ins is None or ins["opKey"] not in ("COPY", "G_AND", "G_ADD"):
            return None
        found = self.object(ins["reads"][0])
        if not found or ins["opKey"] == "COPY":
            return found
        number = self.constant(ins["reads"][1])
        if ins["opKey"] == "G_ADD":
            return found[0], None if None in (number, found[1]) or ins["flags"] else found[1] + number
        # The mask of the declared alignment gives the start of the object (region_pointer.address). Another mask can move the address.
        exact = number == -region_pointer.described(found[0])[3] % (1 << region_pointer.bits(ins["defs"][0]))
        return found[0], 0 if exact and found[1] == 0 else None


def store_of(space):
    """`Place.store` of GMIR/MemoryEffect.lean for an address space."""
    return 0 if space in (0, 1, 4) else space


def disjoint(distance, n, width):
    """Two ranges of `n` bytes with this distance are equal or have no common byte."""
    gap = distance % (1 << width)
    return gap == 0 or n <= gap <= (1 << width) - n


def separate(values, spaces, dst, src, n, inline=False):
    """How the ranges of a copy can overlap: "apart", "test" for the test in the program, or None for a gap."""
    one, two = values.object(dst), values.object(src)
    if not one and not two:
        if store_of(spaces[0]) != store_of(spaces[1]):
            return "apart"
        (p, a), (q, b) = values.root(dst), values.root(src)
        size = region_pointer.SPACES[spaces[0]][0]
        if inline and p is not None and p == q and (a - b) % (1 << size) == 0:
            return None
        # With a partial overlap, the test stays, and it is false for each address. A test also says that the address is no
        # poison, and the accesses say the same.
        return "apart" if p is not None and p == q and disjoint(a - b, n, size) else "test"
    # No other pointer reaches a frame object (region_memory.frame_values), so only one object can overlap itself.
    if not one or not two or one[0] != two[0]:
        return "apart"
    if None in (one[1], two[1]) or inline and one[1] == two[1]:
        return None
    return "apart" if disjoint(one[1] - two[1], n, region_pointer.SPACES[5][0]) else None


def bulk(ins, values):
    """The instructions for one operation, or None. An empty list is an operation of length 0."""
    m = BULK.fullmatch(ins["opKey"])
    e = ins["effects"]
    if not m or e["unknowns"] or any(x.get("volatile") for x in e["events"]) or ins["flags"] or ins["writes"] or ins["defs"]:
        return None
    op, copy, reads, types = m[1], m[1] in COPIES, ins["reads"], m[9].split(", ")
    if bool(m[2]) == op.endswith("_INLINE") or bool(m[6]) != copy or len(reads) != len(types) or \
            len(reads) != 3:
        return None
    # The pointers, with the address space of each memory operand.
    pointers = [(reads[0], types[0], m[4], m[5])] + ([(reads[1], types[1], m[7], m[8])] if copy else [])
    spaces = [int(space or 0) for *_, space in pointers]
    if any("def" not in r or region_pointer.space_of(t) != s or s not in region_pointer.SPACES
           for (r, t, *_), s in zip(pointers, spaces)):
        return None
    n = values.constant(reads[-1])
    if n is None or n > MAX_BYTES:
        return None
    # The size in the memory operands is 1 or the length. Without `align` the alignment is this size.
    sizes = {int(x) for x in (m[3], m[6]) if x}
    aligns = [int(align or int(size) // 8) for size, align in ((m[3], m[4]), (m[6], m[7])) if size]
    if len(sizes) != 1 or not sizes <= {8, 8 * n} or any(a & (a - 1) for a in aligns):
        return None
    if n == 0:
        return []
    out = []

    def name(tag):
        return ins["id"] + tag

    def add(tag, op, ty, *reads):
        out.append(dict(ins, id=name(tag), opKey=op, flags=[], valueIdentity="structural", effects=None, writes=[], defs=[ty],
                        reads=[dict(r) for r in reads]))
        return dict({"def": name(tag) + "#0"}, type=ty)

    def constant(tag, number, ty):
        return add(tag, "const", ty, region_pointer.constant(number, ty)[2][0])

    def access(tag, kind, ty, reads, at, align, space):
        where = f", addrspace {space}" if space else ""
        left, right = ([ty], [f"p{space}"]) if kind == "load" else ([], [ty, f"p{space}"])
        key = f"G_{kind.upper()} :: ({kind} (s{8 * n}), align {align}{where}) [{', '.join(left)} <- {', '.join(right)}]"
        out.append(dict(ins, id=name(tag), opKey=key, flags=[], defs=left, writes=[], reads=[*map(dict, reads), dict(at)]))
        return dict({"def": name(tag) + "#0"}, type=ty)
    dst, wide = reads[0], f"i{8 * n}"
    if copy:
        src = reads[1]
        how = "apart" if op == "G_MEMMOVE" else separate(values, spaces, dst, src, n, op == "G_MEMCPY_INLINE")
        if how is None:
            return None
        if how == "test":
            # `CopyTest` of GMIR/MemoryBulk.lean.
            ty, top = dst["type"], 1 << region_pointer.bits(dst["type"])
            distance = add("!t", "G_SUB", ty, dst, src)
            moved = add("!u", "G_ADD", ty, distance, constant("!c", top - n, ty))
            far = add("!a", "G_ICMP:ult", "i1", moved, constant("!m", top - 2 * n + 1, ty))
            same = add("!e", "G_ICMP:eq", "i1", dst, src)
            good = add("!k", "G_OR", "i1", same, far)
            add("!z", "G_UDIV", "i1", constant("!o", 1, "i1"), good)
            # The graph builder marks a division in this way.
            out[-1]["effects"] = dict(e, events=[], mayTrap=True)
        value = access(SOURCE[op], "load", wide, [], src, aligns[1], spaces[1])
    else:
        if reads[1]["type"] != "i8" or "def" not in reads[1]:
            return None
        known, ones = values.constant(reads[1]), int.from_bytes(b"\1" * n, "little")
        if known is not None:
            value = constant("!v", known * ones, wide)
        elif n == 1:
            value = reads[1]
        else:
            value = add("!v", "G_MUL", wide, add("!b", "G_ZEXT", wide, reads[1]), constant("!i", ones, wide))
    access(FILLED.get(op, WRITTEN), "store", wide, [value], dst, aligns[0], spaces[0])
    return out


def lower(doc):
    if not any(is_access(ins) and ins["opKey"].split(" ")[0] in OPERATIONS for ins in doc["instrs"]):
        return doc
    values, made = Values(doc), {}
    for ins in doc["instrs"]:
        rows = bulk(ins, values) if is_access(ins) else None
        made[ins["id"]] = [ins] if rows is None else rows
    return dict(doc, instrs=[x for ins in doc["instrs"] for x in made[ins["id"]]],
                blocks=[dict(b, instrs=[x["id"] for i in b["instrs"] for x in made[i]]) for b in doc["blocks"]])


def reading(graph, strict):
    """The graph for one side of one verdict. With `strict`, equal ranges of an inline copy are undefined, like a part in common."""
    inline = {i.removesuffix(SOURCE["G_MEMCPY_INLINE"]) + "!k" for i in (x["id"] for x in graph["instrs"])
              if i.endswith(SOURCE["G_MEMCPY_INLINE"])}
    if not strict or not inline:
        return graph
    # The test is the sum of "equal" and "far". The second operand in both places leaves only "far" (`CopyTest.program`).
    return dict(graph, instrs=[dict(x, reads=[x["reads"][1]] * 2) if x["id"] in inline else x for x in graph["instrs"]])


# Poison values that the program itself makes


def creates(ins, values):
    """The operation can give poison although each operand is defined. An unknown operation counts."""
    key = ins["opKey"]
    if ins["flags"]:
        return True
    if key in SHIFTS:
        amount = values.constant(ins["reads"][1])
        return amount is None or amount >= region_pointer.bits(ins["defs"][0])
    return not DEFINED.fullmatch(key)


def partly_undefined(graph, found):
    """The first copy whose source can get poison bytes and defined bytes from the program itself, or None.

    `found` is `region_memory.effects(graph)`. The answer can name a copy without this problem, but never misses one. A
    poison byte or register of the entry state is not a case: the new side cannot detect it.
    """
    copies = [i for i in found if i.endswith(tuple(SOURCE.values())) and found[i]["size"] > 1]
    if not copies:
        return None

    def memory(e):
        return ("frame", e["place"][1]) if e["place"][0] == "frame" else store_of(e["place"][1])

    def source(read):
        return read.get("def") or read.get("loc")
    values, made, dirty = Values(graph), set(), set()
    stores = {i: e for i, e in found.items() if e["kind"] == "store"}
    moves = [(t["def"], [t["value"]]) for e in graph["edges"] for t in e["transfer"]]
    # The new address of an indexed access is no result of the memory. It is poison if its base or its offset is.
    # A load gives its value first, and a store gives only the address.
    moves += [(f"{i}#{int(e['kind'] == 'load')}", [e["update"]["base"], e["update"]["offset"]])
              for i, e in found.items() if "update" in e]
    for ins in graph["instrs"]:
        if ins["id"] not in found:
            for k in range(len(ins["defs"])):
                name = f"{ins['id']}#{k}"
                moves.append((name, ins["reads"] if ins["opKey"].split(" ")[0] != "G_FREEZE" else []))
                if creates(ins, values):
                    made.add(name)
        moves += [(w["location"], [w["value"]]) for w in ins["writes"]]
    by_name = {ins["id"]: ins for ins in graph["instrs"]}
    size = -1
    while size != len(made) + len(dirty):
        size = len(made) + len(dirty)
        made |= {to for to, reads in moves if any(source(r) in made for r in reads)}
        # The stored value is the first operand, also for a truncating or an indexed store. A vector has one value for each lane.
        dirty |= {i for i, e in stores.items() if any(source(r) in made for r in e.get("lanes") or by_name[i]["reads"][:1])}
        areas = {memory(stores[i]) for i in dirty}
        made |= {f"{i}#{k}" for i, e in found.items() if e["kind"] == "load" and memory(e) in areas
                 for k in range(len(by_name[i]["defs"]))}
    if not dirty:
        return None
    after = {}
    for e in graph["edges"]:
        after.setdefault(e["from"], set()).add(e["to"])
    place = {i: (b["id"], k) for b in graph["blocks"] for k, i in enumerate(b["instrs"])}

    def reaches(i, j):
        (b, k), (c, n) = place[i], place[j]
        if b == c and k < n:
            return True
        seen, work = set(), list(after.get(b, ()))
        while work:
            if (at := work.pop()) not in seen:
                seen.add(at)
                work += after.get(at, ())
        return c in seen
    return next((j for j in copies for i in sorted(dirty) if memory(stores[i]) == memory(found[j]) and reaches(i, j)), None)
