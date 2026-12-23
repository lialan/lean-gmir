"""Loads and stores of floating-point values as accesses of bits and conversions of registers (Phase 2.9, D2). Trusted part.

The family `floats` calls `lower`. It changes one FlowGraph/v1 document before region_load.py and region_vector.py read it. Each result is an
instruction that already has a meaning: region_memory.py gives it to the access, and region_float.py to the conversion.
So there is no storage model for floating point, and the memory never holds a value of the host.

* `G_LOAD` or `G_STORE` of a floating-point type `T` moves bits. The load `I` becomes the load `I!bits` of the
  integer type with the same shape, and `I = G_BITCAST T`. A store becomes `I!bits = G_BITCAST` and the store.
* A vector memory type `<n x iW>` is written as `<n x sW>`, which is the same type of the model.
* `G_FPEXTLOAD` becomes `I!bits`, a load of the memory type as an integer, `I!narrow = G_BITCAST` to the format of the
  memory type, and `I = G_FPEXT`. `G_FPTRUNCSTORE` becomes `I!narrow = G_FPTRUNC`, `I!bits = G_BITCAST` and the store.

The text of the memory operand changes only in its type, and the integer type has the same size. So the address, the number
of bytes, the alignment, the address space and each attribute stay, and each gap of region_memory.py stays too.

The memory type gives the format. `(load (s16))` names no format, so a conversion from it stays without a meaning in
region_float.py. An access whose register and memory have two formats does not change here, and has no meaning.

Sources at the model pin 37a1706d0eac1774701a0a44d9fb4fa542f56fde:

* GenericOpcode.md, G_FPEXTLOAD: "Loads a floating-point value from memory and extends it to a larger floating-point type.
  The memory size must be smaller than the result type." G_FPTRUNCSTORE: "Truncates a floating-point value to a smaller
  floating-point type and stores it to memory. The memory size must be smaller than the source value type."
* LegalizerHelper.cpp, narrowScalar: G_FPEXTLOAD becomes a load with the same memory operand and G_FPEXT, and
  G_FPTRUNCSTORE becomes G_FPTRUNC and a store with the same memory operand.
* MachineVerifier.cpp: "Generic extload must have a narrower memory type", "Generic truncstore must have a narrower memory type".
* LangRef.md, load and store: the bytes of a value do not change in memory. A NaN keeps its payload, and a zero its sign.

No source says that a vector G_FPEXTLOAD or G_FPTRUNCSTORE converts each lane, so these forms do not change here.
"""
import re

from mir import Invalid
import region_vector

TYPE = r"(?:<[1-9][0-9]* x )?(?:[si][1-9][0-9]*|b?f[1-9][0-9]*)>?"
ACCESS = re.compile(rf"(G_LOAD|G_ZEXTLOAD|G_SEXTLOAD|G_STORE|G_FPEXTLOAD|G_FPTRUNCSTORE) :: \((load|store) \(({TYPE})\)(.*)", re.S)
SHAPE = re.compile(r"(?:<([1-9][0-9]*) x )?([si]|b?f)([1-9][0-9]*)>?")
FORMATS = ("f16", "bf16", "f32", "f64")
CONVERSIONS = {"G_FPEXTLOAD": "G_LOAD", "G_FPTRUNCSTORE": "G_STORE"}


def parsed(ty):
    """(number of lanes or None, format or None, width of a lane), or None."""
    m = SHAPE.fullmatch(ty)
    if not m or (m[1] is None) == ty.endswith(">"):
        return None
    name = m[2] + m[3]
    if m[2] in ("f", "bf") and name not in FORMATS:
        return None
    return m[1], name if name in FORMATS else None, int(m[3])


def whole(shape, letter):
    """The integer type with this shape. A memory operand and a register have another letter."""
    n, _, w = shape
    return f"<{n} x {letter}{w}>" if n else f"{letter}{w}"


def lowered(ins):
    """The instructions of one access, or None if the instruction does not change."""
    m, e = ACCESS.fullmatch(ins["opKey"]), ins["effects"]
    if not m or not e or not e["events"] or e["unknowns"] or ins["flags"] or ins["writes"]:
        return None
    op, load, memory = m[1], m[2] == "load", parsed(m[3])
    if load != op.endswith("LOAD") or len(ins["defs"]) != load or len(ins["reads"]) != 2 - load or not memory:
        return None
    ty = ins["defs"][0] if load else ins["reads"][0]["type"]
    value, name = parsed(ty), ins["id"]
    # region_load.py knows only the letter `s` in a vector memory type.
    spelled = memory[0] and " i" in m[3]
    if not value or not memory[1] and not value[1] and op not in CONVERSIONS and not spelled:
        return None
    key = f"{CONVERSIONS.get(op, op)} :: ({m[2]} ({whole(memory, 's')}){m[4]}"

    # `region_float.declared` reads the format of a result in the origin, and the bits have none.
    hidden = dict(ins["origin"], types=[])

    def pure(at, key, to, read, unknown):
        return dict(ins, id=at, origin=ins["origin"] if at == name else hidden, opKey=key, effects=dict(e, events=[], unknowns=[unknown]), defs=[to], reads=[read],
                    valueIdentity="unique")

    def cast(at, to, read):
        return pure(at, "G_BITCAST", to, read, "unmodeled-type")

    def result(at, ty):
        return dict({"def": at + "#0"}, type=ty)
    bits, integer = name + "!bits", whole(memory, "i")
    if op in CONVERSIONS:
        if memory[0] or value[0]:
            return None
        if memory[2] >= value[2]:
            raise Invalid(f"{op} must have a narrower memory type at {name}")
        narrow = memory[1] or integer
        if load:
            rows = [dict(ins, id=bits, origin=hidden, opKey=key, defs=[integer])]
            if memory[1]:
                rows.append(cast(name + "!narrow", narrow, result(bits, integer)))
            return [*rows, pure(name, "G_FPEXT", ty, result(rows[-1]["id"], narrow), "unmodeled-opcode")]
        rows = [pure(name + "!narrow", "G_FPTRUNC", narrow, ins["reads"][0], "unmodeled-opcode")]
        if memory[1]:
            rows.append(cast(bits, integer, result(name + "!narrow", narrow)))
        return [*rows, dict(ins, opKey=key, reads=[result(rows[-1]["id"], integer), ins["reads"][1]])]
    if not value[1]:
        return [dict(ins, opKey=key)]
    if (value[0], value[2]) != (memory[0], memory[2]) or memory[1] not in (None, value[1]) or op not in ("G_LOAD", "G_STORE"):
        return None
    if load:
        return [dict(ins, id=bits, origin=hidden, opKey=key, defs=[integer]), cast(name, ty, result(bits, integer))]
    return [cast(bits, integer, ins["reads"][0]), dict(ins, opKey=key, reads=[result(bits, integer), ins["reads"][1]])]


def lower(doc):
    """The document with accesses of bits. A document without a floating-point access does not change."""
    if not any(ins["effects"] and ins["effects"]["events"] for ins in doc["instrs"]):
        return doc
    made = {name: rows for name, ins in region_vector.declared(doc).items() if (rows := lowered(ins))}
    if not made:
        return doc
    return dict(doc, instrs=[x for ins in doc["instrs"] for x in made.get(ins["id"], [ins])], blocks=[
        dict(b, instrs=[x for i in b["instrs"] for x in ([r["id"] for r in made[i]] if i in made else [i])])
        for b in doc["blocks"]])
