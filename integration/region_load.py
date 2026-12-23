"""Indexed loads and vector loads as ordinary loads. Trusted part.

`lower` changes one FlowGraph/v1 document before the pointers get their integer types. Each result is an instruction
that region_memory.py, region_pointer.py or region_vector.py already gives a meaning. So the function theorem, the
refutation and strict replay have one semantics of memory, and no rule for an indexed or a vector load.
GMIR/MemoryForms.lean states what the two forms mean and proves that these instructions compute it.

* An indexed load `I` becomes `I!next = G_PTR_ADD base, offset` and the load. The result with the new address gets the
  name `I!next#0`. The load reads at the new address for `$am` = 1 (pre-indexed), and at the old one for 0 (post-indexed).
* A vector load `I` becomes the load `I!all` of the complete range, one load `I!K` for each lane, and a
  G_BUILD_VECTOR of the lanes. The complete load has undefined behavior exactly if the vector load has. Nothing reads its
  value, because one poison byte makes only its own lane poison.

A form with a detail that this file does not know stays as it is. region_memory.py then names its gap. The text of the
memory operand is only changed in its type and its alignment. So an attribute, a flag or a second operand stays, and
its gap too.

A function without a memory effect does not change here. The family `loads` calls `lower`, before the families `pointers`
and `vectors`. The family `vectors` then gives each lane its value and compares the registers of the two sides.

Sources at the model pin 37a1706d0eac1774701a0a44d9fb4fa542f56fde:

* GenericOpcodes.td:1400-1425 and GenericOpcode.md:867: `$newaddr` is `$base` + `$offset`. If `$am` is 0, the value comes
  from `$base`, and if it is 1, from `$newaddr`. The new address and the base have one type. GEP flags do not occur.
* MachineVerifier.cpp has no rule for these opcodes. Another type or number of operands is a gap here.
* GenericOpcode.md:845: a vector result needs G_LOAD. If it is larger than the memory type, the high elements are undefined.
  This is no extension for each lane, and it is a gap here.
* LangRef, vector type: elements of whole bytes have no space between them, and element 0 is at the lowest address.
* LangRef, load: the alignment is a promise about the address of the complete value.
"""
from math import gcd
import re

import region_pointer
import region_vector

INDEXED = re.compile(r"G_INDEXED_((?:SEXT|ZEXT)?LOAD) ([01]) (:: .*)")
VECTOR = re.compile(r"G_LOAD :: \(load \(<([1-9][0-9]*) x s([1-9][0-9]*)>\)(.*?)(?:, align ([1-9][0-9]*))?((?:, addrspace [1-9][0-9]*)?)\)")
# The complete range is one register of the model. The largest register of the target has this width.
MAX_BITS = 1024


def plain(ins):
    """The instruction has a memory effect and nothing else that this file does not know."""
    e = ins["effects"]
    return e and e["events"] and not e["unknowns"] and not ins["flags"] and not ins["writes"]


def value(name, ty):
    return dict({"def": name + "#0"}, type=ty)


def pointer_add(ins, name, base, offset):
    """`G_PTR_ADD` without a flag, as the graph builder writes it. region_pointer.py changes each read in place."""
    effects = dict(ins["effects"], events=[], unknowns=["unmodeled-type"])
    return dict(ins, id=name, opKey="G_PTR_ADD", effects=effects, defs=[base["type"]], reads=[dict(base), dict(offset)], writes=[])


def indexed(ins):
    """The address and the load, or None."""
    m = INDEXED.fullmatch(ins["opKey"])
    if not m or not plain(ins) or len(ins["defs"]) != 2 or len(ins["reads"]) != 2:
        return None
    base, offset = ins["reads"]
    if region_pointer.space_of(base["type"]) is None or ins["defs"][1] != base["type"] or not region_pointer.bits(offset["type"]):
        return None
    name = ins["id"] + "!next"
    at = value(name, base["type"]) if m[2] == "1" else base
    return [pointer_add(ins, name, base, offset),
            dict(ins, opKey=f"G_{m[1]} {m[3]}", defs=ins["defs"][:1], reads=[dict(at)])]


def vector(ins):
    """The complete load, the loads of the lanes and the vector, or None."""
    m = VECTOR.fullmatch(ins["opKey"])
    if not m or not plain(ins) or len(ins["defs"]) != 1 or len(ins["reads"]) != 1:
        return None
    n, w = int(m[1]), int(m[2])
    base, = ins["reads"]
    space = region_pointer.space_of(base["type"])
    if region_vector.shape(ins["defs"][0]) != (n, w) or w % 8 or n * w > MAX_BITS or space not in region_pointer.SPACES:
        return None
    # Without `align` the alignment is the size (MachineMemOperand::print).
    size, align, index = w // 8, int(m[4] or n * w // 8), region_pointer.SPACES[space][1]
    if align & (align - 1):
        return None

    def load(name, bits, align, at):
        return dict(ins, id=name, opKey=f"G_LOAD :: (load (s{bits}){m[3]}, align {align}{m[5]})", defs=[f"i{bits}"], reads=[dict(at)])
    out, lanes = [load(ins["id"] + "!all", n * w, align, base)], []
    for k in range(n):
        name, at = f"{ins['id']}!{k}", base
        if k:
            _, _, (number,) = region_pointer.constant(k * size, f"i{index}")
            out.append(dict(ins, id=f"{name}o", opKey="const", effects=None, defs=[f"i{index}"], reads=[number],
                            valueIdentity="structural"))
            out.append(pointer_add(ins, f"{name}p", base, value(f"{name}o", f"i{index}")))
            at = value(f"{name}p", base["type"])
        # What the alignment of the vector says about the address of the lane.
        out.append(load(name, w, gcd(align, k * size), at))
        lanes.append(value(name, f"i{w}"))
    effects = dict(ins["effects"], events=[], unknowns=["unmodeled-opcode"])
    return [*out, dict(ins, opKey="G_BUILD_VECTOR", effects=effects, reads=lanes)]


def rewrite(doc, form, renamed=None):
    """Replace each instruction with the instructions of `form`."""
    made = {ins["id"]: form(ins) or [ins] for ins in doc["instrs"]}
    changed = {k for k, rows in made.items() if rows[0]["id"] != k}
    if not changed:
        return doc

    def read(r):
        name, _, slot = r.get("def", "").rpartition("#")
        return dict(r, **{"def": name + "!next#0"}) if renamed and name in changed and slot == renamed else r

    def reads(ins):
        return dict(ins, reads=[read(r) for r in ins["reads"]], writes=[dict(w, value=read(w["value"])) for w in ins["writes"]])

    def edge(e):
        condition = e["condition"] and dict(e["condition"], read=read(e["condition"]["read"]))
        return dict(e, condition=condition, transfer=[dict(t, value=read(t["value"])) for t in e["transfer"]])
    return dict(
        doc, instrs=[reads(x) for ins in doc["instrs"] for x in made[ins["id"]]], edges=[edge(e) for e in doc["edges"]],
        blocks=[dict(b, instrs=[x["id"] for i in b["instrs"] for x in made[i]]) for b in doc["blocks"]],
        exits=[dict(x, observes=[dict(o, read=read(o["read"])) for o in x["observes"]]) for x in doc["exits"]])


def lower(doc):
    if not any(ins["effects"] and ins["effects"]["events"] for ins in doc["instrs"]):
        return doc
    return rewrite(rewrite(doc, indexed, "1"), vector)
