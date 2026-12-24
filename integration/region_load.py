"""Indexed loads as ordinary accesses. Trusted part.

`lower` changes one FlowGraph/v1 document before the pointers get their integer types. Each result is an instruction
that region_memory.py, region_pointer.py or region_vector.py already gives a meaning. So the function theorem, the
refutation and strict replay have one semantics of memory, and no rule for an indexed access.
GMIR/MemoryForms.lean states what the form means and proves that these instructions compute it.

* An indexed load `I` becomes `I!next = G_PTR_ADD base, offset` and the load. The result with the new address gets the
  name `I!next#0`. The load reads at the new address for `$am` = 1 (pre-indexed), and at the old one for 0 (post-indexed).

A load or a store of a vector stays one instruction. region_memory.py reads it, and `MemoryEffect.vector` in
GMIR/MemoryVector.lean has its meaning. region_memory.py also reads the indexed and the truncating stores
(GMIR/MemoryStore.lean).

A form with a detail that this file does not know stays as it is. region_memory.py then names its gap. The text of the
memory operand does not change. So an attribute, a flag or a second operand stays, and its gap too.

A function without a memory effect does not change here. The family `loads` calls `lower`, before the families `pointers`
and `vectors`. In a function with a memory effect, `lower` also gives each lane its value (`region_vector.lower`), because
a vector access has an operand or a result for each lane. The family `vectors` does this for each other function, and
compares the registers of the two sides.

Sources. The line numbers are those of the LLVM checkout dad0d102e174, and the model pin
37a1706d0eac1774701a0a44d9fb4fa542f56fde has the same text:

* GenericOpcodes.td:1400-1425 and GenericOpcode.md:867: `$newaddr` is `$base` + `$offset`. If `$am` is 0, the value comes
  from `$base`, and if it is 1, from `$newaddr`. The new address and the base have one type. GEP flags do not occur.
* MachineVerifier.cpp has no rule for these opcodes. Another type or number of operands is a gap here.
"""
import re

import region_pointer
import region_vector

INDEXED = re.compile(r"G_INDEXED_((?:SEXT|ZEXT)?LOAD) ([01]) (:: .*)")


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
    space = region_pointer.space_of(base["type"])
    # An offset of another width is legal MIR, because the verifier has no rule. It has no meaning here.
    if space not in region_pointer.SPACES or ins["defs"][1] != base["type"] or \
            offset["type"] != f"i{region_pointer.SPACES[space][1]}":
        return None
    name = ins["id"] + "!next"
    at = value(name, base["type"]) if m[2] == "1" else base
    return [pointer_add(ins, name, base, offset),
            dict(ins, opKey=f"G_{m[1]} {m[3]}", defs=ins["defs"][:1], reads=[dict(at)])]


def rewrite(doc, form, renamed=None):
    """Replace each instruction with the instructions of `form`. The result `renamed` of it is now the one of `I!next`."""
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


def lower(doc, little=None, index=region_vector.INDEX_WIDTH, pinned=True, truth=False):
    """The options are those of `region_vector.lower`, because the lanes of a function with memory get their values here."""
    if not any(ins["effects"] and ins["effects"]["events"] for ins in doc["instrs"]):
        return doc
    return region_vector.lower(rewrite(doc, indexed, "1"), index, little, pinned, truth)
