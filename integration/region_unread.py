"""Choices that nobody reads. GMIR/MemoryUnread.lean.

A refutation enumerates each execution of the source. An unused `G_IMPLICIT_DEF` of a vector makes this impossible. So the
search and the renderer remove such an instruction from the source, and Lean proves that this is permitted. A wrong answer of
`unread` gives a text that Lean refuses.
"""
from region_choice import is_site
from region_program import LOCATIONS


def defined(inst):
    """The register that a site writes."""
    return inst[3] if inst[0] == "anyext" else inst[2]


def operands(inst):
    """The ids of the registers that an instruction reads."""
    if inst[0] == "access":
        e = inst[1]
        return {e["addr"], *([e["reg"]] if e["kind"] == "store" else []), *([e["place"][2]] if e["place"][0] == "frame" else [])}
    if is_site(inst):
        return {r for r in inst[3 + (inst[0] == "anyext"):]}
    atoms = inst[2][3] if inst[2][0] == "op" else [inst[2]]
    return {a[1] for a in atoms if a[0] == "in"}


def ends(term):
    if term[0] == "ret":
        return {r for _, r in term[2]}
    phis = term[2] if term[0] == "br" else [*term[3], *term[5]]
    return {r for i in phis for r in operands(i)} | ({term[1]} if term[0] == "brcond" else set())


def unread(blocks):
    """The virtual registers that a site writes and nothing reads, in order."""
    every = [i for insts, _ in blocks for i in insts]
    used = set().union(*map(operands, every), *(ends(term) for _, term in blocks))
    return sorted({defined(i) for i in every if i[0] != "access" and is_site(i) and defined(i) < LOCATIONS} - used)


def without(blocks):
    """`MemoryProgram.without` for these registers."""
    gone = set(unread(blocks))
    return [([i for i in insts if i[0] == "access" or not is_site(i) or defined(i) not in gone], term) for insts, term in blocks]
