"""Choices that nobody reads. GMIR/MemoryUnread.lean.

A refutation enumerates each execution of the source. An unused `G_IMPLICIT_DEF` of a vector makes this impossible. So the
search and the renderer remove such an instruction from the source, and Lean proves that this is permitted. A wrong answer of
`unread` gives a text that Lean refuses.

A choice with a reader stays. If it has many results, `lowered` gives it one of them, and a proof must show that the source
refines this program (`MemoryProgram.not_refines_through`).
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


def fixed(inst):
    """The instruction for one result of a site: high bits 0, or the value 0. None for another instruction."""
    if inst[0] == "anyext":
        _, v, w, d, a = inst
        return w, d, ("op", "G_ZEXT", w, [("in", a, v)])
    if inst[0] == "pick":
        _, w, d = inst
        return w, d, ("lit", w, format(0, f"0{(w + 3) // 4}x"))
    return None


def large(blocks, bits):
    """The positions (block, index) of the sites with a reader and with more than `bits` free bits."""
    gone = set(unread(blocks))
    return [[b, k] for b, (insts, _) in enumerate(blocks) for k, i in enumerate(insts) if i[0] in ("anyext", "pick")
            and defined(i) not in gone and (i[2] - i[1] if i[0] == "anyext" else i[1]) > bits]


def certain(blocks, bits):
    """The positions of `large` in the entry block that have each of their results in each entry state of a refutation.

    The operand of an `anyext` can be poison, and then the site has one result. So its operand must be a load of the entry
    memory: the witness gives each byte that a load can read, and no store is before the load.
    """
    insts, _ = blocks[0]
    first = next((k for k, i in enumerate(insts) if i[0] == "access" and i[1]["kind"] == "store"), len(insts))
    loaded = {(i[1]["w"], i[1]["reg"]) for i in insts[:first] if i[0] == "access" and i[1]["place"][0] == "space"}
    return [[b, k] for b, k in large(blocks, bits) if b == 0 and (insts[k][0] == "pick" or (insts[k][1], insts[k][4]) in loaded)]


def lowered(blocks, sites):
    """The blocks with `fixed` at the positions `sites`. A position without such a site is an error."""
    out = [(list(insts), term) for insts, term in blocks]
    for b, k in sites:
        out[b][0][k] = fixed(out[b][0][k]) or out[b][0][len(out[b][0])]
    return out
