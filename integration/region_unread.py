"""Choices that nobody reads. GMIR/ChoiceUnread.lean and GMIR/MemoryUnread.lean.

A refutation enumerates each execution of the source. An unused `G_IMPLICIT_DEF` of a vector makes this impossible. So the
search and the renderer remove such an instruction from the source, and Lean proves that this is permitted. A wrong answer of
`unread` gives a text that Lean refuses.

A choice with a reader stays. If it has many results, `lowered` gives it one of them, and a proof must show that the source
refines this program (`MemoryProgram.not_refines_through`).
"""
from region_choice import is_site, site_reads
from region_program import LOCATIONS, target


def defined(inst):
    """The register that a site writes."""
    return target(inst)[1]


def reads(inst):
    if is_site(inst):
        return site_reads(inst)
    expr = inst[2]
    atoms = expr[3] if expr[0] == "op" else [expr]
    return [(a[2], a[1]) for a in atoms if a[0] == "in"]


def operands(inst):
    """The ids of the registers that an instruction reads."""
    if inst[0] == "access":
        e = inst[1]
        return {e["addr"], *([e["reg"]] if e["kind"] == "store" else []), *([e["place"][2]] if e["place"][0] == "frame" else [])}
    return {r for _, r in reads(inst)}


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
    """`ChoiceProgram.without` or `MemoryProgram.without` for these registers."""
    gone = set(unread(blocks))
    return [([i for i in insts if i[0] == "access" or not is_site(i) or defined(i) not in gone], term) for insts, term in blocks]


def deterministic(sides):
    """The blocks for a Program certificate, if only unread sites occur on either side."""
    if sides["old"].FLOATS:
        return None
    blocks = {side: without(program.blocks) for side, program in sides.items()}
    if any(is_site(i) for bs in blocks.values() for body, _ in bs for i in body):
        return None
    return blocks


def only_unread_picks(sides):
    """The total checker can rank the deterministic part when all sites are unused picks."""
    if sides["old"].FLOATS:
        return False
    for program in sides.values():
        idle = set(unread(program.blocks))
        if any(is_site(i) and (i[0] != "pick" or defined(i) not in idle) for body, _ in program.blocks for i in body):
            return False
    return True


def range_reads(blocks):
    """Registers that must agree at each step of the range check."""
    from region_ranges import edges

    used = {key for body, _ in blocks for inst in body for key in reads(inst)}
    for _, term in blocks:
        for _, phis, condition, _ in edges(term):
            if condition is not None:
                used.add((1, condition))
            used.update(key for inst in phis for key in reads(inst))
    return sorted(used)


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


def following(term):
    """The blocks that can come after a terminator."""
    return {"br": term[1:2], "brcond": term[2:5:2]}.get(term[0], ())


def reached(blocks, first, gone=None):
    """The blocks that a path from the blocks `first` enters, if no path goes through the block `gone`."""
    seen, left = set(), [b for b in first if b != gone]
    while left:
        if (b := left.pop()) not in seen:
            seen.add(b)
            left += [x for x in following(blocks[b][1]) if x != gone]
    return seen


def certain(blocks, bits):
    """The positions of `large` that have each of their results in each entry state of a refutation.

    Each path from the entry to a return must go through the block of the site. The operand of an `anyext` can be poison, and
    then the site has one result. So its operand must be a load of the entry memory: the witness gives each byte that a load
    can read, and no store is before the load on a path.
    """
    returns = {b for b, (_, term) in enumerate(blocks) if term[0] == "ret"}
    stores = {b for b, (insts, _) in enumerate(blocks) if any(i[0] == "access" and i[1]["kind"] == "store" for i in insts)}
    written, loaded = reached(blocks, [x for b in stores for x in following(blocks[b][1])]), set()
    for insts, _ in (part for b, part in enumerate(blocks) if b not in written):
        for i in insts:
            if i[0] == "access" and i[1]["kind"] == "store":
                break
            if i[0] == "access" and i[1]["place"][0] == "space":
                loaded.add((i[1]["w"], i[1]["reg"]))
    return [[b, k] for b, k in large(blocks, bits) if not reached(blocks, [0], b) & returns
            and (blocks[b][0][k][0] == "pick" or (blocks[b][0][k][1], blocks[b][0][k][4]) in loaded)]


def lowered(blocks, sites):
    """The blocks with `fixed` at the positions `sites`. A position without such a site is an error."""
    out = [(list(insts), term) for insts, term in blocks]
    for b, k in sites:
        out[b][0][k] = fixed(out[b][0][k]) or out[b][0][len(out[b][0])]
    return out
