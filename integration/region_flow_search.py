"""Facts about memory at joins, for the proof search of region_memory_search.py. Untrusted.

Two joins occur. A select, a minimum or a bit operation gets its value from two values (`merged`, for the rule
`MemorySim.merge` in GMIR/MemoryMerge.lean). A block gets its state from several edges (`cross` and `meet`, for
`MemRel.crosses` in GMIR/MemoryFlow.lean). In both, the result is what is true for each source.

A value from two sources has no common root. Its fact has the value itself as root: the constant bits, and the bits
that repeat another bit. The proof document states the result, and the kernel decides it again for each source.
"""
import region_load_search as loads

SOURCES = {"G_SELECT": (1, 2), **dict.fromkeys(("G_SMIN", "G_SMAX", "G_UMIN", "G_UMAX", "G_AND", "G_OR", "G_XOR"), (0, 1))}


def own(facts, x, constant=None):
    """The strongest fact with the root `x` that `Fact.own` accepts for each fact, or None if it says nothing.

    `constant` gives the known value of a bit from the bits of the sources. Without it, all sources must agree.
    """
    first, bits = {}, []
    for i, column in enumerate(zip(*(f[1] for f in facts))):
        value = constant(column) if constant else column[0] if len(set(column)) == 1 else None
        bits.append(value if value in ("0", "1") else i if "?" in column else first.setdefault(column, i))
    return None if bits == list(range(x[0])) else (x, tuple(bits))


def merged(inst, look):
    """The fact for the rule `merge` about the result of a deterministic instruction, or None."""
    w, dst, e = inst
    if e[0] != "op" or e[1] not in SOURCES:
        return None
    facts = [loads.atom_fact(e[3][k], look) for k in SOURCES[e[1]]]
    if e[1] not in loads.BITS:
        return own(facts, (w, dst))

    def constant(column):
        # A bit of a root says nothing next to a bit of another root.
        return loads.BITS[e[1]](*(b if type(b) is str else "?" for b in column))
    return own(facts, (w, dst), constant)


def cross(mem, phis, old, resolve):
    """The memory relation after an edge with the PHIs of the old side. `resolve` is `Inst.root`."""
    xs = {(i[0], i[1]) for i in phis}
    kept = mem.leave(xs, old)
    bits, facts, held = [], [], []
    for inst in phis:
        w, dst, e = inst
        fact = loads.expression(inst, lambda v, q: loads.row_fact(mem.bits, v, q))
        if fact and fact[0] in xs:
            fact = own([fact], (w, dst))
        if fact:
            bits.append((w, dst, fact))
        found = resolve(mem.facts, inst)
        if found and (found[0] is None or (w, found[0]) not in xs):
            facts.append((w, dst, *found))
        if e[0] == "in":
            held += [(s, w, dst, exact) for s, v, q, exact in mem.held if (v, q) == (w, e[1]) and s[1] not in xs]
    return kept.but(bits=[*bits, *kept.bits], facts=[*facts, *kept.facts], held=[*held, *kept.held])


def meet(one, two, phis):
    """What is true on both edges. `phis` are the registers that each edge to the block writes."""
    rows = {}
    for w, q, f in two.bits:
        rows.setdefault((w, q), f)
    bits = []
    for w, q, f in one.bits:
        g = rows.get((w, q))
        if f != g:
            f = own([f, g], (w, q)) if g and (w, q) in phis else None
        if f:
            bits.append((w, q, f))
    return one.meet(two).but(bits=bits)
