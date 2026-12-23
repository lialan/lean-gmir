"""Summary of the memory effects of a region, for the rule `MemorySim.region`. Untrusted.

Each function computes what the Lean function of the same name in GMIR/MemorySummary.lean computes. The search uses the
result only to propose a step. The summary in the evidence (`memory.json`) comes from Lean, and strict replay compares it.

A region is a list of instructions. Each access of its summary is (position, effect, range or None, needed loads).
"""
from region_alias_search import apart, resolve, store_of
from region_choice import is_site
from region_program import LOCATIONS
from region_weave_search import root_of, spot


def names(inst):
    """The registers (width, number) that an instruction reads."""
    if inst[0] == "access":
        e = inst[1]
        return {(e["aw"], e["addr"]), *([(e["w"], e["reg"])] if e["kind"] == "store" else []),
                *([(e["aw"], e["place"][2])] if e["place"][0] == "frame" else [])}
    if is_site(inst):
        kind, *rest = inst
        return {"pick": set(), "freeze": {(rest[0], rest[-1])}, "anyext": {(rest[0], rest[-1])},
                "use": {(rest[0], rest[2]), (1, rest[-1])} if kind == "use" else set()}[kind]
    atoms = inst[2][3] if inst[2][0] == "op" else [inst[2]]
    return {(a[2], a[1]) for a in atoms if a[0] == "in"}


def written(inst):
    if inst[0] == "access":
        return [(inst[1]["w"], inst[1]["reg"])] if inst[1]["kind"] == "load" else []
    if is_site(inst):
        return [(inst[2], inst[3]) if inst[0] == "anyext" else (inst[1], inst[2])]
    return [(inst[0], inst[1])]


def outputs(insts):
    return [x for inst in insts for x in written(inst)]


def accesses(insts):
    return scan(insts)[0]


def scan(insts):
    """The accesses, and for each written register its root and the loads that it needs."""
    roots, needs, out = {}, {}, []

    def look(w, q):
        return roots.get((w, q), (q, 0))
    for pos, inst in enumerate(insts):
        loads = sorted({k for x in names(inst) for k in needs.get(x, ())})
        if inst[0] == "access":
            found = spot(inst[1], look)
            out.append((pos, inst[1], found and found[1], loads))
            loads = [pos]
        for x in written(inst):
            roots[x] = None if inst[0] == "access" or is_site(inst) else root_of(inst, look)
            needs[x] = loads
    return out, roots, needs


def writes(access):
    return access[1]["kind"] != "load"


def before(one, two):
    """`Access.before`: the accesses must keep their order."""
    if not (writes(one) or writes(two)):
        return False
    if None in (one[2], two[2]):
        return store_of(one[1]["place"]) == store_of(two[1]["place"])
    return not apart(one[2], two[2])


def untouched(summary, span):
    return all(not writes(a) or (apart(a[2], span) if a[2] else store_of(a[1]["place"]) != span[0]) for a in summary)


def through(facts, span):
    """`Span.through`: the same range from the root of its root."""
    if span is None or span[1] is None:
        return span
    (w, q), (p, k) = span[1], resolve(facts, *span[1])
    return (span[0], None, (k + span[2]) % 2 ** w, span[3]) if p is None else (span[0], (w, p), k + span[2], span[3])


def region(mem, insts, old):
    """`MemRel.region`: the relation after the old side ran the region alone."""
    summary = [(*a[:2], through(mem.facts, a[2]), a[3]) for a in accesses(insts)]
    return mem.but(
        held=[h for h in mem.held if untouched(summary, h[0])],
        parts=[p for p in mem.parts if untouched(summary, p[0])],
        dirty=[*(a[2] for a in summary if writes(a) and a[2]), *mem.dirty],
        lost=[*(store_of(a[1]["place"]) for a in summary if writes(a) and not a[2]), *mem.lost]).leave(set(outputs(insts)), old)


def tail(olds, i, news, j):
    """The number of old instructions from `i` that can run alone: the new side has no instruction before the next result."""
    if j < len(news) and (news[j][0] == "access" or is_site(news[j]) or news[j][1] < LOCATIONS):
        return 0
    size = 0
    while i + size < len(olds) and all(q < LOCATIONS for _, q in written(olds[i + size])):
        size += 1
    part = olds[i:i + size]
    return size if size > 1 and any(x[0] == "access" for x in part) else 0


def rooted(x, root):
    """`rootJson`."""
    return dict(reg=list(x), root=root and dict(base=None if root[0] is None else [x[0], root[0]], off=root[1]))


def moves(phis):
    return [rooted((w, q), root_of((w, q, e), lambda _, p: (p, 0))) for w, q, e in phis]


def document(blocks, memory):
    """The summary of a function as Lean prints it (`MemoryProgram.summary`). `blocks` has (instructions, terminator)."""
    out, hidden = [], {16 + k for k, f in enumerate(memory["frames"]) if not f["observed"]}
    for insts, term in blocks:
        found, roots, needs = scan(insts)
        rows = [dict(at=a[0], write=writes(a), store=store_of(a[1]["place"]), needs=a[3], size=a[1]["size"],
                     align=a[1]["align"], origin=a[1]["origin"], observed=store_of(a[1]["place"]) not in hidden,
                     range=None if a[2] is None else dict(store=a[2][0], root=a[2][1] and list(a[2][1]), off=a[2][2], size=a[2][3]),
                     after=[x[0] for x in found[:k] if before(x, a)]) for k, a in enumerate(found)]
        edges = {"br": lambda: [dict(to=term[1], condition=None, value=None, moves=moves(term[2]))],
                 "brcond": lambda: [dict(to=term[2], condition=term[1], value=True, moves=moves(term[3])),
                                    dict(to=term[4], condition=term[1], value=False, moves=moves(term[5]))],
                 }.get(term[0], list)()
        out.append(dict(accesses=rows, edges=edges, outputs=[dict(rooted(x, roots[x]), needs=needs[x]) for x in outputs(insts)]))
    return out
