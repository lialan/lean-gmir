"""Ranges of bytes, alias evidence and bytes of several stores, for region_memory_search.py. Untrusted.

Each function computes what the Lean function of the same name in GMIR/MemorySim.lean and GMIR/MemoryAlias.lean computes.
A span is (store, root, offset, size), and the root is None or an old register (width, number). `mem` is the relation
of the memories (`region_memory_search.Memory`), and `old` gives the instruction at a position (block, index).

`learn` proposes the facts of the rule `MemorySim.learn`: ranges without a common byte, and the bits of a loaded value whose
bytes come from several stores. The kernel computes the evidence again. A wrong fact here is rejected.
"""
import region_load_search as loads

DEPTH = 3


def store_of(place):
    return 16 + place[1] if place[0] == "frame" else 0 if place[1] in (0, 1, 4) else place[1]


def resolve(facts, w, q):
    return next(((p, k) for fw, fq, p, k in facts if (fw, fq) == (w, q)), (q, 0))


def gap_of(one, two, w):
    return (two[2] + (2 ** w - one[2] % 2 ** w)) % 2 ** w


def apart(one, two):
    if one[0] != two[0]:
        return True
    if one[1] != two[1]:
        return False
    if one[1] is None:
        return one[2] + one[3] <= two[2] or two[2] + two[3] <= one[2]
    d = gap_of(one, two, one[1][0])
    return one[3] <= d and d + two[3] <= 2 ** one[1][0]


def covers(one, two):
    if one[:2] != two[:2]:
        return False
    if one[1] is None:
        return one[2] <= two[2] and two[2] + two[3] <= one[2] + one[3]
    return gap_of(one, two, one[1][0]) + two[3] <= one[3]


def grain(e):
    return e["align"] if e["place"][0] == "space" else 1


def ready(mem, old, span, align):
    return any(mem.locate(g) == span and grain(g) % align == 0 for g in (old(at)[1] for at in mem.done))


def far(mem, old, e, one, two):
    return apart(one, two) or any(
        l == one and covers(d, two) and grain(e) % la == 0 and ready(mem, old, d, da)
        or d == one and covers(l, two) and grain(e) % da == 0 and ready(mem, old, l, la) for l, la, d, da in mem.aparts) or any(
        constants(e, old(at)[1]) and (span := mem.locate(old(at)[1])) and covers(span, two) for at in mem.done)


def constants(e, g):
    """`MemoryEffect.constants`: one access reads space 4, and the other one stores through space 0 or 1."""
    a, b = e["place"], g["place"]
    return a[0] == b[0] == "space" and any(x[1] == 4 and y[1] in (0, 1) and s["kind"] == "store" for x, y, s in ((a, b, g), (b, a, e)))


def byte(span, i):
    return span[0], span[1], span[2] + i, 1


def cut(mem, old, e, part):
    """The bytes of a stored value that stay after the store `e`."""
    span, w, v, keep = part
    if span[0] != store_of(e["place"]):
        return part
    own = mem.locate(e)
    if own is None:
        return span, w, v, ()
    return part if far(mem, old, e, own, span) else (span, w, v, tuple(i for i in keep if apart(own, byte(span, i))))


# Bounds of a register


def truth(mem, c):
    found = loads.row_fact(mem.bits, 1, c)
    return {(None, ("1",)): True, (None, ("0",)): False}.get(found)


def range_of(pred, answer, c, w):
    top = 2 ** w - 1
    return {("ult", True): (0, max(c - 1, 0)), ("uge", False): (0, max(c - 1, 0)), ("ult", False): (c, top),
            ("uge", True): (c, top), ("ule", True): (0, c), ("ugt", False): (0, c), ("ule", False): (c + 1, top),
            ("ugt", True): (c + 1, top), ("eq", True): (c, c), ("ne", False): (c, c)}.get((pred, answer))


def operands(inst, *keys):
    """The operands (width, register) of a deterministic instruction with one of these operations, or None."""
    if type(inst[0]) is not int or inst[2][0] != "op" or inst[2][1] not in keys or any(a[0] != "in" for a in inst[2][3]):
        return None
    return [(a[2], a[1]) for a in inst[2][3]]


def compared(inst):
    """`Inst.asCmp`: (result, width, predicate, a, b)."""
    if type(inst[0]) is int and inst[2][0] == "op" and inst[2][1].startswith("G_ICMP:"):
        found = operands(inst, inst[2][1])
        return found and (inst[1], found[0][0], inst[2][1][7:], found[0][1], found[1][1])
    return None


def hint(mem, known, w, x, inst):
    if (inst[0], inst[1]) == (w, x):
        if found := operands(inst, "G_ZEXT", "G_SEXT", "G_TRUNC"):
            (v, y), = found
            low, high = known(v, y)
            return (low, high) if v <= w and (inst[2][1] != "G_SEXT" or high < 2 ** (v - 1)) else None
        if found := operands(inst, "G_SHL"):
            (_, y), (v, k) = found
            root, c = resolve(mem.facts, v, k)
            c %= 2 ** v
            if root is None and c < w:
                low, high = known(w, y)
                return (low << c, high << c) if high << c < 2 ** w else None
        return None
    found = compared(inst)
    if found and found[1] == w and found[3] == x:
        root, c = resolve(mem.facts, w, found[4])
        answer = truth(mem, found[0])
        return range_of(found[2], answer, c % 2 ** w, w) if root is None and answer is not None else None
    return None


def bound(mem, old, n, w, x):
    bits = loads.row_fact(mem.bits, w, x)[1]
    low, high = loads.low(bits), loads.high(bits)
    for at in mem.defs if n else ():
        found = hint(mem, lambda v, y: bound(mem, old, n - 1, v, y), w, x, old(at))
        if found:
            low, high = max(low, found[0]), min(high, found[1])
    return low, high


def widen(mem, old, span):
    if span[1] is None:
        return None
    w, q = span[1]
    for at in mem.defs:
        inst = old(at)
        if (inst[0], inst[1]) == (w, q) and (found := operands(inst, "G_ADD")):
            (_, p), (_, x) = found
            root, k = resolve(mem.facts, w, p)
            low, high = bound(mem, old, DEPTH, w, x)
            if root is not None and low <= high:
                return span[0], (w, root), k + low + span[2], high - low + span[3]
    return None


def zones(mem, old, span):
    out = [span]
    while len(out) <= DEPTH and (more := widen(mem, old, out[-1])):
        out.append(more)
    return out


def distinct(mem, old, w, p, q):
    for at in mem.defs:
        found = compared(old(at))
        if found and found[1] == w and {resolve(mem.facts, w, r) for r in found[3:]} == {(p, 0), (q, 0)} and \
                (found[2], truth(mem, found[0])) in (("ne", True), ("eq", False)):
            return True
    return False


def evidence(mem, old, fact):
    one, la, two, da = fact
    if None in (one[1], two[1]):
        return False
    if any(apart(l, d) for l in zones(mem, old, one) for d in zones(mem, old, two)):
        return True
    (w, p), (v, q) = one[1], two[1]
    return w == v and p != q and distinct(mem, old, w, p, q) and one[2] % 2 ** w == two[2] % 2 ** w and la == da and \
        max(one[3], two[3]) <= la


# Bytes of several stores


def byte_at(mem, span, j):
    for (store, root, off, size), w, v, keep in mem.parts:
        k = span[2] + j - off if root is None else (span[2] + j + (2 ** root[0] - off % 2 ** root[0])) % 2 ** root[0]
        if (store, root) == span[:2] and k in keep and k < size and 8 * k + 8 <= w:
            found = loads.row_fact(mem.bits, w, v)
            if found[0] is not None or all(type(b) is str for b in found[1]):
                return found, size - 1 - k if mem.big else k
    return None


def joined(mem, span, w):
    """The fact of a load of the range, or None."""
    if w != 8 * span[3]:
        return None
    parts = [byte_at(mem, span, i) for i in range(span[3])]
    if mem.big:
        parts.reverse()
    if None in parts:
        return None
    root = next((f[0] for f, _ in parts if f[0]), None)
    if any(f[0] not in (None, root) for f, _ in parts):
        return None
    return root, tuple(f[1][8 * k + b] for f, k in parts for b in range(8))


def learn(mem, old, access, shows=None):
    """The relation with more facts, or None. `access` is the effect that runs next on the old side, or None.

    `shows` tells whether two ranges have no common byte. The default is `evidence`."""
    shows = shows or evidence
    rows = {(r[0], r[1]) for r in mem.bits}
    for span, w, v, _ in mem.held:
        if (w, v) not in rows and (found := joined(mem, span, w)) and found[0] != (w, v) and any(b != "?" for b in found[1]) and \
                ready(mem, old, span, 1):
            return mem.but(bits=[(w, v, found), *mem.bits])
    done = [(g, mem.locate(g)) for g in (old(at)[1] for at in mem.done)]
    pairs = []
    if access and (own := mem.locate(access)):
        others = {*mem.dirty, *(h[0] for h in mem.held), *(p[0] for p in mem.parts)}
        pairs += [(access, own, d) for d in others]
    # The new side can repeat an old access after an old store that it has not done.
    pairs += [(g, l, d) for g, l in done if l for d in mem.dirty]
    found, seen = [], set()
    for e, one, two in sorted(pairs, key=lambda x: repr(x[1:])):
        if one[0] != two[0] or (one, two) in seen or far(mem, old, e, one, two):
            continue
        seen |= {(one, two), (two, one)}
        aligns = [grain(g) for g, l in done if l == two]
        if aligns:
            align = min(grain(e), max(aligns))
            fact = one, align, two, align
            if fact not in mem.aparts and shows(mem, old, fact):
                found.append(fact)
    return mem.but(aparts=[*found, *mem.aparts]) if found else None
