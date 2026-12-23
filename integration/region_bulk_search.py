"""Steps for copies of a fixed length, for region_memory_search.py. Untrusted.

region_bulk.py writes a copy as a test, a load and a store. Each function here proposes a step of GMIR/MemoryBulk.lean and
computes what the Lean function of the same name computes. The kernel computes the conditions again.
"""
import region_alias_search as alias
import region_weave_search as weaves
from region_alias_search import far, operands, resolve, store_of
from region_program import LOCATIONS


def tested(inst):
    """(result, dividend, divisor) of the division of a test (`testDivision`), or None."""
    found = operands(inst, "G_UDIV") if inst[0] == 1 else None
    return found and (inst[1], found[0][1], found[1][1])


def copy_test(mem, old, k):
    """The `CopyTest` with the result `k`, or None."""
    known = {tuple(old(at)[:2]): old(at) for at in mem.defs}

    def parts(w, q, *keys):
        inst = known.get((w, q))
        return operands(inst, *keys) if inst else None
    both = parts(1, k, "G_OR")
    if not both:
        return None
    e, a = both[0][1], both[1][1]
    same, below = parts(1, e, "G_ICMP:eq"), parts(1, a, "G_ICMP:ult")
    if not same or not below:
        return None
    (w, d), (_, s) = same
    (v, u), (_, m) = below
    moved = parts(w, u, "G_ADD") if v == w else None
    if not moved or parts(w, moved[0][1], "G_SUB") != same:
        return None
    t, c = moved[0][1], moved[1][1]
    root, value = resolve(mem.facts, w, c)
    return dict(w=w, n=2 ** w - value, d=d, s=s, t=t, u=u, a=a, e=e, k=k, c=c, m=m) if root is None else None


def cases(x, mem):
    """The relations for equal ranges and for ranges without a common byte (`CopyTest.equal`, `CopyTest.apart`)."""
    root = resolve(mem.facts, x["w"], x["s"])
    return (mem.but(facts=[(x["w"], x["d"], *root), *mem.facts]), mem.but(bits=[(1, x["a"], (None, ("1",))), *mem.bits]))


def part_of(span, mem, w, r, n):
    """`Span.partOf`."""
    p, k = resolve(mem.facts, w, r)
    return p is not None and span[1] == (w, p) and (span[2] + (2 ** w - k % 2 ** w)) % 2 ** w + span[3] <= n


def distant(mem, old, access):
    """(test, relation with more alias facts) from a passed test, or None."""
    for at in mem.defs:
        inst = old(at)
        x = copy_test(mem, old, inst[1]) if inst[0] == 1 else None
        if not x or alias.truth(mem, x["a"]) is not True:
            continue

        def shows(mem, old, fact, d=(x["w"], x["d"], x["n"]), s=(x["w"], x["s"], x["n"])):
            one, _, two, _ = fact
            return part_of(one, mem, *d) and part_of(two, mem, *s) or part_of(one, mem, *s) and part_of(two, mem, *d)
        more = alias.learn(mem, old, access, shows)
        if more:
            return x, more
    return None


def rewrites(mem, e):
    """The store writes the value that the memory holds."""
    span = mem.locate(e)
    return span is not None and any(h[:3] == (span, e["w"], e["reg"]) for h in mem.held)


def behind(mem, e, at, old):
    """`MemRel.behind`."""
    span = mem.locate(e)
    if span is None:
        return mem.stored(e, at, mem.dirty, [store_of(e["place"]), *mem.lost], old)
    now = mem.stored(e, at, [span, *mem.dirty], mem.lost, old)
    if not weaves.Origins(now, old).whole(span):
        return now
    return now.but(dirty=[*(alias.byte(span, i) for i in range(span[3])), *(d for d in now.dirty if d != span)])


def between(pairs, mem, old, at, e, news, j, live, traps):
    """Yield (new instructions, those before the store, outputs, relation) for `MemorySim.between`.

    `e` is the next old store. The step is of use only if a new load can read a byte that this store writes.
    """
    chunk, made, rows, first, near = weaves.Chunk(pairs, mem, old), [], [], None, False
    for size, inst in enumerate(news[j:j + weaves.CHUNK], 1):
        access = inst[0] == "access"
        if not access and (type(inst[0]) is str or inst[1] >= LOCATIONS or traps(inst)):
            break
        store = access and inst[1]["kind"] == "store"
        if store and first is None:
            if not near:
                return
            first, chunk.now = size - 1, behind(chunk.now, e, at, old)
        if access and not store:
            found, own = weaves.spot(inst[1], chunk.root), mem.locate(e)
            near |= not found or not own or found[1][0] == own[0] and not far(mem, old, e, own, found[1])
        if not chunk.run(inst):
            break
        if not store:
            made.append((inst[1]["w"], inst[1]["reg"]) if access else (inst[0], inst[1]))
        else:
            outs = weaves.outputs(pairs, chunk, made)
            named = {(w, b) for w, _, b in outs}
            rows.append((sum(x in live[j + size] and x not in named for x in made), -size, outs, chunk.now))
    for _, size, outs, after in sorted(rows, key=lambda r: r[:2]):
        yield -size, first, outs, after
