"""Accesses with other sizes on the new side, for region_memory_search.py. Untrusted.

A weave is (roots, bits), as `GMIR.Weave` in GMIR/MemoryWeave.lean. The roots are old registers (width, number). A bit is
"0", "1", "?" or (width, register, number of the bit). Each function computes what the Lean function of the same name in
GMIR/MemoryOrigin.lean and GMIR/MemoryResize.lean computes. The kernel computes everything again, so a wrong weave here
is rejected.

`steps` proposes the steps of `MemorySim.weave` and `MemorySim.split`.
"""
import region_alias_search as alias
import region_load_search as loads
from region_alias_search import apart, covers, far, resolve, store_of
from region_program import LOCATIONS

# The largest number of new instructions in one step, and of old instructions between a value and its roots.
CHUNK = 64
DEPTH = 8
# The largest dirty range that becomes its bytes.
SPLIT = 64


def document(span):
    return dict(store=span[0], root=None if span[1] is None else list(span[1]), off=span[2], size=span[3])


def level(e):
    return 1 if e["kind"] == "load" else 2


def number(f):
    return loads.low(f[1]) if not f[0] and all(b in ("0", "1") for b in f[1]) else None


def expression(inst, look):
    """`Expr.weave` of a deterministic instruction, or None."""
    w, _, e = inst
    atoms = e[3] if e[0] == "op" else [e]
    args = [look(a[2], a[1]) if a[0] == "in" else ((), loads.atom_fact(a, None)[1]) for a in atoms]
    if None in args:
        return None
    if e[0] != "op":
        return args[0]
    key, (roots, bits) = e[1], args[0]
    if key == "G_MERGE_VALUES":
        # Even an extracted subfield of a strict merge depends on every operand.
        return tuple(r for rs, _ in args for r in rs), tuple(b for _, bs in args for b in bs)
    if key.startswith(("G_UNMERGE_VALUES#", "G_EXTRACT:")):
        start = w * int(key.split("#")[1]) if "#" in key else int(key.split(":")[1])
        return roots, bits[start:start + w]
    if key in ("G_ZEXT", "G_TRUNC", "G_SEXT"):
        fill = bits[-1] if key == "G_SEXT" else "0"
        return roots, tuple(bits[i] if i < len(bits) else fill for i in range(w))
    if key.startswith("G_SEXT_INREG:"):
        k = int(key[13:])
        return roots, tuple(bits[min(i, k - 1)] for i in range(w))
    if len(args) != 2:
        return None
    if key in loads.BITS:
        return roots + args[1][0], tuple(map(loads.BITS[key], bits, args[1][1]))
    if key == "G_MUL" and w % 8 == 0 and set(bits[8:]) <= {"0"} and args[1][1] == (("1",) + ("0",) * 7) * (w // 8):
        # `Weave.splats`: one byte in each byte.
        return roots + args[1][0], bits[:8] * (w // 8)
    if key in ("G_SHL", "G_LSHR", "G_ASHR"):
        k = number(args[1])
        if k is None or k >= w:
            return None
        if key == "G_SHL":
            return roots, ("0",) * k + bits[:w - k]
        return roots, bits[k:] + (bits[-1] if key == "G_ASHR" else "0",) * k
    return None


def root_of(inst, look):
    """`Expr.root`. `look` gives the root and the constant of a register, or None."""
    w, _, e = inst
    if e[0] == "lit":
        return None, int(e[2], 16)
    if e[0] == "in":
        return look(w, e[1])
    if e[1] != "G_ADD" or e[3][0][0] != "in":
        return None
    r = look(w, e[3][0][1])
    k = (None, int(e[3][1][2], 16)) if e[3][1][0] == "lit" else look(w, e[3][1][1])
    return (r[0], r[1] + k[1]) if r and k and k[0] is None else None


def spot(e, look):
    """`MemoryEffect.spot`: ((root, constant) of the address, range), or None."""
    r = look(e["aw"], e["addr"])
    if r is None:
        return None
    if e["place"][0] == "space":
        return r, (store_of(e["place"]), None if r[0] is None else (e["aw"], r[0]),
                   r[1] % 2 ** e["aw"] if r[0] is None else r[1], e["size"])
    o = look(e["aw"], e["place"][2])
    return (r, (store_of(e["place"]), None, (r[1] - o[1]) % 2 ** e["aw"], e["size"])) if o and o[0] == r[0] else None


class Origins:
    """Where the values and the bytes of the old side come from, for one state."""

    def __init__(self, mem, old, made=None):
        self.mem, self.old, self.made = mem, old, {} if made is None else made

    def weave(self, w, q, n=DEPTH):
        """`MemRel.weave`."""
        if (w, q, n) not in self.made:
            self.made[w, q, n] = self.find(w, q, n)
        return self.made[w, q, n]

    def find(self, w, q, n):
        own = ((w, q),), tuple((w, q, j) for j in range(w))
        if not n:
            return own
        taken = next((v for c, v in self.mem.conds if (1, c) == (w, q)), None)
        if taken is not None:
            # `MemRel.taken` puts the equation of a condition before the one of its instruction.
            return (), ("1" if taken else "0",)
        at = next((d for d in self.mem.defs if self.old(d)[:2] == (w, q)), None)
        found = at and expression(self.old(at), lambda v, r: self.weave(v, r, n - 1))
        if found and "?" not in found[1]:
            return found
        root, bits = loads.row_fact(self.mem.bits, w, q)
        if root == (w, q) and (parts := self.inside(w, q)):
            return self.join([(self.weave(v, r, n - 1), k) for v, r, k in parts])
        source = ((), ()) if root is None else own if root == (w, q) else self.weave(*root, n - 1)
        return source[0], tuple(b if type(b) is str else source[1][b] for b in bits)

    @staticmethod
    def index(span, d, j):
        """`Span.index`."""
        if span[1] is None:
            return span[2] + j - d[2]
        top = 2 ** span[1][0]
        return (span[2] + j + top - d[2] % top) % top

    def part(self, span, j):
        """`MemRel.partAt`."""
        for d, w, v, keep in self.mem.parts:
            if d[:2] == span[:2] and (k := self.index(span, d, j)) in keep and k < d[3] and 8 * k + 8 <= w:
                return w, v, d[3] - 1 - k if self.mem.big else k
        return None

    def held(self, span, j):
        """`MemRel.heldAt`. A poison value that a load gave says nothing about one byte."""
        for d, w, v, _ in self.mem.held:
            if d[:2] == span[:2] and 0 <= (k := self.index(span, d, j)) < d[3] and w == 8 * d[3] and \
                    alias.ready(self.mem, self.old, d, 1):
                return w, v, d[3] - 1 - k if self.mem.big else k
        return None

    def inside(self, w, q):
        """`MemRel.inside`."""
        span = next((d for d, v, r, _ in self.mem.held if (v, r) == (w, q) and w == 8 * d[3] and
                     alias.ready(self.mem, self.old, d, 1)), None)
        parts = [self.part(span, i) for i in range(span[3])] if span else [None]
        if self.mem.big:
            parts.reverse()
        return None if None in parts or any(p[:2] == (w, q) for p in parts) else parts

    @staticmethod
    def join(parts):
        """`Weave.join`."""
        return tuple(r for f, _ in parts for r in f[0]), tuple(b for f, k in parts for b in f[1][8 * k:8 * k + 8])

    def gather(self, span):
        """`MemRel.gather`."""
        found = [self.part(span, i) or self.held(span, i) for i in range(span[3])]
        if None in found:
            return None
        if self.mem.big:
            found.reverse()
        return self.join([(self.weave(w, v), k) for w, v, k in found])

    def repeats(self, span, f):
        """`MemRel.repeats`: a store of `f` writes the bytes that the old memory has."""
        for i in range(span[3]):
            at = self.part(span, i)
            if at is None:
                return False
            j = span[3] - 1 - i if self.mem.big else i
            g, mine = self.weave(*at[:2]), f[1][8 * j:8 * j + 8]
            if not set(f[0]) <= set(g[0]) or mine != g[1][8 * at[2]:8 * at[2] + 8] or "?" in mine:
                return False
        return True

    # The accesses that the old side did

    def beside(self, e, r, good):
        """`MemRel.beside`."""
        for at in self.mem.done:
            g = self.old(at)[1]
            q, k = resolve(self.mem.facts, g["aw"], g["addr"])
            if (g["aw"], q) == (e["aw"], r[0]) and good(g, (r[1] - k) % 2 ** e["aw"]):
                return True
        return False

    def steady(self, e, r):
        """`MemRel.steady`."""
        top = 2 ** e["aw"]
        return self.beside(e, r, lambda g, d: g["align"] % e["align"] == 0 == d % e["align"] and top % e["align"] == 0) and \
            self.beside(e, r, lambda g, d: d + e["size"] <= g["size"] or top % g["align"] == 0 and
                        d % g["align"] + e["size"] <= g["align"])

    def whole(self, span):
        """`MemRel.whole`."""
        return span[1] is None or self.steady(dict(aw=span[1][0], size=span[3], align=1), (span[1][1], span[2]))

    def trim(self, span):
        """`MemRel.trim`."""
        out = []
        for d in self.mem.dirty:
            if not covers(span, d):
                out += [x for x in (alias.byte(d, i) for i in range(d[3])) if not covers(span, x)] \
                    if covers(d, span) and self.whole(d) else [d]
        return out

    def grants(self, e, span, clean, i):
        """`MemRel.grants`."""
        one = alias.byte(span, i)
        for at in self.mem.done:
            g = self.old(at)[1]
            if g["place"][:2] != e["place"][:2] or level(e) > level(g):
                continue
            own = self.mem.locate(g)
            if own and covers(own, one) and (not clean or span[0] not in self.mem.lost and all(
                    x[0] != span[0] or far(self.mem, self.old, g, own, x) or apart(one, x) for x in self.mem.dirty)):
                return True
        return False


class Chunk:
    """The new instructions that ran since the start of the step (`fuse`)."""

    def __init__(self, pairs, mem, old):
        self.partners = {}
        for w, a, b in sorted(pairs):
            self.partners.setdefault((w, b), a)
        self.first, self.now, self.old, self.fresh, self.split = Origins(mem, old), mem, old, {}, []

    def root(self, w, q):
        if (w, q) in self.fresh:
            return self.fresh[w, q][0]
        a = self.partners.get((w, q))
        return None if a is None else resolve(self.first.mem.facts, w, a)

    def bits(self, w, q):
        if (w, q) in self.fresh:
            return self.fresh[w, q][1]
        a = self.partners.get((w, q))
        return None if a is None else self.first.weave(w, a)

    def run(self, inst):
        """`fuseOne`. Return True if the rule accepts the instruction. `split` gets the ranges that a store fills in part."""
        if inst[0] != "access":
            self.fresh[inst[0], inst[1]] = root_of(inst, self.root), expression(inst, self.bits)
            return True
        # A step changes only the dirty ranges, so the values of the old side stay.
        e, now = inst[1], Origins(self.now, self.old, self.first.made)
        found = spot(e, self.root)
        if not found or not now.steady(e, found[0]):
            return False
        span = found[1]
        if not all(now.grants(e, span, e["kind"] == "load", i) for i in range(e["size"])):
            return False
        if e["kind"] == "load":
            self.fresh[e["w"], e["reg"]] = None, now.gather(span)
            return True
        f = self.bits(e["w"], e["reg"])
        if f and now.repeats(span, f):
            self.split = [d for d in self.now.dirty if not covers(span, d) and d[:2] == span[:2] and 1 < d[3] <= SPLIT
                          and not covers(d, span) and not apart(span, d) and now.whole(d)]
            self.now = self.now.but(dirty=now.trim(span))
        else:
            self.now = self.now.but(dirty=[span, *self.now.dirty])
        return True


def choose(pairs, mem, old, site, news, traps):
    """Match the preserved bits of an old extension to a new load sequence."""
    if not mem.done or not news or news[0][0] != "access":
        return
    chunk = Chunk(pairs, mem, old)
    _, v, w, _, a = site
    source = chunk.first.weave(v, a)
    for size, x in enumerate(news[:CHUNK], 1):
        if x[0] == "anyext":
            _, low, high, dst, arg = x
            bits = chunk.bits(low, arg)
            if not bits or low > high:
                return
            chunk.fresh[high, dst] = None, (bits[0], bits[1] + ("?",) * (high - low))
        elif x[0] == "access":
            if x[1]["kind"] != "load" or not chunk.run(x):
                return
        elif isinstance(x[0], str) or x[1] >= LOCATIONS or traps(x):
            return
        else:
            chunk.run(x)
            if x[0] == w and (f := chunk.bits(w, x[1])) and same(source, (f[0], f[1][:v])):
                yield size, x[1]


def same(f, g):
    """`Weave.same`."""
    return g is not None and set(g[0]) <= set(f[0]) and f[1] == g[1] and "?" not in f[1]


def steps(pairs, mem, old, news, j, live, traps):
    """Yield ("split", range) or ("weave", number of new instructions, outputs, relation of the memories).

    `live[k]` has the new registers that something reads after the first `k` instructions of the block.
    """
    if not mem.done:
        return
    chunk, made, rows, accesses, plain = Chunk(pairs, mem, old), [], [], 0, []
    for size, inst in enumerate(news[j:j + CHUNK], 1):
        access = inst[0] == "access"
        if not access and (type(inst[0]) is str or inst[1] >= LOCATIONS or traps(inst)) or not chunk.run(inst):
            break
        if any(d in mem.dirty for d in chunk.split):
            yield "split", next(d for d in chunk.split if d in mem.dirty)
            return
        store = access and inst[1]["kind"] == "store"
        accesses += access
        if not store:
            made.append((inst[1]["w"], inst[1]["reg"]) if access else (inst[0], inst[1]))
        if not accesses:
            plain.append(made[-1])
            continue
        outs = outputs(pairs, chunk, made)
        named = {(w, b) for w, _, b in outs}
        if store or made[-1] in named or access and made[-1] not in live[j + size]:
            # The best step leaves no value without a partner.
            rows.append((sum(x in live[j + size] and x not in named for x in made), size, outs, chunk.now))
    for _, size, outs, after in sorted(rows, key=lambda r: r[:2]):
        yield "weave", size, outs, after
    # The last choice is an operation on a value that the old side has in its memory, for example one byte of a fill.
    for size, x in enumerate(plain, 1):
        outs = outputs(pairs, chunk, plain[:size])
        if any((w, b) == x for w, _, b in outs):
            yield "weave", size, outs, mem
            return


def implied(pairs, mem, old, live, needed):
    """[(width, old register, new register)]: more pairs with equal bits, for a step without an instruction. One of them is
    for an old register in `needed`. `live` has the new registers that something reads later."""
    if not mem.done:
        return []
    chunk, rows = Chunk(pairs, mem, old), {}
    for w, a in sorted(needed):
        rows.setdefault(w, []).append((a, chunk.first.weave(w, a)))
    return [(w, a, b) for w, b in sorted({(w, b) for w, _, b in pairs if (w, b) in live}) for a, f in rows.get(w, ())
            if (w, a, b) not in pairs and same(f, chunk.bits(w, b))]


def outputs(pairs, chunk, made):
    """[(width, old register, new register)] with equal bits."""
    mem, olds = chunk.first.mem, {}
    known = [*((w, v) for _, w, v, _ in mem.held), *(tuple(chunk.old(d)[:2]) for d in mem.defs),
             *((r[0], r[1]) for r in mem.bits), *((w, a) for w, a, _ in sorted(pairs))]
    for w, a in dict.fromkeys(known):
        olds.setdefault(w, []).append((a, chunk.first.weave(w, a)))
    return [(w, a, b) for w, b in dict.fromkeys(made) for a, f in olds.get(w, ()) if same(f, chunk.bits(w, b))]
