"""Known bits of loads, for the proof search of region_memory_search.py. Untrusted.

A fact is (root, bits), as `GMIR.Fact` in GMIR/LoadFacts.lean. The root is None or a register (width, number). A bit is
"0", "1", "?" or the number of a bit of the root. Each function computes what the Lean function of the same name
computes. The proof document states the facts, and the kernel computes them again. A wrong fact here is rejected.

`known`, `narrow` and `choose` propose the steps of the rules in GMIR/MemoryLoad.lean.
"""
from region_program import LOCATIONS

# The largest number of new instructions in one step.
CHUNK = 6
ANSWERS = {
    # The order is the order of `rangeAnswer`: (a is below b, b is not above a) and so on.
    "ult": lambda la, ha, lb, hb: True if ha < lb else False if hb <= la else None,
    "ugt": lambda la, ha, lb, hb: True if hb < la else False if ha <= lb else None,
    "ule": lambda la, ha, lb, hb: True if ha <= lb else False if hb < la else None,
    "uge": lambda la, ha, lb, hb: True if hb <= la else False if ha < lb else None,
    "eq": lambda la, ha, lb, hb: False if ha < lb or hb < la else None,
    "ne": lambda la, ha, lb, hb: True if ha < lb or hb < la else None}
PICKS = {
    "G_UMIN": lambda la, ha, lb, hb: True if ha <= lb else False if hb <= la else None,
    "G_UMAX": lambda la, ha, lb, hb: True if hb <= la else False if ha <= lb else None}


def itself(w, q):
    """`Fact.self`."""
    return (w, q), tuple(range(w))


def low(bits):
    return sum(1 << i for i, b in enumerate(bits) if b == "1")


def high(bits):
    return sum(1 << i for i, b in enumerate(bits) if b != "0")


def number(fact):
    return low(fact[1]) if fact[0] is None and low(fact[1]) == high(fact[1]) else None


def bit_and(a, b):
    if "0" in (a, b):
        return "0"
    if a == "1" or b == "1":
        return b if a == "1" else a
    return a if a == b else "?"


def bit_or(a, b):
    if "1" in (a, b):
        return "1"
    if a == "0" or b == "0":
        return b if a == "0" else a
    return a if a == b else "?"


def bit_xor(a, b):
    if a == "0" or b == "0":
        return b if a == "0" else a
    return "0" if a == b != "?" else "?"


BITS = {"G_AND": bit_and, "G_OR": bit_or, "G_XOR": bit_xor}


def atom_fact(atom, look):
    if atom[0] == "in":
        return look(atom[2], atom[1])
    value = int(atom[2], 16)
    return None, tuple(str(value >> i & 1) for i in range(atom[1]))


def expression(inst, look):
    """`Expr.fact` of a deterministic instruction, or None."""
    w, _, e = inst
    if e[0] != "op":
        return atom_fact(e, look)
    key, args = e[1], [atom_fact(a, look) for a in e[3]]
    if None in args or "+" in key:
        return None
    root, bits = args[0]
    if key in ("G_ZEXT", "G_TRUNC", "G_SEXT"):
        fill = bits[-1] if key == "G_SEXT" else "0"
        return root, tuple(bits[i] if i < len(bits) else fill for i in range(w))
    if key.startswith("G_SEXT_INREG:"):
        k = int(key[13:])
        return root, tuple(bits[min(i, k - 1)] for i in range(w))
    if len(args) != 2:
        return None
    other, more = args[1]
    if key in ("G_SHL", "G_LSHR", "G_ASHR"):
        k = number(args[1])
        if k is None or k >= w:
            return None
        if key == "G_SHL":
            return root, ("0",) * k + bits[:w - k]
        return root, bits[k:] + (bits[-1] if key == "G_ASHR" else "0",) * k
    if None not in (root, other) and root != other:
        return None
    root = root or other
    if key in BITS:
        return root, tuple(map(BITS[key], bits, more))
    ends = low(bits), high(bits), low(more), high(more)
    if key in PICKS and (one := PICKS[key](*ends)) is not None:
        return root, bits if one else more
    if key.startswith("G_ICMP:") and (answer := ANSWERS.get(key[7:], lambda *_: None)(*ends)) is not None:
        return root, (str(int(answer)),)
    return None


def fact(inst, look):
    """`ChoiceInst.fact`."""
    if inst[0] == "anyext":
        _, v, w, _, a = inst
        found = look(v, a)
        return found and (found[0], tuple(found[1][i] if i < v else "?" for i in range(w)))
    return expression(inst, look) if type(inst[0]) is int else None


def row_fact(rows, w, q):
    return next((f for v, p, f in rows if (v, p) == (w, q)), None) or itself(w, q)


def row(inst, rows, target):
    """The new rows of `MemRel.after`."""
    found = fact(inst, lambda w, q: row_fact(rows, w, q))
    return [(*target, found)] if found and found[0] != target else []


def related_facts(pairs, rows, root):
    """The facts of the new registers that stand for an old one."""
    def look(w, y):
        for v, x, z in pairs:
            if (v, z) == (w, y):
                found = row_fact(rows, w, x)
                if found[0] in (None, root):
                    return found
        return None
    return look


def after(insts, look):
    """`factsAfter`."""
    for inst in insts:
        look = write(look, target(inst), fact(inst, look))
    return look


def write(look, x, found):
    return lambda w, q: found if (w, q) == x else look(w, q)


def target(inst):
    return (inst[2], inst[3]) if inst[0] == "anyext" else (inst[0], inst[1])


def same(f, g, n):
    """`Fact.same`."""
    return g is not None and g[0] in (None, f[0]) and all(
        a == b != "?" and (type(a) is str or g[0] == f[0]) for a, b in zip(f[1][:n], g[1][:n]))


def chunk(news, j, traps):
    """The next new instructions that have a fact rule or no trap: calculations and extensions without a rule."""
    out = []
    for inst in news[j:j + CHUNK]:
        if inst[0] != "anyext" and (type(inst[0]) is str or inst[1] >= LOCATIONS or traps(inst)):
            break
        out.append(inst)
    return out


class Looks:
    """The facts of the new registers for each root. `first` gives the look before the instructions for a root."""

    def __init__(self, insts, first):
        self.insts, self.first, self.made = insts, first, {}

    def __call__(self, root):
        if root not in self.made:
            self.made[root] = after(self.insts, self.first(root))
        return self.made[root]


def outputs(rows, looks, targets):
    """[(width, old register, new register)] with equal known bits. An old register without a row is a root of a row."""
    out = []
    roots = {f[0]: itself(*f[0]) for _, _, f in rows if f[0]}
    known = [*rows, *((*r, f) for r, f in roots.items() if not any((w, q) == r for w, q, _ in rows))]
    for w, y in dict.fromkeys(targets):
        own = [] if (g := looks(None)(w, y)) is None or g[0] is None else [(*g[0], itself(*g[0]))]
        out += [(w, a, y) for v, a, f in [*known, *own] if v == w and same(f, looks(f[0])(w, y), w)]
    return list(dict.fromkeys(out))


def with_roots(pairs, rows):
    """The rows, and the old registers of the pairs as their own roots. A loaded register has no row."""
    named = {(w, q) for w, q, _ in rows}
    return [*rows, *((w, x, itself(w, x)) for w, x in dict.fromkeys((w, x) for w, x, _ in pairs) if (w, x) not in named)]


def implied(pairs, mem, live, needed):
    """Outputs of `known` without a new instruction: an old register that is still needed has the bits of a related one."""
    partners = {(w, a) for w, a, _ in pairs}
    rows = [r for r in mem.bits if (r[0], r[1]) in needed and (r[0], r[1]) not in partners]
    if not rows:
        return []
    looks = Looks([], lambda root: related_facts(pairs, mem.bits, root))
    return [o for o in outputs(rows, looks, [(w, y) for w, _, y in pairs if (w, y) in live]) if (o[0], o[1]) in needed
            and (o[0], o[1]) not in partners]


def known(pairs, mem, insts):
    """Yield (number of new instructions, outputs) for the rule `known`."""
    rows = with_roots(pairs, mem.bits)
    for size in range(1, len(insts) + 1):
        part = insts[:size]
        outs = outputs(rows, Looks(part, lambda root: related_facts(pairs, mem.bits, root)), map(target, part))
        if any((o[0], o[2]) == target(part[-1]) for o in outs):
            yield size, outs


def narrow(pairs, mem, value, access, insts):
    """Yield (number of new instructions after the access, outputs) for the rule `narrow`. `value` is the wide old register."""
    rows, wide, own = with_roots(pairs, mem.bits), row_fact(mem.bits, *value), (access["w"], access["reg"])
    rows += [r for r in [(*value, wide)] if r not in rows]

    def first(root):
        bits = wide[1][-own[0]:] if mem.big else wide[1][:own[0]]
        found = (wide[0], bits) if wide[0] in (None, root) else None
        return write(related_facts(pairs, mem.bits, root), own, found)
    for size in range(len(insts) + 1):
        part = insts[:size]
        outs = outputs(rows, Looks(part, first), [own, *map(target, part)])
        if any((o[0], o[2]) == (target(part[-1]) if part else own) for o in outs):
            yield size, outs


def choose(pairs, mem, site, insts, live):
    """Yield (number of new instructions, new register, its row, outputs) for the rule `choose`."""
    _, v, w, d, a = site
    base = row_fact(mem.bits, v, a)
    rows = with_roots(pairs, mem.bits)
    for size in range(len(insts) + 1):
        part = insts[:size]
        looks = Looks(part, lambda root: related_facts(pairs, mem.bits, root))
        for x, b in dict.fromkeys(map(target, part) if part else ((x, y) for x, _, y in pairs if (x, y) in live)):
            found = looks(base[0])(x, b) if x == w else None
            if same(base, found, v):
                outs = [o for o in outputs(rows, looks, map(target, part)) if (o[0], o[1]) != (w, d)] if part else []
                yield size, b, [(w, d, found)] if found[0] == base[0] != (w, d) else [], outs
