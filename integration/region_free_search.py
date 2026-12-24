"""Steps for values that the old side leaves free, for region_memory_search.py. Untrusted.

A poison value of the old side stands for each new value (`dead`), its bytes in the memory are no difference (`faded`), and the
old side selects the high bits of an extension without a rule (`fills`). A copy whose ranges always overlap ends the block
(`overlaps`). Each function proposes a step of GMIR/MemoryChoice.lean or GMIR/MemoryOverlap.lean and computes what the Lean
function of the same name computes. The kernel computes the conditions again.
"""
import region_alias_search as alias
import region_bulk_search as bulk
import region_load_search as loads
import region_weave_search as weaves
from region_alias_search import resolve
from region_choice import is_site
from region_core.exec import POISON
from region_plan import constant_result
from traps import DIVISIONS

# The number of steps from a value to the reason that it is poison.
DEPTH = 6
# `Expr.dead`: with one of these, a poison operand gives a poison result. A selection reads only its condition here.
STRICT = {"G_ADD", "G_SUB", "G_MUL", "G_AND", "G_OR", "G_XOR", "G_SHL", "G_LSHR", "G_ASHR", "G_ZEXT", "G_SEXT", "G_TRUNC"}


def inputs(inst):
    """The operands that make the result poison."""
    e = inst[2]
    if e[0] != "op":
        return [e] if e[0] == "in" else []
    if e[1] == "G_SELECT":
        args = e[3][:1]
    elif e[1] in STRICT or e[1].startswith(("G_ICMP:", "G_SEXT_INREG:")):
        args = e[3]
    else:
        return []
    return [a for a in args if a[0] == "in"]


def broken(mem, inst):
    """`Expr.over` or `Inst.broken`: known constants give poison."""
    e = inst[2]
    if e[0] != "op" or e[1].partition("+")[0] in DIVISIONS:
        return False
    if e[1] in ("G_SHL", "G_LSHR", "G_ASHR") and e[3][1][0] == "in":
        _, k, v = e[3][1]
        root, c = resolve(mem.facts, v, k)
        if root is None and c % 2 ** v >= inst[0]:
            return True
    known = {(a[2], a[1]): resolve(mem.facts, a[2], a[1]) for a in e[3] if a[0] == "in"}
    return all(p is None for p, _ in known.values()) and constant_result(
        inst, {x: k % 2 ** x[0] for x, (_, k) in known.items()}) == POISON


def poisons(mem, old):
    """The old registers that are poison by at most `DEPTH` steps of `MemRel.dead`. Most states have none."""
    found = getattr(mem, "poisons", None)
    if found is None:
        defs = [i for i in map(old, mem.defs) if not is_site(i)]
        found = mem.poisons = {tuple(i[:2]) for i in defs if broken(mem, i)}
        origins, size = weaves.Origins(mem, old), 0
        for _ in range(DEPTH - 1):
            if len(found) == size:
                break
            size, last = len(found), set(found)
            found |= {(w, q) for w, q, *_ in mem.facts if (root := resolve(mem.facts, w, q)[0]) != q and (w, root) in last}
            found |= {tuple(i[:2]) for i in defs if any((a[2], a[1]) in last for a in inputs(i))}
            found |= {(w, v) for span, w, v, _ in mem.held if (w, v) not in last and alias.ready(mem, old, span, 1) and any(
                (p := origins.part(span, i)) and p[:2] in last for i in range(span[3]))}
    return found


def dead(mem, old, w, q):
    """`MemRel.dead`."""
    return (w, q) in poisons(mem, old)


def visible(inst):
    """The register that an instruction moves to another place: the value of a store, or the source of a copy."""
    if inst[0] == "access":
        return (inst[1]["w"], inst[1]["reg"]) if inst[1]["kind"] == "store" else None
    return (inst[0], inst[2][1]) if not is_site(inst) and inst[2][0] == "in" else None


def wanted(mem, old, a, c, related):
    """(width, old, new) for a poison value of the old side that must stand for the new one, so that `a` and `c` are a pair."""
    x, y = visible(a), visible(c)
    if not x or not y or x[0] != y[0] or (a[0] == "access") != (c[0] == "access") or related(*x, y[1]):
        return None
    return (*x, y[1]) if dead(mem, old, *x) else None


def entering(mem, old, edges, related):
    """The same for the values that enter the next blocks: a list of (width, old, new)."""
    outs = {(x[0], x[2][1], y[2][1]): None for _, xs, ys, _ in edges for x in xs for y in ys
            if x[0] == y[0] and x[2][0] == y[2][0] == "in" and not related(x[0], x[2][1], y[2][1])}
    return [o for o in outs if dead(mem, old, *o[:2])]


def faded(mem, old):
    """A dirty range that has only bytes of poison values, or None."""
    origins = weaves.Origins(mem, old)
    for span in mem.dirty:
        if span[3] and origins.whole(span) and all(
                (p := origins.part(span, i)) and dead(mem, old, p[0], p[1]) for i in range(span[3])):
            return span
    return None


def fills(mem, site):
    """Yield (high bit, rows) for the extension `site`. The high bit is "0", "1" or the number of the sign in the root."""
    _, v, w, d, a = site
    root, bits = loads.row_fact(mem.bits, v, a)
    # All applicable constructors of Bit.free. These are symbolic Fact.filled
    # derivations, with the free premise checked again by MemorySim.fill.
    sign = bits[v - 1]
    constructors = [str(bit) for bit in range(2)]
    if isinstance(sign, int):
        constructors.append(sign)
    for high in constructors:
        yield high, [] if root == (w, d) else [(w, d, (root, bits[:v] + (high,) * (w - v)))]


def overlaps(mem, old, inst):
    """The test of a copy whose ranges have a part in common for each address (`CopyTest.near`), or None."""
    division = None if inst[0] == "access" or is_site(inst) else bulk.tested(inst)
    x = division and bulk.copy_test(mem, old, division[2])
    if not x:
        return None
    w, n, top = x["w"], x["n"], 2 ** x["w"]
    (p, i), (q, j) = resolve(mem.facts, w, x["d"]), resolve(mem.facts, w, x["s"])
    gap = (i - j) % top
    good = p == q and resolve(mem.facts, w, x["m"]) == (None, top - 2 * n + 1) and 0 < n and 2 * n <= top
    return x if good and gap and not n <= gap <= top - n else None
