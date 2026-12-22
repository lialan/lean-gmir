"""Propose the termination certificate of the old function. This module is not trusted.

`total_on_admissible_inputs` needs a proof that the old function returns on each
admissible input. The proposal gives one `TermFacts` record for each block: the
registers that hold a defined value, known literals, registers that are not zero,
and a rank `(stage, counter, pos)` that decreases on each edge. The Lean function
`Program.countdownOK` decides the proposal. A wrong proposal fails there.
"""
from region_partial import is_field
from region_program import BINARY, COUNT, DIVISIONS, RESULTS, SATURATE, UNMERGE, Unsupported, can_trap


# `Expr.defd` accepts these operations: defined operands give a defined result.
DEFINED = {*BINARY, *(k for k in COUNT if not k.endswith("_ZERO_POISON")), *SATURATE, "G_ABS", "G_BITREVERSE", "G_BSWAP",
           "G_MERGE_VALUES", "G_SBFX", "G_SCMP", "G_SELECT", "G_SEXT", "G_TRUNC", "G_UBFX", "G_UCMP", "G_ZEXT"}
PREFIXES = ("G_ICMP:", "G_EXTRACT:", "G_INSERT:", "G_SEXT_INREG:")


def total(key):
    """Defined operands give a defined result. A flag, a shift and a division can give poison or trap."""
    name, _, slot = key.partition("#")
    if slot:
        return name == UNMERGE or name in RESULTS and name not in DIVISIONS
    return name in DEFINED or name.startswith(PREFIXES)


class NoRank(Exception):
    """No proposal. The message starts with `missing-rank`."""


def fail(detail):
    raise NoRank("missing-rank: " + detail)


class Facts:
    """Facts at the entry of one block. `consts` maps a register to a number."""

    def __init__(self, defs, consts, nz):
        self.defs, self.consts, self.nz = set(defs), dict(consts), set(nz)

    def meet(self, other):
        consts = {k: v for k, v in self.consts.items() if other.consts.get(k) == v}
        return Facts(self.defs & other.defs, consts, self.nz & other.nz)

    def same(self, other):
        return (self.defs, self.consts, self.nz) == (other.defs, other.consts, other.nz)


# An abstract value is (kind, payload, defined):
#   ("in", j)      the entry value of register j of the same width
#   ("lit", n)     a literal
#   ("dec", j)     the entry value of register j minus one
#   ("guard", (ne, w, j))  `j != 0` or `j == 0` on a register of width w
#   ("other", None)
def run(insts, facts):
    """The registers that the block changes, as abstract values."""
    env = {}
    known = facts.defs | facts.nz

    def read(atom):
        if atom[0] == "lit":
            return ("lit", int(atom[2], 16), True)
        key = (atom[2], atom[1])
        if key in env:
            return env[key]
        if key in facts.consts:
            return ("lit", facts.consts[key], True)
        return ("in", atom[1], key in known)

    for w, dst, expr in insts:
        if expr[0] != "op":
            env[(w, dst)] = read(expr)
            continue
        _, key, _, args = expr
        if can_trap((w, dst, expr)):
            fail("the old side can trap")
        values = [read(a) for a in args]
        if total(key) and not is_field(expr):  # `Expr.defd` does not accept `field`.
            defined = all(v[2] for v in values)
            a, b = values if len(values) == 2 else (("other", None), ("other", None))
            if key == "G_SUB" and a[0] == "in" and b[:2] == ("lit", 1) or \
                    key == "G_ADD" and a[0] == "in" and b[:2] == ("lit", (1 << w) - 1):
                env[(w, dst)] = ("dec", a[1], defined)
            elif key in ("G_ICMP:ne", "G_ICMP:eq") and a[0] == "in" and b[:2] == ("lit", 0):
                env[(w, dst)] = ("guard", (key == "G_ICMP:ne", args[0][2], a[1]), defined)
            else:
                env[(w, dst)] = ("other", None, defined)
        else:
            env[(w, dst)] = ("other", None, False)
    return env, read


def edges_of(term):
    """(target, phis, taken-when-nonzero) for each edge. The last item is None for `br`."""
    if term[0] == "br":
        return [(term[1], term[2], None)]
    if term[0] == "brcond":
        return [(term[2], term[3], True), (term[4], term[5], False)]
    return []


def after(block, facts):
    """For each edge: the target, the facts that hold after it, and the changed registers."""
    insts, term = block
    env, read = run(insts, facts)
    out = []
    for target, phis, when in edges_of(term):
        path = None
        if when is not None:
            cond = read(("in", term[1], 1))
            if not cond[2]:
                fail("a branch condition may be poison")
            if cond[0] == "guard" and cond[1][0] == when:
                path = (cond[1][1], cond[1][2])
        tau = dict(env)
        tau.update({(w, dst): read(atom) for w, dst, atom in phis})
        nz = facts.nz | ({path} if path else set())
        defs, consts, zero = facts.defs | facts.nz, dict(facts.consts), set(nz)
        for key, value in tau.items():
            defs.discard(key)
            consts.pop(key, None)
            zero.discard(key)
            if value[2]:
                defs.add(key)
            if value[0] == "lit":
                consts[key] = value[1]
            if value[0] == "in" and (key[0], value[1]) in nz:
                zero.add(key)
        out.append((target, Facts(defs, consts, zero), tau, path))
    return out


def live_in(blocks):
    """Registers that a block or a later block reads."""
    def atoms(expr):
        return [expr] if expr[0] != "op" else expr[3]
    use, kill = [], []
    for insts, term in blocks:
        u, k = set(), set()
        for w, dst, expr in insts:
            u |= {(a[2], a[1]) for a in atoms(expr) if a[0] == "in"} - k
            k.add((w, dst))
        if term[0] == "brcond":
            u |= {(1, term[1])} - k
        for _, phis, _ in edges_of(term):
            u |= {(a[2], a[1]) for _, _, a in phis if a[0] == "in"} - k
        if term[0] == "ret":
            u |= set(term[2]) - k
        use.append(u)
        kill.append(k)
    live = [set(u) for u in use]
    changed = True
    while changed:
        changed = False
        for b in reversed(range(len(blocks))):
            for target, phis, _ in edges_of(blocks[b][1]):
                more = (live[target] - {(w, dst) for w, dst, _ in phis}) - kill[b]
                if not more <= live[b]:
                    live[b] |= more
                    changed = True
    return live


def components(count, succ):
    """Strongly connected components, sources first."""
    order, seen = [], [False] * count
    for root in range(count):
        if seen[root]:
            continue
        seen[root] = True
        stack = [(root, iter(succ[root]))]
        while stack:
            node, rest = stack[-1]
            for nxt in rest:
                if not seen[nxt]:
                    seen[nxt] = True
                    stack.append((nxt, iter(succ[nxt])))
                    break
            else:
                order.append(node)
                stack.pop()
    pred = [[] for _ in range(count)]
    for a in range(count):
        for b in succ[a]:
            pred[b].append(a)
    owner, groups = [None] * count, []
    for root in reversed(order):
        if owner[root] is not None:
            continue
        owner[root], group, stack = len(groups), [], [root]
        while stack:
            node = stack.pop()
            group.append(node)
            for nxt in pred[node]:
                if owner[nxt] is None:
                    owner[nxt] = len(groups)
                    stack.append(nxt)
        groups.append(group)
    return owner, groups


def certificate(program, inputs):
    """The `termination` part of a composition. `inputs` lists the admissible (width, id) pairs."""
    blocks = program.blocks
    count = len(blocks)
    facts = [None] * count
    facts[0] = Facts(inputs, {}, ())
    flows = [None] * count
    for _ in range(4 * count + 8):
        changed = False
        for b in range(count):
            if facts[b] is None:
                continue
            flows[b] = after(blocks[b], facts[b])
            for target, got, _, _ in flows[b]:
                if target == 0:
                    fail("an edge enters the entry block")
                new = got if facts[target] is None else facts[target].meet(got)
                if facts[target] is None or not new.same(facts[target]):
                    facts[target], changed = new, True
        if not changed:
            break
    else:
        fail("the facts do not settle")
    if any(f is None for f in facts):
        fail("a block is not reachable")
    succ = [[t for t, _, _, _ in flows[b]] for b in range(count)]
    owner, groups = components(count, succ)
    rows = [dict(stage=len(groups) - 1 - owner[b], pos=0, ctr=None) for b in range(count)]
    for group in groups:
        inside = [(b, t, tau, path) for b in group for t, _, tau, path in flows[b] if owner[t] == owner[b]]
        if not inside:
            continue
        found = None
        for key in sorted({k for _, _, tau, _ in inside for k, v in tau.items() if v[0] == "dec" and v[1] == k[1]}):
            keep, ok = {b: [] for b in group}, True
            for b, t, tau, path in inside:
                value = tau.get(key, ("in", key[1], True))
                if value[0] == "in" and value[1] == key[1]:
                    keep[b].append(t)
                elif not (value[0] == "dec" and value[1] == key[1] and (key in facts[b].nz or path == key)):
                    ok = False
                    break
            pos = ok and heights(keep)
            if pos:
                found = (key, pos)
                break
        if found is None:
            fail("no counter decreases around the loop of block " + str(min(group)))
        for b in group:
            rows[b].update(pos=found[1][b], ctr=list(found[0]))
    live = live_in(blocks)
    for b in range(count):
        # The entry facts must follow from the admissible inputs alone.
        keep = (lambda k: True) if b == 0 else (lambda k, b=b: k in live[b] or [*k] == rows[b]["ctr"])
        f = facts[b]
        rows[b].update(defs=sorted([*k] for k in f.defs - f.nz if keep(k)),
                       consts=sorted([*k, v] for k, v in f.consts.items() if keep(k)),
                       nz=sorted([*k] for k in f.nz if keep(k)))
    return dict(inputs=sorted([*k] for k in inputs), facts=rows)


def heights(keep):
    """The longest path from each node, or None if `keep` has a cycle."""
    height, state = {}, {}
    for root in keep:
        if root in height:
            continue
        stack = [(root, iter(keep[root]))]
        state[root] = 1
        while stack:
            node, rest = stack[-1]
            for nxt in rest:
                if state.get(nxt) == 1:
                    return None
                if nxt not in state:
                    state[nxt] = 1
                    stack.append((nxt, iter(keep[nxt])))
                    break
            else:
                height[node] = 1 + max((height[n] for n in keep[node]), default=-1)
                state[node] = 2
                stack.pop()
    return height


__all__ = ["NoRank", "Unsupported", "certificate"]
