"""Propose facts about the PHIs of the old program (27A11 and 27A12). Untrusted search.

`Values` computes for each register which bits can be set (`may`), which bits are set (`ones`) and an unsigned interval
(`low` to `high`). It starts with no information about any path and goes round each loop until nothing changes, so a
fact at a loop header agrees with the entry and with each backedge. The result only selects what to prove:
region_facts.py writes one local statement for each edge into the block, and Lean decides it (region_joins.py).
"""
from collections import Counter
from typing import NamedTuple

import region_asserts
import region_joins
from region_program import LOCATIONS, is_site, target

# An interval grows at each round of a loop. After this number of rounds its end goes to the next power of two.
ROUNDS = 3
# How many definitions a condition is carried through: `i < 10` limits `j = i + 1`.
DEPTH = 3


class Range(NamedTuple):
    may: int
    ones: int
    low: int
    high: int


def full(w):
    return Range((1 << w) - 1, 0, 0, (1 << w) - 1)


def exact(n):
    return Range(n, n, n, n)


def join(a, b):
    if a is None or b is None:
        return a or b
    return Range(a.may | b.may, a.ones & b.ones, min(a.low, b.low), max(a.high, b.high))


def meet(a, b):
    """Both hold. A contradiction gives `a`: no fact is better than a wrong one."""
    x = Range(a.may & b.may, a.ones | b.ones, max(a.low, b.low), min(a.high, b.high))
    return tidy(x) if not x.ones & ~x.may and x.low <= x.high else a


def tidy(x):
    return Range(x.may & ((1 << x.high.bit_length()) - 1), x.ones, max(x.low, x.ones), min(x.high, x.may))


def bits(may, ones):
    return tidy(Range(may, ones, ones, may))


def interval(low, high):
    return tidy(Range((1 << high.bit_length()) - 1, 0, low, high))


def constant(x):
    return x.may if x.may == x.ones or x.low == x.high == x.may else None


def zeros(x, w):
    """The number of low bits that are always zero."""
    return (x.may & -x.may).bit_length() - 1 if x.may else w


def transfer(key, w, args, widths):
    """The range of one operation. An operation without a rule gives no information."""
    op, _, extra = key.partition("+")[0].partition(":")
    top, m = full(w), (1 << w) - 1
    a = args[0]
    b = args[1] if len(args) > 1 else None
    n = constant(b) if b else None
    if op == "G_AND":
        return tidy(Range(a.may & b.may, a.ones & b.ones, 0, min(a.high, b.high)))
    if op == "G_OR":
        return tidy(Range(a.may | b.may, a.ones | b.ones, max(a.low, b.low), m))
    if op == "G_XOR":
        return bits((a.may | b.may) & ~(a.ones & b.ones), a.ones & ~b.may | b.ones & ~a.may)
    if op == "G_ADD":
        low = min(zeros(a, w), zeros(b, w), w)
        aligned = bits(m >> low << low, 0)
        return meet(interval(a.low + b.low, a.high + b.high), aligned) if a.high + b.high <= m else aligned
    if op == "G_SUB" and a.low >= b.high:
        return interval(a.low - b.high, a.high - b.low)
    if op == "G_MUL" and a.high * b.high <= m:
        return interval(a.low * b.low, a.high * b.high)
    if op == "G_SHL" and n is not None and n < w:
        return bits(a.may << n & m, a.ones << n & m)
    if op == "G_LSHR" and n is not None and n < w or op == "G_ASHR" and n is not None and n < w and not a.may >> (w - 1):
        return tidy(Range(a.may >> n, a.ones >> n, a.low >> n, a.high >> n))
    if op == "G_LSHR":
        return interval(0, a.high)
    if op == "G_UDIV":
        return interval(0, a.high // n if n else a.high)
    if op == "G_UREM":
        return interval(0, min(a.high, max(b.high - 1, 0)))
    if op in ("G_UMIN", "G_UMAX"):
        pick = min if op == "G_UMIN" else max
        return tidy(Range(a.may | b.may, a.ones & b.ones, pick(a.low, b.low), pick(a.high, b.high)))
    if op == "G_SELECT":
        return tidy(join(args[1], args[2]))
    if op == "G_ZEXT" or op == "G_SEXT" and not a.may >> (widths[0] - 1):
        return a
    if op == "G_TRUNC":
        return a if a.high <= m else bits(a.may & m, a.ones & m)
    if op == "G_SEXT_INREG" and not a.may >> (int(extra) - 1) & 1:
        return bits(a.may & ((1 << int(extra)) - 1), a.ones & ((1 << int(extra)) - 1))
    if op in ("G_ASSERT_ZEXT", "G_ASSERT_ALIGN"):
        return meet(a, bits(region_asserts.mask(f"{op}:{extra}", w), 0))
    if op in ("G_CTPOP", "G_CTLZ", "G_CTTZ") and widths[0] <= m:
        return interval(0, widths[0])
    return top


INVERSE = dict(ult="uge", uge="ult", ugt="ule", ule="ugt", eq="ne", ne="eq")
MIRROR = dict(ult="ugt", ugt="ult", ule="uge", uge="ule", eq="eq", ne="ne")


def limit(pred, x, n, w):
    """`x` where `x pred n` holds for a constant `n`."""
    m = (1 << w) - 1
    if pred == "eq":
        return meet(x, exact(n))
    if pred == "ne":
        return meet(x, interval(1, m)) if n == 0 else x
    low, high = dict(ult=(0, n - 1), ule=(0, n), ugt=(n + 1, m), uge=(n, m))[pred]
    return meet(x, interval(low, high)) if 0 <= low <= high <= m else x


class Values:
    """The ranges of all registers of one program. `conditions(b)` gives the branch conditions that hold after block `b`."""

    def __init__(self, blocks, conditions):
        self.blocks, self.conditions = blocks, conditions
        self.range, self.sources, self.known = {}, {}, {}
        found = [inst for insts, _ in blocks for inst in insts]
        count = Counter(map(target, found))
        # A physical location has its entry value too, so one write does not give its value.
        self.definition = {inst[:2]: inst[2] for inst in found
                           if not is_site(inst) and count[inst[:2]] == 1 and inst[1] < LOCATIONS}
        for b, (_, term) in enumerate(blocks):
            for _, phis, given in region_joins.edges(term):
                known = [x[1:] for x in conditions(b)] + ([tuple(given[1:])] if given else [])
                for w, dst, atom in phis:
                    self.sources.setdefault((w, dst), []).append((atom, known))
        self.solve()

    def solve(self):
        rounds, changed = {}, True
        while changed:
            changed = False
            for r, sources in self.sources.items():
                before, now = self.range.get(r), self.range.get(r)
                for atom, known in sources:
                    now = join(now, self.value(atom, known, DEPTH))
                if now != before:
                    rounds[r] = rounds.get(r, 0) + 1
                    if rounds[r] > ROUNDS:
                        now = Range(now.may, now.ones, now.ones, (1 << now.high.bit_length()) - 1)
                    now = tidy(now)
                if now != before:
                    self.range[r], changed = now, True
                    self.known.clear()

    def value(self, atom, known, depth=0):
        """The range of an operand where the conditions `known` hold. None: no path reaches it yet.

        The conditions go through at most `depth` operations. Each level below them is in the table of `plain`, so the
        length of a chain of definitions does not limit this function.
        """
        if atom[0] == "in" and not known:
            return self.plain((atom[2], atom[1]))
        copies = {}
        while atom[0] == "in":
            w, r = atom[2], (atom[2], atom[1])
            expr = None if r in self.sources or r in copies else self.definition.get(r)
            copies[r] = None
            if expr is None:
                x = self.range.get(r) if r in self.sources else full(w)
                break
            if expr[0] == "op":
                x = self.applied(expr, w, [self.value(a, known if depth else (), max(depth - 1, 0)) for a in expr[3]])
                break
            atom = expr
        else:
            x = exact(int(atom[2], 16))
        for r in reversed(copies):
            if x is None:
                return None
            for c, taken in known:
                x = self.refine(x, r, c, taken)
        return x

    @staticmethod
    def applied(expr, w, args):
        return None if None in args else transfer(expr[1], w, args, [a[2] if a[0] == "in" else a[1] for a in expr[3]])

    def plain(self, r):
        """The range of a register without a condition. It has its own stack, because a function can have a long chain."""
        todo, open_ = [r], set()
        while todo:
            at = todo[-1]
            if at not in self.known:
                expr = None if at in self.sources else self.definition.get(at)
                args = [] if expr is None else expr[3] if expr[0] == "op" else [expr]
                below = [(a[2], a[1]) for a in args if a[0] == "in"]
                wait = [x for x in below if x not in self.known and x not in open_ and x != at]
                if wait:
                    open_.add(at)
                    todo += wait
                    continue
                if expr is None:
                    self.known[at] = self.range.get(at) if at in self.sources else full(at[0])
                else:
                    # A register that waits for this one is in a cycle without a PHI, so nothing is known about it.
                    rows = [exact(int(a[2], 16)) if a[0] == "lit" else self.known.get((a[2], a[1]), full(a[2])) for a in args]
                    self.known[at] = self.applied(expr, at[0], rows) if expr[0] == "op" else rows[0]
                open_.discard(at)
            todo.pop()
        return self.known[r]

    def refine(self, x, r, c, taken):
        """Use the condition register `c` if it compares `r` with a constant."""
        for one, pred, n in self.compared(c, taken):
            if one == r:
                x = limit(pred, x, n, r[0])
        return x

    def compared(self, c, taken):
        """The register, the predicate and the constant of a condition."""
        expr = self.definition.get((1, c))
        if expr is None or expr[0] != "op" or not expr[1].startswith("G_ICMP:"):
            return
        pred, (a, b) = expr[1][7:], expr[3]
        if pred in INVERSE:
            for one, other, p in ((a, b, pred), (b, a, MIRROR[pred])):
                n = self.literal(other)
                if one[0] == "in" and n is not None:
                    yield (one[2], one[1]), p if taken else INVERSE[p], n

    def contradiction(self, known):
        """At most three conditions that cannot hold together, because they leave no value for one register: one for each
        end of the interval and one for a hole. Without such a register the list is empty."""
        table = {}
        for c, taken in known:
            for r, pred, n in self.compared(c, taken):
                table.setdefault(r, []).append(((c, taken), pred, n))
        for r, rows in table.items():
            m = (1 << r[0]) - 1
            x = self.value(("in", r[1], r[0]), ()) or full(r[0])
            low, high, holes, left, right = x.low, x.high, {}, None, None
            for condition, pred, n in rows:
                if pred == "ne":
                    holes.setdefault(n, condition)
                    continue
                a, b = dict(ult=(0, n - 1), ule=(0, n), ugt=(n + 1, m), uge=(n, m), eq=(n, n))[pred]
                if a > low:
                    low, left = a, condition
                if b < high:
                    high, right = b, condition
            hole = low == high and low in holes
            if low > high or hole:
                return [x for x in dict.fromkeys((left, right, holes[low] if hole else None)) if x]
        return []

    def literal(self, atom):
        seen = set()
        while atom[0] == "in" and (atom[2], atom[1]) in self.definition and atom not in seen:
            seen.add(atom)
            expr = self.definition[atom[2], atom[1]]
            if expr[0] == "op":
                return None
            atom = expr
        return int(atom[2], 16) if atom[0] == "lit" else None

    def facts(self, r):
        """The value facts of a PHI, without those that follow from another one."""
        x, w = self.range.get(r), r[0]
        if x is None:
            return []
        mask = (1 << w) - 1
        rows = [("G_AND", x.may, x.may != mask), ("G_OR", x.ones, x.ones != 0),
                ("G_UMIN", x.high, x.high < x.may), ("G_UMAX", x.low, x.low > x.ones)]
        return [("value", w, r[1], op, f"{n:0{(w + 3) // 4}x}") for op, n, keep in rows if keep]

    def follows(self, atom, fact):
        """The fact holds for this operand without a branch condition."""
        x, n = self.value(atom, ()), int(fact[4], 16)
        return x is not None and dict(G_AND=not x.may & ~n, G_OR=not n & ~x.ones, G_UMIN=x.high <= n,
                                      G_UMAX=x.low >= n)[fact[3]]
