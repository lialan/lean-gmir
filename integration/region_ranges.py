"""The certificate of GMIR/InRange.lean: bounds that keep each operation with a range in it (Phase 2.7, B2 and B3).

LLVM gives a bit field and a fixed-point operation without saturation a result on a range of operands only.
A function proof needs evidence that no execution of either side leaves this range. `certificate` finds it: the
registers that count, and for each block the bounds and comparisons that hold at its entry.

The analysis is a search. It has the formulas of GMIR/Interval.lean, and the kernel computes them again
(`ChoiceProgram.rangesOK`). A different answer here can only lose a proof. The result depends on the program
only, so generation and strict replay write the same text.

A span is `(ulo, uhi, slo, shi)`: the limits of the unsigned and of the signed integer of a register.
"""
from collections import deque

import fixed_point
from region_instructions import is_site

FIELDS = ("G_UBFX", "G_SBFX")
TRUTH = "TRUTH"         # A truth value of more than one bit (integration/families/truths.py).
WIDEN = 3       # A bound that still changes after this number of visits of a loop header becomes the limit of its type.
OPPOSITE = dict(eq="ne", ne="eq", slt="sge", sge="slt", sgt="sle", sle="sgt", ult="uge", uge="ult", ugt="ule", ule="ugt")


def full(w):
    half = 1 << (w - 1)
    return 0, (1 << w) - 1, -half, half - 1


def meet(p, q):
    return max(p[0], q[0]), min(p[1], q[1]), max(p[2], q[2]), min(p[3], q[3])


def hull(p, q):
    return min(p[0], q[0]), max(p[1], q[1]), min(p[2], q[2]), max(p[3], q[3])


def of_unsigned(w, lo, hi):
    lo, hi, (_, _, slo, shi) = max(lo, 0), min(hi, (1 << w) - 1), full(w)
    if 2 * hi < 1 << w:
        return lo, hi, lo, hi
    if 1 << w <= 2 * lo:
        return lo, hi, lo - (1 << w), hi - (1 << w)
    return lo, hi, slo, shi


def of_signed(w, lo, hi):
    ulo, uhi, slo, shi = full(w)
    lo, hi = max(lo, slo), min(hi, shi)
    if lo >= 0:
        return lo, hi, lo, hi
    if hi < 0:
        return lo + (1 << w), hi + (1 << w), lo, hi
    return ulo, uhi, lo, hi


def amount(w, q):
    return min(max(q[1], 0), w - 1)


def add(w, p, q, minus=False):
    _, hi, slo, shi = full(w)
    if minus:
        unsigned = of_unsigned(w, p[0] - q[1], p[1] - q[0]) if q[1] <= p[0] else full(w)
        q = (0, 0, -q[3], -q[2])
    else:
        unsigned = of_unsigned(w, p[0] + q[0], p[1] + q[1]) if p[1] + q[1] <= hi else full(w)
    signed = of_signed(w, p[2] + q[2], p[3] + q[3]) if slo <= p[2] + q[2] and p[3] + q[3] <= shi else full(w)
    return meet(unsigned, signed)


def shift_left(w, p, q):
    top = p[1] << amount(w, q)
    return of_unsigned(w, 0, top) if 0 <= top < 1 << w else full(w)


def shift_right(w, p, q):
    return of_unsigned(w, p[0] >> amount(w, q), p[1] >> min(max(q[0], 0), w))


def shift_signed(w, p, q):
    n = min(max(q[0], 0), w)
    return of_signed(w, p[2] >> n if p[2] < 0 else 0, -1 if p[3] < 0 else p[3] >> n)


def filled(n):
    return (1 << max(n, 1).bit_length()) - 1


def narrow(w, p):
    return of_unsigned(w, p[0], p[1]) if p[1] < 1 << w else full(w)


# `Expr.span` for each operation that has a rule. The arguments are the result width and the spans of the operands.
RULES = {
    "G_AND": lambda w, p, q: of_unsigned(w, 0, min(p[1], q[1])),
    "G_OR": lambda w, p, q: of_unsigned(w, max(p[0], q[0]), filled(max(p[1], q[1]))),
    "G_XOR": lambda w, p, q: of_unsigned(w, 0, filled(max(p[1], q[1]))),
    "G_UMIN": lambda w, p, q: of_unsigned(w, min(p[0], q[0]), min(p[1], q[1])),
    "G_UMAX": lambda w, p, q: of_unsigned(w, max(p[0], q[0]), max(p[1], q[1])),
    "G_SMIN": lambda w, p, q: of_signed(w, min(p[2], q[2]), min(p[3], q[3])),
    "G_SMAX": lambda w, p, q: of_signed(w, max(p[2], q[2]), max(p[3], q[3])),
    "G_ADD": add,
    "G_SUB": lambda w, p, q: add(w, p, q, minus=True),
    "G_MUL": lambda w, p, q: of_unsigned(w, 0, p[1] * q[1]) if 0 <= p[1] and p[1] * q[1] < 1 << w else full(w),
    "G_SHL": shift_left,
    "G_LSHR": shift_right,
    "G_ASHR": shift_signed,
    "G_ZEXT": narrow,
    "G_TRUNC": narrow,
    "G_SEXT": lambda w, p: of_signed(w, p[2], p[3]),
    "G_SELECT": lambda w, c, p, q: hull(p, q),
    "G_UDIV": lambda w, p, q: of_unsigned(w, 0, p[1]),
    "G_UREM": lambda w, p, q: of_unsigned(w, 0, min(p[1], q[1] - 1) if q[0] > 0 else p[1]),
    "G_UBFX": lambda w, p, o, k: of_unsigned(w, 0, (1 << min(max(k[1], 0), w)) - 1),
}


def parts(key):
    """The opcode, its immediate and the result slot of a program key."""
    name, _, slot = key.partition("#")
    op, _, extra = name.split("+")[0].partition(":")
    return op, extra, slot


def ranged(expr):
    """The key says that LLVM gives the operation a result on a range of operands only."""
    if expr[0] != "op":
        return None
    if parts(expr[1])[0] in FIELDS:
        return "field"
    if expr[1] == TRUTH:
        return "truth"
    form = fixed_point.parse(expr[1])
    return "fix" if form and not form[2] else None


class Facts:
    """The spans of some registers `(w, number)`, and the comparisons `(condition, predicate, w, a, b)`."""

    def __init__(self, spans=(), tests=()):
        self.spans, self.tests = dict(spans), set(tests)

    def look(self, atom):
        if atom[0] == "lit":
            n = int(atom[2], 16)
            signed = n - (1 << atom[1]) if n >> (atom[1] - 1) else n
            return n, n, signed, signed
        return self.spans.get((atom[2], atom[1]), full(atom[2]))

    def span(self, w, expr):
        if expr[0] != "op":
            return self.look(expr)
        op, extra, slot = parts(expr[1])
        if op == "G_SEXT_INREG":
            n = int(extra)
            return of_signed(w, *full(n)[2:]) if n <= w else full(w)
        if op == "G_UDIVREM":
            op = "G_UREM" if slot == "1" else "G_UDIV"
        rule = RULES.get(op)
        return rule(w, *map(self.look, expr[3])) if rule else full(w)

    def drop(self, written):
        self.spans = {k: v for k, v in self.spans.items() if k not in written}
        self.tests = {t for t in self.tests if not {(1, t[0]), (t[2], t[3]), (t[2], t[4])} & written}

    def after(self, tracked, inst, target):
        """`ChoiceInst.after`."""
        fresh = test = None
        if not is_site(inst) and target in tracked:
            w, dst, expr = inst
            fresh = self.span(w, expr)
            # `Expr.testOf` reads a comparison without a flag.
            if expr[0] == "op" and parts(expr[1])[0] == "G_ICMP" and "+" not in expr[1] and all(a[0] == "in" for a in expr[3]):
                (_, a, n), (_, b, _) = expr[3]
                if (n, a) != target and (n, b) != target:
                    test = dst, parts(expr[1])[1], n, a, b
        self.drop({target})
        if fresh:
            self.spans[target] = fresh
        if test:
            self.tests.add(test)

    def assume(self, condition, value):
        """The facts where the condition of a branch has the value. `cut` is `Pred.cut`."""
        out = Facts(self.spans, self.tests)
        for c, pred, w, a, b in sorted(self.tests):
            if c == condition:
                p, q = out.look(("in", a, w)), out.look(("in", b, w))
                p, q = cut(pred if value else OPPOSITE[pred], w, p, q)
                out.spans[w, a] = p
                out.spans[w, b] = q
        return out

    def carried(self, phis, tracked):
        """The facts after the PHIs of an edge."""
        spans = {(w, dst): self.span(w, expr) for w, dst, expr in phis if (w, dst) in tracked}
        out = Facts(self.spans, self.tests)
        out.drop({(w, dst) for w, dst, _ in phis})
        out.spans.update(spans)
        out.spans = {k: v for k, v in out.spans.items() if v != full(k[0])}
        return out


def cut(pred, w, a, b):
    if pred == "eq":
        return meet(a, b), meet(a, b)
    if pred == "ne":
        point = b[0] == b[1]
        return meet(a, of_unsigned(w, a[0] + (point and a[0] == b[0]), a[1] - (point and a[1] == b[0]))), b
    of, (alo, ahi), (blo, bhi) = (of_signed, a[2:], b[2:]) if pred[0] == "s" else (of_unsigned, a[:2], b[:2])
    strict = pred[2] == "t"
    if pred[1] == "l":
        return meet(a, of(w, alo, bhi - strict)), meet(b, of(w, alo + strict, bhi))
    return meet(a, of(w, blo + strict, ahi)), meet(b, of(w, blo, ahi - strict))


def fits(form, w, x, y):
    """`FixOp.fitsBoth`: the floor and the ceiling of the exact result fit."""
    signed, div, _, scale, _ = form
    n, d = (x << scale, y) if div else (x * y, 1 << scale)
    low, high = full(w)[2:] if signed else full(w)[:2]
    return low <= n // d and -(-n // d) <= high


def in_range(facts, w, expr):
    """`Expr.rangeOK`."""
    kind = ranged(expr)
    if kind is None:
        return True
    if kind == "truth":
        return facts.look(expr[3][0])[1] <= 1
    p, q, *rest = map(facts.look, expr[3])
    if kind == "field":
        return rest[0][0] >= 1 and q[1] + rest[0][1] <= w
    form = fixed_point.parse(expr[1])
    (xl, xh), (yl, yh) = (p[2:], q[2:]) if form[0] else (p[:2], q[:2])
    boxes = [(yl, yh)] if not form[1] else [
        *([(yl, min(yh, -1))] if yl < 0 else []), *([(max(yl, 1), yh)] if yh > 0 else [])]
    return all(fits(form, w, x, y) for box in boxes for x in (xl, xh) for y in box)


def edges(term):
    """`(target, PHIs, condition, value)` for each edge."""
    if term[0] == "br":
        return [(term[1], term[2], None, None)]
    if term[0] == "brcond":
        return [(term[2], term[3], term[1], True), (term[4], term[5], term[1], False)]
    return []


def tracked_registers(blocks):
    """The registers that the range of an operation depends on, through instructions, PHIs and comparisons."""
    makers, conditions = {}, [term[1] for _, term in blocks if term[0] == "brcond"]
    todo, found = [], set()
    for insts, term in blocks:
        rows = [i for i in insts if not is_site(i)] + [i for _, phis, *_ in edges(term) for i in phis]
        for w, dst, expr in rows:
            makers.setdefault((w, dst), []).append(expr)
            if kind := ranged(expr):
                todo += [a for a in expr[3][kind == "field":]]

    def close():
        while todo:
            a = todo.pop()
            if a[0] == "in" and (a[2], a[1]) not in found:
                found.add((a[2], a[1]))
                for expr in makers.get((a[2], a[1]), ()):
                    todo.extend([expr] if expr[0] != "op" else expr[3])
    close()
    again = True
    while again:
        again = False
        for c in conditions:
            for expr in makers.get((1, c), ()):
                if expr[0] == "op" and parts(expr[1])[0] == "G_ICMP" and (1, c) not in found and \
                        any(a[0] == "in" and (a[2], a[1]) in found for a in expr[3]):
                    todo.append(("in", c, 1))
                    close()
                    again = True
    return found


def headers(blocks):
    """The targets of the back edges of a depth-first walk. Each cycle has one of them."""
    active, done, found = set(), set(), set()
    for root in range(len(blocks)):
        if root in done:
            continue
        active.add(root)
        stack = [(root, iter([e[0] for e in edges(blocks[root][1])]))]
        while stack:
            b, rest = stack[-1]
            to = next(rest, None)
            if to is None:
                stack.pop()
                active.discard(b)
                done.add(b)
            elif to in active:
                found.add(to)
            elif to not in done:
                active.add(to)
                stack.append((to, iter([e[0] for e in edges(blocks[to][1])])))
    return found


def certificate(program, target):
    """`(registers, facts of each block)` for `rangesOK`. Raise `LookupError` if an operation has no evidence.

    `target(inst)` is the register that an instruction or a choice site writes.
    """
    blocks = program.blocks
    tracked, entry, visits, failed = tracked_registers(blocks), {0: Facts()}, {}, set()
    loops = headers(blocks)

    def leave(b):
        facts = Facts(entry[b].spans, entry[b].tests)
        for inst in blocks[b][0]:
            if not is_site(inst) and not in_range(facts, inst[0], inst[2]):
                raise LookupError(inst[2][1])
            facts.after(tracked, inst, target(inst))
        for to, phis, condition, value in edges(blocks[b][1]):
            yield to, (facts if condition is None else facts.assume(condition, value)).carried(phis, tracked)

    def flow(start):
        todo, pending = deque(start), set(start)
        while todo:
            b = todo.popleft()
            pending.remove(b)
            try:
                rows = list(leave(b))
            except LookupError:
                failed.add(b)
                continue
            failed.discard(b)
            for to, new in rows:
                old = entry.get(to)
                if old is None:
                    entry[to] = new
                else:
                    visits[to] = visits.get(to, 0) + 1
                    spans = {k: hull(v, new.spans[k]) for k, v in old.spans.items() if k in new.spans}
                    if to in loops and visits[to] > WIDEN:
                        spans = {k: tuple(x if x == y else z for x, y, z in zip(v, old.spans[k], full(k[0])))
                                 for k, v in spans.items()}
                    merged = Facts({k: v for k, v in spans.items() if v != full(k[0])}, old.tests & new.tests)
                    if (merged.spans, merged.tests) == (old.spans, old.tests):
                        continue
                    entry[to] = merged
                if to not in pending:
                    todo.append(to)
                    pending.add(to)

    flow([0])
    # A block that no edge reaches has no facts, and the kernel examines it too.
    for b in range(len(blocks)):
        if b not in entry:
            entry[b] = Facts()
            flow([b])
    for b in sorted(failed):
        list(leave(b))
    return sorted(tracked), [(sorted(entry[b].spans.items()), sorted(entry[b].tests)) for b in range(len(blocks))]


def lean(found):
    """The arguments `T` and `Γ` of `rangesOK`."""
    tracked, blocks = found

    def number(n):
        return str(n) if n >= 0 else f"({n})"
    rows = []
    for spans, tests in blocks:
        rows.append("[" + ", ".join(
            [f".span {w} {i} ⟨{', '.join(map(number, p))}⟩" for (w, i), p in spans]
            + [f".test {c} .{p} {w} {a} {b}" for c, p, w, a, b in tests]) + "]")
    return "[" + ", ".join(f"({w}, {i})" for w, i in tracked) + "]", "[" + ", ".join(rows) + "]"
