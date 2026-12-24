"""Propose the proof of a changed region with choice sites. Untrusted search.

`ChoicesSim.planned` (GMIR/ChoiceRegion.lean) reduces a window of a block with
choice sites to one ordinary local statement, `planRule`. This module finds the
windows, a plan for each old site, and the text of that statement:

* A backward pass computes the pairs `old ⊑ new` that later code needs
  (`PlannedComposer.demands`). A window claims only these pairs, so a register
  whose unspecified bits nobody reads has no claim.
* Each choice of the new side is an input, a coin. The plan gives each old
  choice as an expression over the registers and the coins. Random values reject
  most wrong plans, and `verify_batch` proves the statement.
* If a window has no plan, it grows over the unchanged instructions that define
  its inputs or read its results.

The result is a `Composition/v1` document with steps `planned`. The renderer in
region_program.py makes the statement again from the two programs, and Lean
compares it with the certificate. Nothing here is trusted.
"""
import random

from region_core import evidence
from region_core.canon import sha256
from region_core.exec import POISON
from region_core.exec import Unsupported as NotExecutable
from region_core.statement import limit_gap, render

import fixed_point
import region_compose
import region_traps
from region_choice import high_bits, is_site, plannable
from region_compose import Failure, fail, literal, reads
from region_float import floating
from region_graph import Syntax
from region_program import LOCATIONS, UP, can_trap, opcode, signature, target
from region_semantics import function, traps

VECTORS = 192       # Random assignments of the inputs for one window.
NODES = 40          # The largest plan of one site, as a tree.
ANCHORS = 6         # The largest number of unchanged instructions to try as the only planned step.
STEPS = 4000        # The largest number of candidates for one window.


class Terms:
    """Interned expressions over the inputs of one window, with their values on random assignments."""

    def __init__(self, seed=1):
        self.ids, self.rows, self.widths, self.values = {}, [], [], []
        self.random = random.Random(seed)
        self.special = lambda w: ()     # More values of an input, for example the infinities of a format.

    def node(self, w, *key):
        if (w, key) not in self.ids:
            self.ids[w, key] = len(self.rows)
            self.rows.append(key)
            self.widths.append(w)
            self.values.append(self.evaluate(w, key))
        return self.ids[w, key]

    def slot(self, w, old, new, coin=False):
        """A rule input: the old and the new register, or a coin."""
        return self.node(w, "in", old, new, coin)

    def lit(self, w, value):
        return self.node(w, "lit", value)

    def op(self, w, name, *args):
        return self.node(w, "op", name, args)

    def draw(self, w, coin):
        top, pick = (1 << w) - 1, self.random.random()
        if not coin and pick < 0.2:
            return POISON
        if pick < 0.6:
            return self.random.choice((0, 1, top, top >> 1, 1 << w - 1, *self.special(w))) & top
        return self.random.getrandbits(w)

    def evaluate(self, w, key):
        if key[0] == "in":
            return [self.draw(w, key[3]) for _ in range(VECTORS)]
        if key[0] == "lit":
            return [key[1]] * VECTORS
        _, name, args = key
        op, flags, outs, slot = signature(name, w, self.widths[args[0]])
        types = tuple(f"i{self.widths[a]}" for a in args)
        run = function(op, flags, types, outs)
        rows = zip(*(self.values[a] for a in args))
        return [POISON if traps(op, types, row) else run(*row)[slot] for row in rows]

    def atom(self, state, a):
        if a[0] == "lit":
            return self.lit(a[1], int(a[2], 16))
        return state(a[2], a[1])

    def apply(self, state, inst):
        """The result of a deterministic instruction as an expression."""
        w, _, expr = inst
        if expr[0] != "op":
            return self.atom(state, expr)
        return self.op(w, expr[1], *(self.atom(state, a) for a in expr[3]))

    def refines(self, src, dst):
        return all(a == POISON or a == b for a, b in zip(self.values[src], self.values[dst]))

    def replace(self, term, table, memo):
        if term not in memo:
            row = self.rows[term]
            memo[term] = table[term] if term in table else term if row[0] != "op" else self.op(
                self.widths[term], row[1], *(self.replace(a, table, memo) for a in row[2]))
        return memo[term]


class Window:
    """Plan one window. `olds` and `news` are instruction lists, and `outs` the pairs `(width, old, new)`."""

    def __init__(self, olds, news, outs, constant, paired, base):
        self.olds, self.news, self.outs = olds, news, sorted(outs)
        self.constant, self.paired = constant, paired
        self.alias = {}
        self.terms, self.base, self.next = Terms(), base, base
        self.ca, self.cb, self.missing, self.budget = {}, {}, set(), STEPS
        self.used = []      # Each outside register that the old side reads is an input of the rule.
        self.spare = lambda w, a, taken: None      # A new register for an old one without a partner (GMIR/ChoiceGhost.lean).

    def coin(self):
        self.next += 1
        return self.next - 1

    def outside(self, side, w, r):
        """The expression of a register that the window does not define before this read."""
        value = self.constant(side, w, r)
        if value is not None:
            (self.ca if side == "old" else self.cb)[w, r] = value
            return self.terms.lit(w, value)
        if (side, w, r) in self.alias:
            term = self.terms.slot(w, *self.alias[side, w, r])
        elif self.paired(w, r):
            term = self.terms.slot(w, r, r)
        else:
            term = self.terms.slot(w, *((r, None) if side == "old" else (None, r)))
            self.missing.add(term)
        if side == "old" and term not in self.used:
            self.used.append(term)
        return term

    def reader(self, side, state):
        return lambda w, r: state[w, r] if (w, r) in state else self.outside(side, w, r)

    def outer(self, side, insts, observed):
        """The registers that the window reads from outside, in the order of the first read."""
        found, own = [], set()
        for i in insts:
            found += [k for k in reads(i) if k not in own]
            own.add(target(i))
        found += [k for k in observed if k not in own]
        return [k for k in dict.fromkeys(found) if self.constant(side, *k) is None]

    def guess(self, value=None):
        """Pair the outside registers that only one side has. The code before the window must give the relation.

        `value` gives a number for the value of a register, if the caller knows one. Equal values are the first choice.
        """
        old = self.outer("old", self.olds, [(w, a) for w, a, _ in self.outs])
        new = self.outer("new", self.news, [(w, b) for w, _, b in self.outs])
        left = [k for k in old if not (k in new and self.paired(*k))]
        right = [k for k in new if not (k in old and self.paired(*k))]
        for exact in (True, False) if value else (False,):
            for w, a in list(left):
                mates = [b for v, b in right if v == w and not (self.paired(w, a) and self.paired(w, b)) and (
                    not exact or value("old", (w, a)) == value("new", (w, b)) is not None)]
                if mates:
                    left.remove((w, a))
                    right.remove((w, mates[0]))
                    self.alias["old", w, a] = self.alias["new", w, mates[0]] = a, mates[0]

    def new_side(self):
        """`coined` for each new instruction. Return the registers, the coins and the followed coins."""
        t, state, coins, tracks = self.terms, {}, [], []
        read = self.reader("new", state)
        for inst in self.news:
            if not is_site(inst):
                value = t.apply(read, inst)
                if can_trap(inst):
                    divisor = t.rows[t.rows[value][2][1]]
                    if divisor[0] != "lit" or not region_traps.traps.safe(opcode(inst[2]), inst[0], divisor[1]):
                        fail("need-stronger-fact", "the new side of a region with a choice can trap")
                coins.append(0)
                state[target(inst)] = value
                continue
            k = self.coin()
            coins.append(k)
            w, dst = target(inst)
            value = t.slot(w, k, k, True)
            if inst[0] == "freeze":
                tracks.append((value, read(w, inst[3])))
            elif inst[0] == "anyext":
                v = inst[1]
                value = t.op(w, "G_OR", t.op(w, "G_ZEXT", read(v, inst[4])),
                             t.op(w, "G_AND", value, t.lit(w, high_bits(v, w))))
            elif inst[0] == "use":
                value = t.op(w, "G_SELECT", read(1, inst[4]), value, read(w, inst[3]))
            state[w, dst] = value
        return state, coins, tracks

    def claim(self, src, dst):
        """The mask that makes `src ⊑ dst` hold on the samples, and the new right side, or None."""
        t = self.terms
        for mask in self.masks:
            table = {}
            for k, (coin, operand) in enumerate(self.tracks):
                if mask >> k & 1:
                    table.setdefault(coin, operand)
            after = t.replace(dst, table, {}) if table else dst
            if t.refines(src, after):
                return mask, src, after
        return None

    def defined(self, term):
        return POISON not in self.terms.values[term]

    def express(self, term, state):
        """An expression over the old registers and the coins that `state` maps to `term`, or None."""
        t, homes = self.terms, {}
        for (w, r), x in state.items():
            homes.setdefault(x, (w, r))
        size = 0

        def walk(x):
            nonlocal size
            size += 1
            if size > NODES:
                return None
            w, row = t.widths[x], t.rows[x]
            if x in homes:
                return ["in", homes[x][1], w]
            if row[0] == "lit":
                return ["lit", w, format(row[1], f"0{(w + 3) // 4}x")]
            if row[0] == "in":
                old = row[1]
                return None if old is None or (w, old) in state else ["in", old, w]
            args = [walk(a) for a in row[2]]
            return ["op", row[1], w, args] if None not in args and plannable(row[1]) else None
        return walk(term)

    def candidates(self, inst, state, read):
        """Yield (expression, term) for the plan of one old site. A freeze can also stay without a plan."""
        t, (w, _) = self.terms, target(inst)
        seen = set()
        pool = [x for x in self.values if t.widths[x] == w]
        # One comes first: it is a divisor without a trap.
        literals = [t.lit(w, v) for v in dict.fromkeys((1, 0, (1 << w) - 1))]
        kind, first = inst[0], []
        if kind == "freeze":
            first = [read(w, inst[3])]
        elif kind == "anyext":
            low = read(inst[1], inst[4])
            first = [t.op(w, "G_ZEXT", low), t.op(w, "G_SEXT", low)]
        for x in [*first, *pool, *(x for (v, _), x in state.items() if v == w), *literals]:
            if kind == "use":
                x = t.op(w, "G_SELECT", read(1, inst[4]), x, read(w, inst[3]))
            if x not in seen:
                seen.add(x)
                expr = self.express(x, state)
                if expr is not None:
                    yield expr, x

    def owed(self, inst, x, read):
        """`Planned.owed`: the conditions of one plan as (mask, source, target), or None if one fails."""
        t, (w, _), kind = self.terms, target(inst), inst[0]
        zero = t.lit(w, 0)
        if kind in ("pick", "freeze"):
            rows = [self.claim(zero, t.op(w, "G_AND", x, zero))] if self.defined(x) else [None]
            if rows[0] and rows[0][0]:
                return None
            if kind == "freeze":
                rows.append(self.claim(read(w, inst[3]), x))
        elif kind == "anyext":
            rows = [self.claim(read(inst[1], inst[4]), t.op(inst[1], "G_TRUNC", x))]
        else:
            flag, value = read(1, inst[4]), read(w, inst[3])
            rows = [self.claim(t.op(w, "G_SELECT", flag, zero, value),
                               t.op(w, "G_SELECT", flag, t.op(w, "G_AND", x, zero), x))]
        return None if None in rows else rows

    def solve(self):
        """Return the fields of the step and the statement, or None."""
        try:
            return self.search()
        except NotExecutable as exc:
            fail("need-stronger-fact", f"an operation has no model: {exc}")

    def search(self):
        after, coins, self.tracks = self.new_side()
        self.masks = [0, *(1 << k for k in range(len(self.tracks)))]
        if len(self.tracks) > 1:
            self.masks.append((1 << len(self.tracks)) - 1)
        read = self.reader("new", after)
        targets = [read(w, b) for w, _, b in self.outs]
        # The values of the new side are the first candidates: the old choice follows the new result.
        self.values = list(dict.fromkeys([*targets, *after.values(), *(
            x for x, row in enumerate(self.terms.rows) if row[0] == "in")]))

        def step(k, state, frozen, plans, claims):
            """Give a plan to the old sites from instruction `k` on."""
            state, frozen, t = dict(state), dict(frozen), self.terms
            look = self.reader("old", state)
            while k < len(self.olds) and not is_site(self.olds[k]):
                state[target(self.olds[k])] = t.apply(look, self.olds[k])
                frozen.pop(target(self.olds[k]), None)
                plans, k = [*plans, None], k + 1
            if k == len(self.olds):
                rows = [self.claim(look(w, a), x) for (w, a, _), x in zip(self.outs, targets)]
                return None if None in rows else (plans, [*claims, *rows], [m for m, *_ in rows])
            inst = self.olds[k]
            kept = {r: n for r, n in frozen.items() if r != target(inst)}
            for expr, x in self.candidates(inst, state, look):
                self.budget -= 1
                if self.budget < 0:
                    return None
                rows = self.owed(inst, x, look)
                if rows is None:
                    continue
                found = step(k + 1, {**state, target(inst): x}, kept, [*plans, dict(expr=expr, mask=rows[-1][0])],
                             [*claims, *rows])
                if found:
                    return found
            if inst[0] != "freeze":
                return None
            # The rule must hold for every value of this result. A second freeze of the same register can repeat it.
            source = target(inst)[0], inst[3]
            earlier = [(dict(again=frozen[source]), frozen[source])] if source in frozen else []
            number = self.coin()
            for plan, n in [*earlier, (dict(coin=number), number)]:
                after = {**kept, source: n} if source != target(inst) else kept
                x = t.slot(source[0], n, n, True)
                found = step(k + 1, {**state, target(inst): x}, after, [*plans, plan], claims)
                if found:
                    return found
            return None
        found = step(0, {}, {}, [], [])
        if found is None:
            return None
        plans, claims, masks = found
        return self.statement(plans, coins, claims, masks)

    def statement(self, plans, coins, claims, masks):
        t, nodes, index, inputs = self.terms, [], {}, []

        def ref(x):
            row, w = t.rows[x], t.widths[x]
            if row[0] == "lit":
                return ["lit", f"i{w}", format(row[1], f"0{(w + 3) // 4}x")]
            if row[0] == "in":
                if x not in inputs:
                    inputs.append(x)
                return ["in", inputs.index(x)]
            # The results of one operation are one node. Two splits of one value into parts of different widths are
            # two operations.
            op, flags, outs, slot = signature(row[1], w, t.widths[row[2][0]])
            key = x if len(outs) == 1 else (op, tuple(outs), row[2])
            if key not in index:
                args = [ref(a) for a in fixed_point.written(op, row[2])]
                index[key] = len(nodes)
                nodes.append([op, list(flags), list(outs), args])
            return ["n", index[key], slot]
        outputs = [[ref(a), ref(b)] for _, a, b in claims]
        for plan in plans:
            if plan and "coin" in plan:
                # The rule reads this coin at its site, also if no statement needs it.
                ref(next(x for x, row in enumerate(t.rows) if row[0] == "in" and row[1] == plan["coin"] and row[3]))
        for x in self.used:
            ref(x)
        if any(masks) or any(plan and plan.get("mask") for plan in plans):
            # A mask replaces a coin by its operand, so the rule needs the coin as an input.
            for coin, _ in self.tracks:
                ref(coin)
        ghosts = {}
        for x in [x for x in inputs if x in self.missing]:
            _, a, b, _ = t.rows[x]
            y = self.spare(t.widths[x], a, ghosts.values()) if b is None else None
            if y is None:
                return None
            ghosts[x] = y
        dag = dict(inputs=[f"i{t.widths[x]}" for x in inputs], nodes=nodes, outputs=outputs)
        if gap := limit_gap(LIMITS, dag):
            fail("need-stronger-fact", "verifier-limit: {limit} {value}".format(**gap))
        lines = render(dag, PlainSyntax).split("\n")
        given = [f"%x{k} defined" for k, x in enumerate(inputs) if t.rows[x][3]]
        if given:
            lines.insert(1, "pre " + " && ".join(given))
        slots = [[t.widths[x], t.rows[x][1], ghosts.get(x, t.rows[x][2])] for x in inputs]
        return dict(
            text="\n".join(lines), slots=slots, ins=[tuple(s) for s, x in zip(slots, inputs) if not t.rows[x][3] and x not in ghosts],
            ghosts=[s for s, x in zip(slots, inputs) if x in ghosts], plans=plans, coins=coins, masks=masks, outs=[tuple(o) for o in self.outs],
            ca=[(w, r, v) for (w, r), v in sorted(self.ca.items())],
            cb=[(w, r, v) for (w, r), v in sorted(self.cb.items())])


LIMITS = dict(inputs=16, outputs=64, instructionsPerSide=64, nodes=64)


class PlainSyntax(Syntax):
    @staticmethod
    def header(dag):
        # `planRule` has no assumption about a trap. An old side that traps permits each behavior.
        return Syntax.partial(dag)


class PlannedComposer(region_compose.Composer):
    """A composition whose changed code is a list of planned windows."""
    PLANS = LOOSE = True
    guesses = True

    def start(self):
        # A window can write a location that it reads. The relation at the entry keeps the location until then.
        live = self.entry["old"][0] & self.entry["new"][0] & self.kill
        return frozenset((w, r, r) for w, r in live if r >= LOCATIONS), *(frozenset(),) * 3

    def block_units(self, b):
        return []   # `arrange` makes the units after the base class made the names.

    def __init__(self, graphs, coverage, instances):
        self.solved, self.forced = {}, set()
        super().__init__(graphs, coverage, instances)

    def rows(self, b):
        """The instructions of a block as rows `(old position, new position)`. An unmatched one has None."""
        olds, news = self.old.blocks[b][0], self.new.blocks[b][0]
        where = {}
        for j, i in self.partner.items():
            if i in self.old.where and j in self.new.where and self.old.where[i][0] == self.new.where[j][0] == b:
                where[self.old.where[i][1]] = self.new.where[j][1]
        # A rounding direction and its operation are two instructions, and the pair has one number for the direction.
        ups = {n for name, n in self.old.names.items() if name.endswith(UP)}
        at = {target(c): k for k, c in enumerate(news) if is_site(c)}
        for k, a in enumerate(olds):
            if is_site(a) and target(a)[1] in ups and target(a) in at:
                where[k], where[k + 1] = at[target(a)], at[target(a)] + 1
        rows, i, j = [], 0, 0
        for a in sorted(where):
            c = where[a]
            if not (i <= a < len(olds) and j <= c < len(news)) or not self.matches(olds[a], news[c]):
                continue
            rows += [*((x, None) for x in range(i, a)), *((None, y) for y in range(j, c)), (a, c)]
            i, j = a + 1, c + 1
        return rows + [*((x, None) for x in range(i, len(olds))), *((None, y) for y in range(j, len(news)))]

    def matches(self, a, c):
        if a == c:
            return True
        try:
            self.site_unit(a, c) if is_site(a) or is_site(c) else self.congruent_unit(a, c)
            return target(a) == target(c)
        except Failure:
            return False

    def paired(self, w, r):
        """Both sides have this register, so a relation between its two values is possible."""
        return r >= LOCATIONS or (w, r) in self.common

    def arrange(self):
        """Find the units. Return the window units, or raise `Failure`."""
        count = len(self.old.blocks)
        for b in range(count):
            if self.old.blocks[b][1][0] != self.new.blocks[b][1][0] or self.exchanged(b):
                fail("try-other-cut", f"block {b} ends in different terminators")
        self.common = set.intersection(*({target(i) for insts, _ in p.blocks for i in insts} | {
            i[:2] for b in range(count) for i in self.phis(p, b)} for p in (self.old, self.new)))
        self.table = [self.rows(b) for b in range(count)]
        # A constant that the two sides load at different places is a known literal for its readers.
        matched = {target(self.old.blocks[b][0][i]) for b in range(count) for i, j in self.table[b] if None not in (i, j)}
        for w, r in self.common - matched:
            if None is not self.constant("old", w, r) == self.constant("new", w, r):
                self.literals.add((w, r))
        while True:
            entry = [set() for _ in range(count)]
            units, changed, again = [None] * count, True, False
            while changed and not again:
                changed = False
                for b in reversed(range(count)):
                    made = self.demands(b, entry)
                    if made is None:
                        again = True    # A window is larger now.
                        break
                    units[b], needs = made
                    if not needs <= entry[b]:
                        entry[b] |= needs
                        changed = True
            if again:
                continue
            if any(a != c for _, a, c in entry[0]):
                fail("need-stronger-fact", "the entry state does not give a relation")
            return units

    @staticmethod
    def phis(prog, b):
        term = prog.blocks[b][1]
        return term[2] if term[0] == "br" else [*term[3], *term[5]] if term[0] == "brcond" else []

    def ending(self, b, entry):
        """The pairs that the end of a block needs."""
        told, tnew = self.old.blocks[b][1], self.new.blocks[b][1]
        if told[0] == "ret":
            if [w for w, _ in told[2]] != [w for w, _ in tnew[2]]:
                fail("try-other-cut", "the two sides observe different values")
            return {(w, a, c) for (w, a), (_, c) in zip(told[2], tnew[2])}
        needs = {(1, told[1], tnew[1])} if told[0] == "brcond" else set()
        for (xs, ys), to in zip(self.edges(b), self.targets(b)):
            for x, y in self.partners(xs, ys):
                if x[2][0] == y[2][0] == "in":
                    needs.add((x[0], x[2][1], y[2][1]))
            left, right = {x[:2] for x in xs}, {y[:2] for y in ys}
            for w, a, c in entry[to]:
                if (w, a) not in left and (w, c) not in right:
                    needs.add((w, a, c))
                elif a != c or (w, a) not in left & right:
                    fail("need-stronger-fact", "a merge has no partner on the other side")
        return needs

    def demands(self, b, entry):
        """Walk a block backward. Return its units and the pairs that it needs at its entry, or None if a window grew."""
        olds, news = self.old.blocks[b][0], self.new.blocks[b][0]
        needs, units, rows, end = self.ending(b, entry), [], self.table[b], len(self.table[b])
        trail = {}      # The pairs that the code after each row needs.
        while end:
            trail[end] = needs
            i, j = rows[end - 1]
            if None not in (i, j) and (b, i) not in self.forced:
                a, c = olds[i], news[j]
                hit = {n for n in needs if (n[0], n[1]) == target(a) or (n[0], n[2]) == target(c)}
                if hit - {(*target(a), target(c)[1])}:
                    # Something reads this result as another register. The two definitions belong to a window.
                    self.forced.add((b, i))
                    return None
                if is_site(a):
                    unit = self.site_unit(a, c)
                elif a == c and not any(key in self.literals for key in reads(a)):
                    unit = dict(kind="shared", old=1, new=1, inst=a, ins=[(w, r, r) for w, r in reads(a)])
                else:
                    unit = self.congruent_unit(a, c)
                needs = (needs - hit) | set(unit["ins"])
                units.append(unit)
                end -= 1
                continue
            start = self.begin(b, end)
            made = self.window(b, start, end, needs)
            if made is None:
                self.grow(b, start, end, trail)
                return None
            written = {side: set(unit_w) for side, unit_w in (
                ("old", [w for u in made for w in u["wo"]]), ("new", [w for u in made for w in u["wn"]]))}
            needs = {n for n in needs if (n[0], n[1]) not in written["old"] and (n[0], n[2]) not in written["new"]}
            needs |= {n for u in made if u["kind"] in ("planned", "float") for n in u["ins"]}
            units.extend(reversed(made))
            end = start
        return units[::-1], needs

    def begin(self, b, end):
        """The first row of the window that ends at `end`."""
        start = end - 1
        while start and self.free(b, start - 1):
            start -= 1
        return start

    def free(self, b, at):
        """The row belongs to a window: it has no partner, or a window took it."""
        row = self.table[b][at]
        return None in row or (b, row[0]) in self.forced

    def lists(self, b, start, end):
        rows = self.table[b][start:end]
        return ([self.old.blocks[b][0][i] for i, _ in rows if i is not None],
                [self.new.blocks[b][0][j] for _, j in rows if j is not None])

    def window(self, b, start, end, needs):
        """The units of the rows from `start` to `end`, or None if there is no plan."""
        olds, news = self.lists(b, start, end)
        wo, wn = [target(i) for i in olds], [target(i) for i in news]
        outs = {n for n in needs if (n[0], n[1]) in wo or (n[0], n[2]) in wn}
        if not outs and all(not can_trap(i) or self.safe_divisor(i) for i in news):
            return [*(dict(kind="oldOnly", old=1, new=0, inst=i, wo=[target(i)], wn=[]) for i in olds),
                    *(dict(kind="newOnly", old=0, new=1, inst=i, wo=[], wn=[target(i)],
                           divisor=self.safe_divisor(i) if can_trap(i) else None) for i in news)]
        key = b, start, end, frozenset(outs)
        if key not in self.solved:
            numbers = [n for p in (self.old, self.new) for n in p.names.values() if n < LOCATIONS]
            window = Window(olds, news, outs, self.constant, self.paired, max(numbers, default=0) + 1)
            self.prepare(window, b, start)
            if self.guesses:
                self.relate(window)
            self.solved[key] = window.solve()
        found = self.solved[key]
        if found is None:
            return None
        lits = [[(*target(i), literal(i)) for i in insts if literal(i) is not None] for insts in (olds, news)]
        return [dict(found, kind="planned", old=len(olds), new=len(news), wo=wo, wn=wn, lo=lits[0], ln=lits[1])]

    def prepare(self, window, b, start):
        """A subclass can set `window.spare` and `window.terms.special`."""

    def relate(self, window):
        window.guess()

    def grow(self, b, start, end, trail):
        """Add unchanged instructions to a window without a plan.

        The candidates are the nearest reader of a result, the nearest definition of an input, and both.
        The first one with a plan is best. If none has a plan, the window takes both and the search goes on.
        """
        rows, sides = self.table[b], self.lists(b, start, end)
        inputs = [{k for i in insts for k in reads(i)} for insts in sides]
        results = [{target(i) for i in insts} for insts in sides]
        first, last = start, end
        for at, row in enumerate(rows):
            insts = [prog.blocks[b][0][k] if k is not None else None for prog, k in zip((self.old, self.new), row)]
            if at < start and any(i and target(i) in used for i, used in zip(insts, inputs)):
                first = at
            if at >= end and last == end and any(i and set(reads(i)) & made for i, made in zip(insts, results)):
                last = at + 1
        while first and self.free(b, first - 1):
            first -= 1
        while last < len(rows) and self.free(b, last):
            last += 1
        if (first, last) == (start, end):
            first, last = 0, len(rows)
        if (first, last) == (start, end):
            fail("need-stronger-fact", f"no plan for the choices of block {b}")
        for low, high in dict.fromkeys(((start, last), (first, end))):
            if (low, high) != (start, end) and self.window(b, low, high, trail[high]):
                first, last = low, high
                break
        self.forced |= {(b, i) for i, j in rows[first:last] if None not in (i, j)}

    def finish(self, units):
        """Install the units and compute the facts that depend on them."""
        for unit in (u for part in units for u in part if u["kind"] == "planned"):
            unit["certificate"] = sha256(unit["text"].encode()) + ".gmir"
        self.units = units
        self.facts()


def proposal(kind, graphs, coverage, instances, guesses, forced=()):
    composer = kind(graphs, coverage, instances)
    composer.guesses = guesses
    composer.forced |= set(forced)
    composer.finish(composer.arrange())
    return composer, composer.document()


def anchored(kind, graphs, coverage, instances, guesses, first):
    """A composition with one planned step over an unchanged instruction, or None.

    A change that only removes or adds unused code needs no statement. Strict replay then asks for a certificate
    of each region, and a region with a choice has none. With a planned step the composition stands alone.
    """
    places = [(b, i) for b, rows in enumerate(first.table) for k, (i, j) in enumerate(rows)
              if None not in (i, j) and not any(None in row for row in rows[max(k - 1, 0):k + 2])]
    insts = {(b, i): first.old.blocks[b][0][i] for b, i in places}
    plain = [at for at in places if not is_site(insts[at]) and insts[at][2][0] == "op" and not can_trap(insts[at])
             and plannable(insts[at][2][1])]
    for at in plain[:ANCHORS]:
        try:
            composer, doc = proposal(kind, graphs, coverage, instances, guesses, [at])
        except Failure:
            continue
        if evidence.alone(doc):
            return composer, doc
    return None


def compose(graphs, coverage, instances):
    """Return the document and the statements that it needs, or raise `Failure` or `Unsupported`."""
    if any(floating(graphs[s]) for s in ("old", "new")):
        from region_float_search import selected
        return selected(graphs, lambda kind: composed(kind, graphs, coverage, instances))
    return composed(PlannedComposer, graphs, coverage, instances)


def composed(kind, graphs, coverage, instances):
    for guesses in (True, False):
        try:
            composer, doc = proposal(kind, graphs, coverage, instances, guesses)
        except Failure:
            # A guessed pair of registers can have no relation. Then the windows must grow.
            if guesses:
                continue
            raise
        if not evidence.alone(doc):
            composer, doc = anchored(kind, graphs, coverage, instances, guesses, composer) or (composer, doc)
        texts = [u["text"] for part in composer.units for u in part if u["kind"] == "planned"]
        return doc, list(dict.fromkeys(texts))
