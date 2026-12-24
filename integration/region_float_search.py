"""Search for proofs and counterexamples of functions with floating-point conversions and arithmetic (Phase 2.9, A2, A3, B2,
B3 and C1).
Untrusted.

`FloatComposer` finds the steps of a composition. It pairs the sites of the two sides by the value that they compute, and it
gives each other site one of the rules of `region_float.RULES`. The windows between them come from region_plan.py.

`find_refutation` runs both programs with symbolic bits, as `FPProgram.refutes` in GMIR/FPRefute.lean does. Its result is a
candidate: the Lean kernel decides.
"""
import bisect
from functools import partial
import itertools
import random

import float_arith
import float_choice
import float_ops
import float_wide
from float_format import CHOICES, FORMATS, cast_value, fixed, values as readings
from float_wide import is_wide
from region_choice import Exhausted, entry_states, evaluate, is_site
from region_compose import Failure, fail, literal, reads
from region_core.exec import POISON
from region_float import MARKS, covers, described, formats, is_conversion, is_fp, parts, relaxes, shape, trip
from region_plan import PlannedComposer
from region_program import LOCATIONS, can_trap, location, programs, target


MODED = ("castIn", "canonIn")
FOLDS = 64      # The largest number of conversions of constants for which `fold` selects a result.


class Lonely(Exception):
    """Some instructions of the old side that stand for a flag have no partner: their positions in `args[0]`."""


class FloatComposer(PlannedComposer):
    """A composition with sites of conversions and arithmetic.

    `selection` selects results of the choices for the flags of the old side, and `zeros` those of `nsz` for a constant. With
    `merge`, a G_SELECT between one register and itself is a step of its own. A value flag is such a G_SELECT. Without `merge` it
    belongs to a window, so that a statement can use the condition of the flag. With `apart`, two operations on constants with one
    result are no pair, so each one is a step with its own constants."""

    def __init__(self, graphs, coverage, instances, selection=None, zeros=(), merge=True, apart=False):
        self.selection, self.zeros, self.merge, self.apart = selection, dict(zeros), merge, apart
        self.via = set()    # (block, register) of each extension that a later truncation gives back
        self.folded = {}    # (width, register): the result of an old conversion of a constant
        self.single = set()     # The registers of the old conversions that have no partner
        self.fresh = {}     # (width, register): the operands and the only result of a new operation on constants
        self.registers, self.copies = False, {}    # A window reads the constants of the new side as registers.
        self.joined = set()     # The blocks in which a window can also have code that no result needs
        self.lone, self.asked = set(), set()    # The new operations without a partner, and those with a result that a step needs
        super().__init__(graphs, coverage, instances)

    def selected(self, program):
        return program if self.selection is None else program.chosen(self.selection)

    def document(self):
        doc = super().document()
        return doc if self.selection is None or not any(k is not None for row in self.selection for k in row) else dict(
            doc, selection=self.selection)

    def site_unit(self, a, b):
        if not (is_fp(a) or is_fp(b)):
            return super().site_unit(a, b)
        if shape(a) != shape(b) and not relaxes(a, b) and not marked(a, b):
            fail("need-stronger-fact", "a floating-point operation has another opcode or format on the new side")
        if marked(a, b):
            kind = dict(kind="float", rule="mark" if a[0] in MARKS else "rewrite", fields={})
        elif {a[0], b[0]} & {*MARKS, "rewrite"}:
            fail("need-stronger-fact", "two flags permit different results")
        else:
            kind = dict(kind="site") if shape(a) == shape(b) else dict(kind="float", rule="relax", fields={})
        return dict(kind, old=1, new=1, ins=[(w, r, s) for (w, r), (_, s) in zip(reads(a), reads(b))], outs=[(*target(a), target(b)[1])], ca=[], cb=[],
                    wo=[target(a)], wn=[target(b)])

    def values(self, side, table):
        """A number for the value of each instruction, one list for each block. Equal numbers mean equal values in most programs.

        Nothing depends on this: a wrong number only gives a pair without a relation.
        """
        known, found = self.known[side], []

        def number(*key):
            return table.setdefault(key, len(table))

        def constant(w, value):
            return number("literal", w, format(value, f"0{(w + 3) // 4}x"))

        def value(w, r):
            return known.get((w, r)) or (number("register", w, r), None)
        for insts, _ in (self.old if side == "old" else self.new).blocks:
            row = []
            for inst in insts:
                w, dst = target(inst)
                key, before = number("site", w, dst), None
                if is_fp(inst):
                    sources = [value(v, r) for v, r in reads(inst)]
                    key = number("floating", general(inst), *(x for x, _ in sources))
                    given = [self.constant(side, *x) for x in reads(inst)]
                    if None not in given and (exact := number_of(inst, given)) is not None:
                        key = constant(w, exact)
                    (_, above), before = sources[0], (inst, sources[0]) if is_conversion(inst) else None
                    # The old side can select the operand of the first conversion as the result of the second one, and the
                    # other operand of a neutral constant.
                    kept = above[1] if above and folds(above[0], inst) else next(
                        (sources[1 - at] for at, c in enumerate(given) if c is not None and neutral(inst, at, c)), None)
                    if inst[0] == "wide" and (back := returned(inst, given)):
                        kept = sources[back[1]]
                    if side == "old" and kept:
                        row.append(key)
                        known[w, dst] = kept
                        continue
                elif is_site(inst):
                    pass
                elif inst[2][0] == "in":
                    key, before = value(inst[2][2], inst[2][1])
                elif inst[2][0] == "lit":
                    key = number("literal", *inst[2][1:])
                else:
                    _, name, _, args = inst[2]
                    key = ("operation", name, w, *(
                        value(a[2], a[1])[0] if a[0] == "in" else number("literal", *a[1:]) for a in args))
                    if side == "old" and name == "G_SELECT" and key not in table and (arm := self.arm(args)):
                        self.arms[w, dst] = arm
                        row.append(number("arm", w, dst))
                        known[w, dst] = value(args[arm][2], args[arm][1])
                        continue
                    key = number(*key)
                row.append(key)
                known[w, dst] = key, before
            found.append(row)
        return found

    def arm(self, args):
        """The position of the operand that a G_SELECT gives, or None: its condition is known, or it has one value two times."""
        if any(a[0] != "in" for a in args):
            return None
        condition = self.constant("old", 1, args[0][1])
        return 2 - condition % 2 if condition is not None else 1 if self.merge and args[1] == args[2] else None

    def constant(self, side, w, number):
        """Also the result of an old conversion that the step `constant` gives. A conversion with a partner has no such step."""
        if side == "new" and self.registers:
            return None
        if side == "old" and (w, number) in self.zeros:
            return self.zeros[w, number][1]
        value = super().constant(side, w, number)
        if value is None and side == "new" and (w, number) in self.fresh and (w, number) in self.lone:
            operands, value = self.fresh[w, number]
            if any(self.constant("new", *x) is None for x in operands):
                return None
            self.asked.add((w, number))
            return value
        return self.folded.get((w, number)) if value is None and side == "old" and (w, number) in self.single else value

    def run_constants(self, prog, chosen):
        """The registers with a known constant, if each old operation on constants has the result that `chosen` gives."""
        regs, options = {}, {}
        for insts, _ in prog.blocks:
            for inst in insts:
                key, value = target(inst), None
                if prog is self.old and key in self.zeros:
                    value = self.zeros[key][1]
                elif is_fp(inst):
                    given = [regs.get(r) for r in reads(inst)]
                    if None not in given and prog is self.old and inst[0] not in (*MARKS, "rewrite"):
                        found = [permitted(inst, given, k) for k in choice_numbers(inst, given)]
                        options[key] = list(dict.fromkeys(x for x in found if x is not None))
                        value = chosen.get(key, next(iter(options[key]), None))
                elif not is_site(inst) and all(k in regs for k in reads(inst)):
                    value = evaluate(inst, regs)
                regs.pop(key, None)
                if type(value) is int:
                    regs[key] = value
        return regs, options

    def fold(self):
        """Select a result for each old operation on constants, so that the old side returns the constants of the new side."""
        goals = self.run_constants(self.new, {})[0]
        some = {(w, v) for (w, _), v in goals.items()}
        ends = [pair for (_, told), (_, tnew) in zip(self.old.blocks, self.new.blocks)
                if told[0] == tnew[0] == "ret" for pair in zip(told[2], tnew[2])]

        def score(chosen, key):
            regs = self.run_constants(self.old, chosen)[0]
            return sum(x in regs and regs[x] == goals.get(y) for x, y in ends), (key[0], chosen[key]) in some
        chosen, options = {}, self.run_constants(self.old, {})[1]
        for key in list(options)[:FOLDS]:
            # An earlier selection can change the operand of this conversion.
            options = self.run_constants(self.old, chosen)[1]
            if options.get(key):
                chosen[key] = max(options[key], key=lambda v: score({**chosen, key: v}, key))
        # The step of an operation needs a fact about each operand. The value of a copy has none.
        self.folded = {}
        for inst in (i for insts, _ in self.old.blocks for i in insts):
            key = target(inst)
            if key in chosen and key[1] < LOCATIONS and all(super(FloatComposer, self).constant("old", *r) is not None or r in self.folded for r in reads(inst)):
                self.folded[key] = chosen[key]

    def exacts(self, prog):
        """The operations on constants with one number as their result: register -> (operands, result)."""
        known, found = {}, {}
        for insts, _ in prog.blocks:
            for inst in insts:
                key, value = target(inst), literal(inst)
                if prog is self.old and key in self.zeros:
                    value = self.zeros[key][1]
                if is_fp(inst) and inst[0] in ("arith", "wide", "wideIn") and all(x in known for x in reads(inst)) and key[1] < LOCATIONS:
                    value = number_of(inst, [known[x] for x in reads(inst)])
                    if value is not None:
                        found[key] = reads(inst), value
                known.pop(key, None)
                if value is not None:
                    known[key] = value
        return found

    def arrange(self):
        self.folded, self.single, self.lone, self.asked, self.joined = {}, set(), set(), set(), set()
        self.fresh = self.exacts(self.new)
        if self.guesses:
            self.fold()
        self.exact = self.exacts(self.old)
        self.folded |= {key: value for key, (_, value) in self.exact.items()}
        self.known, table = dict(old={}, new={}), {}
        self.live = float_choice.live(self.old.blocks, self.merge)[0]
        self.arms = {}      # Each G_SELECT of the old side that gives one of its operands -> the position of the operand
        self.numbers = {side: self.values(side, table) for side in ("new", "old")}
        return super().arrange()

    @staticmethod
    def similar(a, c):
        """The two instructions have one operation, so they can be one step."""
        (v, x), (w, y) = target(a), target(c)
        if v != w or max(x, y) >= LOCATIONS and x != y or is_fp(a) != is_fp(c):
            return False
        if {a[0], c[0]} & {*MARKS, "rewrite"}:
            return marked(a, c)
        if is_fp(a):
            return shape(a) == shape(c) or relaxes(a, c)
        if is_site(a) or is_site(c):
            return a[0] == c[0] and x == y
        a, c = a[2], c[2]
        return a[0] == c[0] and (a == c if a[0] == "lit" else a[2] == c[2] if a[0] == "in" else (
            a[1] == c[1] and [reads_as(i) for i in a[3]] == [reads_as(i) for i in c[3]]))

    def rows(self, b):
        olds, news = self.old.blocks[b][0], self.new.blocks[b][0]
        left, right = self.numbers["old"][b], self.numbers["new"][b]
        anchors = []
        left = [None if target(i) in self.zeros else key for i, key in zip(olds, left)]     # A selected zero has no partner.

        def add(a, c):
            """Keep the order of both sides."""
            at = bisect.bisect(anchors, (a, c))
            before, after = anchors[at - 1] if at else (-1, -1), anchors[at] if at < len(anchors) else (len(olds), len(news))
            if self.apart and target(olds[a]) in self.exact and target(news[c]) in self.fresh:
                return False
            if before[0] < a < after[0] and before[1] < c < after[1] and self.similar(olds[a], news[c]) and target(olds[a]) not in self.arms:
                anchors.insert(at, (a, c))
                return True
            return False
        for wanted in (True, False):
            # The conversions come first: a conversion without a partner has few rules.
            for c, inst in enumerate(news):
                if is_fp(inst) == wanted:
                    some = [a for a, key in enumerate(left) if key == right[c]]
                    # An operation that the result needs is better, and then the same operation and not one that `relax` can replace.
                    any(add(a, c) for a in sorted(some, key=lambda a: (
                        wanted and target(olds[a]) not in self.live, wanted and is_fp(olds[a]) and shape(olds[a]) != shape(inst))))
        if self.guesses:
            self.follow(b, add, anchors)
        rows, i, j = [], 0, 0
        for a, c in [*anchors, (len(olds), len(news))]:
            # The constants of the new side come first, so that a conversion of a constant can name them.
            first = j
            while first < c and (literal(news[first]) is not None or target(news[first]) in self.fresh):
                first += 1
            rows += [*((None, y) for y in range(j, first)), *((x, None) for x in range(i, a)),
                     *((None, y) for y in range(first, c)), (a, c)]
            i, j = a + 1, c + 1
        lonely = [(b, i) for i, j in rows[:-1] if j is None and olds[i][0] in MARKS and target(olds[i]) not in self.zeros]
        if lonely:
            raise Lonely(lonely)
        self.single |= {target(olds[i]) for i, j in rows[:-1] if j is None and is_fp(olds[i])}
        self.lone |= {target(news[j]) for i, j in rows[:-1] if i is None and is_fp(news[j])}
        return rows[:-1]

    def follow(self, b, add, anchors):
        """Pair the definitions of two registers that must be equal, from the end of the block to its start."""
        (olds, told), (news, tnew) = self.old.blocks[b], self.new.blocks[b]
        todo = [(len(olds), len(news), x, y) for x, y in zip(used(told), used(tnew))]
        todo += [(a, c, x, y) for a, c in anchors for x, y in zip(reads(olds[a]), reads(news[c]))]
        while todo:
            a, c, x, y = todo.pop()
            a, c = (next((k for k in range(at - 1, -1, -1) if target(insts[k]) == key), None)
                    for at, insts, key in ((a, olds, x), (c, news, y)))
            if None not in (a, c) and add(a, c):
                todo += [(a, c, x, y) for x, y in zip(reads(olds[a]), reads(news[c]))]

    def prepare(self, window, b, start):
        """An old register without a partner gets one that the old side wrote before the window and that the new program does not
        mention. The inputs of a window can be numbers of a format, so the samples have a value of each class."""
        window.terms.special = lambda w: float_ops.boundary(w, float_ops.FRACTION[w]) if w in float_ops.FRACTION else ()
        mentioned = {k for insts, term in self.new.blocks for i in insts for k in (target(i), *reads(i))} | {
            k for n in range(len(self.new.blocks)) for w, y, _ in self.phis(self.new, n) for k in [(w, y)]}
        written = [r for r in (target(i)[1] for i in self.old.blocks[b][0][:start]) if r < LOCATIONS]

        def spare(w, a, taken):
            return next((y for y in [*([a] if a in written else []), *written] if (w, y) not in mentioned and y not in taken), None)
        window.spare = spare

    def relate(self, window):
        window.guess(lambda side, k: self.known[side].get(k, (None,))[0])

    def recalled(self, side, b, inst):
        """The operand that an operation gives back, or the first result of two equal operations."""
        if side == "new" or not is_fp(inst):
            return set()
        return {(w, a) for u in self.units[b] if u["kind"] == "float" and u["wo"] == [target(inst)] for w, a, _ in u["ins"]}

    def conversion_row(self, b, at):
        i, j = self.table[b][at]
        return i is not None and (is_fp(self.old.blocks[b][0][i]) or target(self.old.blocks[b][0][i]) in self.arms) or j is not None and is_fp(self.new.blocks[b][0][j])

    def begin(self, b, end):
        """A conversion without a partner is one window. The code that no result needs has windows of its own, because its
        operands can have no relation."""
        start = end - 1
        while not self.conversion_row(b, end - 1) and start and self.free(b, start - 1) and not self.conversion_row(b, start - 1) \
                and self.unused(b, start - 1) == self.unused(b, end - 1):
            start -= 1
        return start

    def unused(self, b, at):
        i, j = self.table[b][at]
        return j is None and b not in self.joined and target(self.old.blocks[b][0][i]) not in self.live

    def window(self, b, start, end, needs):
        if not any(self.conversion_row(b, at) for at in range(start, end)):
            made = super().window(b, start, end, needs)
            if made is None:
                # A copy of a result that must be a constant of the new side: the step before the window gives the relation.
                self.registers, self.solved, kept = True, self.copies, self.solved
                try:
                    made = super().window(b, start, end, needs)
                finally:
                    self.registers, self.solved = False, kept
            return made
        if end - start > 1:
            return None
        olds, news = self.lists(b, start, end)
        if olds and news:
            fail("need-stronger-fact", "two readers need two different partners of one conversion")
        inst, = olds or news
        w, dst = target(inst)
        mates = sorted({n[2] if olds else n[1] for n in needs if (n[0], n[1 if olds else 2]) == (w, dst)})
        if olds:
            return [self.old_unit(b, self.table[b][start][0], inst, mates)]
        if mates:
            fail("need-stronger-fact", "the new side has a conversion without a partner")
        if (w, dst) in self.asked:
            operands, value = self.fresh[w, dst]
            values = [self.constant("new", *x) for x in operands]
            return [dict(kind="float", rule="newFold", old=0, new=1, ins=[], outs=[], ca=[], wo=[], wn=[(w, dst)],
                         cb=list(dict.fromkeys((*x, c) for x, c in zip(operands, values))), ln=[(w, dst, value)],
                         fields=dict(values=values, result=value))]
        return [dict(kind="newOnly", old=0, new=1, inst=inst, wo=[], wn=[(w, dst)], divisor=None)]

    def grow(self, b, start, end, trail):
        """Add the next instruction on each side, up to the next conversion. No window contains a conversion."""
        rows = self.table[b]
        if b not in self.joined and any(self.unused(b, at) for at in range(len(rows))):
            self.joined.add(b)      # The code without a use can be in the windows too.
            return
        first = start - 1 if start and not self.conversion_row(b, start - 1) else start
        last = end + 1 if end < len(rows) and not self.conversion_row(b, end) else end
        if (first, last) == (start, end) or any(self.conversion_row(b, at) for at in range(start, end)):
            fail("need-stronger-fact", f"no plan for the instructions between two conversions of block {b}")
        self.forced |= {(b, i) for i, j in rows[first:last] if None not in (i, j)}

    def old_unit(self, b, at, inst, mates):
        """The step of an old conversion. `mates` are the registers of the new side that must have its result."""
        operands, (w, dst) = reads(inst), target(inst)
        v, x = operands[0]
        unit = dict(kind="float", old=1, new=0, ins=[], outs=[(w, dst, y) for y in mates], ca=[], cb=[], wo=[(w, dst)], wn=[])
        if (w, dst) in self.arms:
            if not mates:
                return dict(kind="oldOnly", old=1, new=0, inst=inst, wo=[(w, dst)], wn=[])
            (_, c, _), *values = inst[2][3]
            condition, x = self.constant("old", 1, c), values[self.arms[w, dst] - 1][1]
            given = {} if condition is None else dict(value=condition)
            return dict(unit, rule="arms" if condition is None else "arm", ins=[(w, x, y) for y in mates],
                        ca=[(1, c, condition)] if given else [], fields=dict(given, mates=mates))
        if inst[0] in MARKS:
            n, c = self.zeros[w, dst]
            return dict(unit, rule="constantMark", ca=[(w, x, n)], cb=[(w, y, c) for y in mates], lo=[(w, dst, c)],
                        fields=dict(value=n, choice=int(n != c), result=c, mates=mates))
        if not mates and (b, dst) in self.via:
            return dict(unit, rule="extend", fields={})
        if not mates and (w, dst) not in self.folded or inst[0] == "rewrite" and not mates:
            return dict(kind="oldOnly", old=1, new=0, inst=inst, wo=[(w, dst)], wn=[])
        if inst[0] == "rewrite":
            fail("need-stronger-fact", "a rewrite without a rule has no partner with the same expression")
        if (b, dst) in self.via:
            fail("need-stronger-fact", "the new side also reads the extended value")
        above = self.old.blocks[b][0][:at]
        alone = {i for i, j in self.table[b] if j is None}
        values = [self.constant("old", *x) for x in operands]
        goals = {self.constant("new", w, y) for y in mates} or {self.folded.get((w, dst))}
        if None not in values and len(goals) == 1 and None not in goals:
            goal, = goals
            choice = next((k for k in choice_numbers(inst, values) if permitted(inst, values, k) == goal), None)
            if choice is not None:
                rule, names = dict(arith=("fold", ("left", "right")), wide=("foldWide", ("left", "right", "third"))).get(
                    "wide" if is_wide(inst) else inst[0], ("constant", ("value",)))
                return dict(unit, rule=rule, ca=list(dict.fromkeys((w, x, c) for (w, x), c in zip(operands, values))),
                            cb=[(w, y, goal) for y in mates], lo=[(w, dst, goal)],
                            fields=dict(zip(names, values), choice=choice, result=goal, mates=mates))
        if len(mates) == 1:
            y, = mates
            place = next((k for k, c in enumerate(values) if c is not None and neutral(inst, k, c)), None)
            if place is not None:
                return dict(unit, rule="keep" if place else "keepLeft", ins=[(*operands[1 - place], y)],
                            ca=[(*operands[place], values[place])], fields=dict(value=values[place], mate=y))
            if inst[0] == "wide" and (back := returned(inst, values)):
                rule, place = back
                others = zip(operands, values) if rule != "sameOperands" else ()
                return dict(unit, rule=rule, ins=[(*operands[place], y)], fields=dict(mate=y),
                            ca=[(*r, c) for k, (r, c) in enumerate(others) if k != place])
            source = next((k for k in range(at - 1, -1, -1) if target(above[k]) == (v, x)), None)
            if source in alone and is_fp(above[source]) and folds(above[source], inst):
                self.via.add((b, x))
                operand = above[source][-1]
                return dict(unit, rule="truncate", ins=[(w, operand, y)], fields=dict(operand=operand, mate=y))
            first = next((k for k, i in enumerate(above) if is_fp(i) and shape(i) == shape(inst) and reads(i) == operands), None)
            if first is not None and first not in alone:
                e = target(above[first])[1]
                return dict(unit, rule="twin", ins=[(w, e, y)], fields=dict(first=e, mate=y))
        fail("need-stronger-fact", f"no rule relates the result of a floating-point operation in block {b}")


def marked(a, b):
    """The two instructions stand for one flag, and the new one has no more results than the old one."""
    return a[0] in MARKS and b[0] in MARKS and covers(a, b) or a[0] == "rewrite" and described(a) and shape(a) == shape(b)


def reads_as(atom):
    """The width of a register operand, or the whole literal."""
    return atom[2] if atom[0] == "in" else atom


def used(term):
    """The registers that the end of a block reads, without the PHIs."""
    return term[2] if term[0] == "ret" else [(1, term[1])] if term[0] == "brcond" else []


def general(inst):
    """`shape`, with one name for two operations if the new side can replace the first one by the second one."""
    if inst[0] == "hole":
        return "hole", inst[1], inst[3]     # The new side can have fewer flags.
    if not is_wide(inst):
        return shape(inst)
    op, f, modes = float_wide.parts(inst)
    return "wide", float_wide.RELAXED.get(op, op), f.name, modes


def returned(inst, values):
    """The rule by which a site `wide` gives one of its operands back, and the position of the operand."""
    return float_wide.returned(*float_wide.parts(inst)[:2], inst[-3:], values)


def number_of(inst, values):
    """The result of a site for the constant operands if it is not a NaN and no environment can change it, else None."""
    if is_wide(inst):
        op, f, modes = float_wide.parts(inst)
        return float_wide.exact(op, f, values, modes)
    if inst[0] in MARKS or inst[0] == "rewrite":
        return None
    if inst[0] in MODED:
        modes, a, b = parts(inst)
        return None if a.is_nan(values[0]) else fixed(a, b, values[0], 0, modes)
    return float_arith.exact(inst, formats(inst), values)


def permitted(inst, values, k):
    """The result for the choice `k` that each environment has, or None: `FPOp.fixed` and `nanFixed` in GMIR/FPProgram.lean."""
    if is_conversion(inst):
        modes, a, b = parts(inst)
        return fixed(a, b, values[0], k, modes)
    if is_wide(inst):
        op, f, modes = float_wide.parts(inst)
        return float_wide.permitted(op, f, values, k, modes)
    return float_arith.permitted(inst, formats(inst), values, k)


def choice_numbers(inst, values):
    """Choice numbers that give each result of `permitted`."""
    if is_wide(inst):
        op, f, modes = float_wide.parts(inst)
        return float_wide.choices(op, f, values, modes)
    return range(6) if is_conversion(inst) else float_arith.choices(inst, formats(inst), values)


def neutral(inst, at, c):
    """`FPFormat.neutral`: with the constant `c` as operand `at`, the operation can return its other operand."""
    if inst[0] != "arith":
        return False
    f, = formats(inst)
    one = f.bias << f.frac
    return c == dict(add=f.signbit, mul=one).get(inst[1], -1) or at == 1 and c == dict(sub=0, div=one).get(inst[1], -1)


def folds(first, second):
    """`second` gives the operand of `first` back, and `region_float.trip` has a rule for each of them."""
    if not (is_conversion(first) and is_conversion(second)):
        return False
    (_, a, b), (_, c, d) = parts(first), parts(second)
    if (a, b) != (d, c) or None in (b, d) or a.width > b.width:
        return False
    try:
        return bool(trip(first) and trip(second))
    except ValueError:
        return False


def selected(graphs, attempt):
    """The first composition for a selection of the results of the flags of the old side (float_choice.py)."""
    sides, first = programs(graphs), None
    guarded = any(type(i[0]) is int and i[2][:2] == ("op", "G_SELECT") and i[2][3][1] == i[2][3][2]
                  for insts, _ in sides["old"].blocks for i in insts)
    candidates = float_choice.candidates(sides["old"], sides["new"])
    for apart, (selection, zeros), merge in itertools.product((False, True), candidates, (True, False)[:1 + guarded]):
        while True:
            try:
                return attempt(partial(FloatComposer, selection=selection, zeros=zeros, merge=merge, apart=apart))
            except Lonely as exc:
                # The new side has no such instruction. Its operand is one of its results.
                selection = [list(row) for row in selection]
                for b, k in exc.args[0]:
                    selection[b][k] = 0
            except Failure as exc:
                first = first or exc
                break
    raise first


# Symbolic runs. A value is POISON, an integer, a list of literals with the lowest bit first, or None if it is not known.
# The variable k is the literal 2*k, and its complement is 2*k+1. The variable 0 is false.


class Lost(Exception):
    """The run needs a bit that is not known. This says nothing about the program."""


def literals(value, w):
    return [value >> i & 1 for i in range(w)] if type(value) is int else value


def xor(x, y):
    if x > 1 and y > 1:
        return 0 if x == y else None
    a, b = min(x, y), max(x, y)
    return b ^ a


def both(x, y):
    return 0 if 0 in (x, y) else y if x == 1 else x if y == 1 or x == y else None


def either(x, y):
    return 1 if 1 in (x, y) else y if x == 0 else x if y == 0 or x == y else None


BITS = {"G_XOR": xor, "G_AND": both, "G_OR": either}


def symbolic(inst, regs):
    """The value of a deterministic instruction. `None` is a value that the test does not know."""
    w, _, expr = inst
    known = {k: v for k, v in regs.items() if v == POISON or type(v) is int}
    if all(k in known or k not in regs for k in reads(inst)):
        value = evaluate(inst, known)
        if value is None:
            raise Undefined
        return value
    if can_trap(inst):
        raise Lost

    def bits(atom):
        if atom[0] == "lit":
            return literals(int(atom[2], 16), atom[1])
        value = regs.get((atom[2], atom[1]), POISON)
        return None if value == POISON else literals(value, atom[2])
    if expr[0] == "in":
        return bits(expr)
    _, key, _, args = expr
    if key == "G_SELECT" and all(x[0] == "in" for x in args) and type(regs.get((args[0][2], args[0][1]))) is int:
        # `symArm`: nothing about the other operand is necessary.
        arm = args[1 if regs[args[0][2], args[0][1]] % 2 else 2]
        return regs.get((arm[2], arm[1]), POISON)
    first = bits(args[0])
    if first is None:
        return None
    if key in ("G_ZEXT", "G_TRUNC"):
        return (first + [0] * w)[:w]
    if key in ("G_SHL", "G_LSHR"):
        amount = int(args[1][2], 16) if args[1][0] == "lit" else regs.get((args[1][2], args[1][1]), POISON)
        if type(amount) is not int or amount >= w:
            return None
        return ([0] * amount + first)[:w] if key == "G_SHL" else first[amount:] + [0] * amount
    second = bits(args[1]) if key in BITS else None
    found = [BITS[key](x, y) for x, y in zip(first, second)] if second else [None]
    return None if None in found else found


class Undefined(Exception):
    """The instruction has immediate undefined behavior."""


def pattern(fresh, w, rule):
    """Literals with the bits of `rule`. The others are new variables."""
    return [2 * (fresh + i) if (bit := rule(i)) is None else bit for i in range(w)]


def mark_results(inst, value, coin):
    """`markAlts`: a hole gives its operand, because its flags alone permit nothing."""
    f, = formats(inst)
    if value == POISON or value is None or inst[0] == "hole":
        return [value]
    if type(value) is not int:
        return [value if all(x == 1 for x in value[f.frac - 1:f.width - 1]) else None]
    if value % f.signbit:
        return [value]
    return [value, value ^ f.signbit] if coin is None else [value ^ f.signbit * (coin & 1)]


def results(inst, values, fresh, coin):
    """`FPInst.alts`: the results of a site for its operands. With a choice number there is one for each reading of the open
    points."""
    if inst[0] in MARKS:
        return mark_results(inst, values[0], coin)
    if inst[0] == "rewrite":
        return [None]       # Nothing is known about a rewrite without a rule.
    kinds = formats(inst)
    a, f = kinds[0], kinds[-1]

    def quiet(i):
        return 1 if f.frac - 1 <= i < f.width - 1 else None

    def signaling(payload):
        return lambda i: payload >> i & 1 if i < f.frac - 1 else 0 if i < f.frac else 1 if i < f.width - 1 else None
    if POISON in values or None in values:
        return [POISON if POISON in values else None]
    if inst[0] in MODED:
        modes, _, b = parts(inst)
        if type(values[0]) is int and not a.is_nan(values[0]):
            return list(dict.fromkeys(y for n in (CHOICES if coin is None else (coin,)) for y in readings(a, b, values[0], n, modes)))
        # A NaN has the results of the default mode.
        inst = (inst[0].removesuffix("In"), *inst[1 + len(modes):])
    if inst[0] == "int" and type(values[0]) is not int:
        return [pattern(fresh, f.width, lambda i: None)]
    if is_wide(inst) and all(type(v) is int for v in values):
        # `outcomeAlts`: the results of each outcome.
        op, _, modes = float_wide.parts(inst)
        found = []
        for value in float_wide.selected(op, f, values, coin, modes):
            if value is not None:
                found.append(value)
            elif coin is not None:
                value = float_wide.nan_fixed(op, f, values, coin)
                found.append(pattern(fresh, f.width, quiet) if value is None else value)
            else:
                found += [pattern(fresh, f.width, quiet), *(pattern(fresh, f.width, signaling(p)) for q, p in float_arith.nans(
                    f, float_wide.nan_operands(op, f, values)) if not q)]
        return [v for k, v in enumerate(found) if v not in found[:k]]
    if all(type(v) is int for v in values):
        exact = float_arith.exact(inst, kinds, values)
        if exact is not None:
            return [exact]
        if coin is not None:
            found = float_arith.permitted(inst, kinds, values, coin)
            return [found if found is not None else None if inst[0] == "cast" else pattern(fresh, f.width, quiet)]
        if inst[0] == "canon":
            return [pattern(fresh, f.width, quiet)]
        return [pattern(fresh, f.width, quiet), *(
            pattern(fresh, f.width, signaling(p)) for q, p in float_arith.inputs(inst, kinds, values) if not q)]

    def silent(v):
        """`quietOperand`: no signaling NaN. A symbolic operand is a quiet NaN."""
        return (not a.is_nan(v) or a.quiet(v) == 1) if type(v) is int else all(x == 1 for x in v[a.frac - 1:a.width - 1])
    if inst[0] == "wideIn":
        return [pattern(fresh, f.width, lambda i: None)]
    if inst[0] == "wide" and inst[1] != "fma" and all(map(silent, values)):
        # `FPWide.silentAlts`: a symbolic operand is a quiet NaN, so at most one operand is a number.
        numbers = [v for v in values[:2] if type(v) is int and not a.is_nan(v)]
        if len(numbers) == 1 and float_wide.RULES[inst[1]] != "propagate":
            return numbers
        if len(numbers) == 2:
            return [pattern(fresh, f.width, lambda i: None)]
    if all(map(silent, values)):
        if inst[0] != "canon" and coin is not None and coin >> 1 & 3 == 0:
            return [f.nan(coin & 1, 1, 0)]
        return [pattern(fresh, f.width, quiet)]
    return [pattern(fresh, f.width, lambda i: None)]


def operands_of(inst, regs):
    return [regs.get(r, POISON) for r in reads(inst)]


def choices(inst, regs, fresh, coin):
    """`choiceAlts`: the results of a site of GMIR/Choice.lean."""
    w = target(inst)[0]
    # `anyAlts`: one bit has its two values as separate results.
    anything = [coin % (1 << w)] if coin is not None else [0, 1] if w == 1 else [pattern(fresh, w, lambda i: None)]
    if inst[0] == "pick":
        return anything
    if inst[0] == "freeze":
        value = regs.get((w, inst[3]), POISON)
        return anything if value == POISON else [pattern(fresh, w, lambda i: None) if value is None else value]
    if inst[0] == "anyext":
        v, value = inst[1], regs.get((inst[1], inst[4]), POISON)
        if value == POISON or value is None:
            return [value]
        low = literals(value, v)
        return [pattern(fresh, w, lambda i: low[i] if i < v else None if coin is None else coin >> i & 1)]
    flag = regs.get((1, inst[4]), POISON)
    if type(flag) is not int:
        return [None]
    return anything if flag else [regs.get((w, inst[3]), POISON)]


def ending(term, regs):
    """("next", block, registers), ("undefined",) or ("returns", tag, values)."""
    if term[0] == "ret":
        return "returns", term[1], [(w, r, regs.get((w, r), POISON)) for w, r in term[2]]
    if term[0] == "br":
        to, phis = term[1:]
    else:
        condition = regs.get((1, term[1]), POISON)
        if condition == POISON:
            return ("undefined",)
        if type(condition) is not int:
            raise Lost
        to, phis = term[2:4] if condition else term[4:6]
    return "next", to, {**regs, **{target(i): symbolic(i, regs) for i in phis}}


def one_run(program, entry, choose, limit):
    """The executions of the new side for one list of choice numbers: (choice numbers, [(end, next variable)]).

    The readings of the open points can give two results of one site. The list of choice numbers must fit each of them, so all
    executions go through the same blocks.
    """
    path, ends, todo, spent = [], [], [(0, 0, 0, dict(entry), 1)], 0
    while todo:
        step, at, k, regs, fresh = todo.pop()
        spent += 1
        if spent > limit * 16 or step >= limit:
            raise Lost
        if step == len(path):
            path.append((at, []))
        if path[step][0] != at:
            raise Lost
        (insts, term), coins = program.blocks[at], path[step][1]
        if k == len(insts):
            end = ending(term, regs)
            if end[0] == "next":
                todo.append((step + 1, end[1], 0, end[2], fresh))
            else:
                ends.append((end, fresh))
            continue
        inst = insts[k]
        if k == len(coins):
            coins.append(choose(inst) if is_site(inst) else 0)
        if not is_site(inst):
            try:
                todo.append((step, at, k + 1, {**regs, target(inst): symbolic(inst, regs)}, fresh))
            except Undefined:
                ends.append((("undefined",), fresh))
            continue
        some = results(inst, operands_of(inst, regs), fresh, coins[k]) if is_fp(inst) else choices(inst, regs, fresh, coins[k])
        todo += [(step, at, k + 1, {**regs, target(inst): v}, fresh + target(inst)[0]) for v in some]
    return [coins for _, coins in path], ends


def excludes(program, entry, end, fresh, limit):
    """The number of blocks of the longest old execution if none of them permits `end`, else None."""
    todo, longest, spent = [(0, 0, dict(entry), fresh, 1)], 0, 0
    while todo:
        at, k, regs, fresh, depth = todo.pop()
        spent += 1
        if spent > limit or depth > limit:
            return None
        insts, term = program.blocks[at]
        if k == len(insts):
            found = ending(term, regs)
            if found[0] == "next":
                todo.append((found[1], 0, found[2], fresh, depth + 1))
            elif not clash(found, end):
                return None
            longest = max(longest, depth)
            continue
        inst = insts[k]
        if not is_site(inst):
            try:
                todo.append((at, k + 1, {**regs, target(inst): symbolic(inst, regs)}, fresh, depth))
            except Undefined:
                return None
            continue
        some = results(inst, operands_of(inst, regs), fresh, None) if is_fp(inst) else choices(inst, regs, fresh, None)
        todo += [(at, k + 1, {**regs, target(inst): v}, fresh + target(inst)[0], depth) for v in some]
    return longest


def clash(old, new):
    """`SEnd.clash`: no values of the variables let the new end refine the old one."""
    if old[0] == "undefined":
        return False
    if new[0] == "undefined" or old[1] != new[1] or len(old[2]) != len(new[2]):
        return True
    needs = {0: 0}
    for (w, r, x), (v, s, y) in zip(old[2], new[2]):
        # A virtual register is visible only by its position.
        if w != v or max(r, LOCATIONS - 1) != max(s, LOCATIONS - 1):
            return True
        if x == POISON or x is None or y is None:
            continue
        if y == POISON:
            return True
        for a, b in zip(literals(x, w), literals(y, w)):
            if min(a, b) > 1:
                continue
            constant, other = (b, a) if b < 2 else (a, b)
            if needs.setdefault(other >> 1, constant ^ other & 1) != constant ^ other & 1:
                return True
    return False


def special(w, conversions, rng):
    """Patterns that separate NaN results: the boundary values of the formats, also in the low bits of a wider input.
    For the conversion of an integer: the first integers that the format does not have, and the limits of the integer type."""
    found, late = [], []
    for v, frac in sorted({(inst[2], FORMATS[inst[3]].frac) for inst in conversions if inst[0] == "int"}):
        if v <= w:
            found += [x % (1 << v) for k in (frac + 1, frac + 2) for x in ((1 << k) + 1, (1 << k) + 3, -(1 << k) - 1)]
            found += [(1 << v) - 1, 1 << v - 1, (1 << v - 1) - 1]
            if v > 24 > frac:
                # Above the point between two results, by less than binary32 has: a second rounding gives another result.
                found.append(1 << 24 | 1 << 23 - frac | 1)
    for f in sorted({f for inst in conversions for f in formats(inst)}):
        if f.width > w:
            continue
        for sign in (0, 1):
            found += [f.nan(sign, 0, 1), f.nan(sign, 1, 1), f.nan(sign, 1, 0), f.nan(sign, 0, rng.getrandbits(f.frac - 1) | 1),
                      f.top << f.frac | sign << f.width - 1, 1 | sign << f.width - 1, sign << f.width - 1,
                      f.bias << f.frac | sign << f.width - 1]
            # The boundaries of a denormal mode: the largest subnormal and the least normal number.
            late += [(1 << f.frac) - 1 | sign << f.width - 1, 1 << f.frac | sign << f.width - 1]
        # The point between 1 and the next value of a narrower format, and its two neighbors: two roundings are not one.
        for frac in sorted({g.frac for g in FORMATS.values() if g.frac < f.frac}):
            middle = f.bias << f.frac | 1 << f.frac - frac - 1
            found += [middle, middle + 1, middle - 1]
        # The value below 1. A narrower format rounds it to 1, and an integer has 0.
        found.append((f.bias << f.frac) - 1)
    for a, *rest in map(formats, conversions):
        b = rest[0] if rest else a
        if a and b.width < a.width <= w:
            # The operands with a subnormal result.
            late += [cast_value(b, a, x | sign * b.signbit) for x in (1, (1 << b.frac) - 1) for sign in (0, 1)]
    return list(dict.fromkeys(found + late))


def fusion_entries(sites, inputs):
    """Entry states that separate one rounding from two, if a function has G_FMA and three inputs of its width.

    `(1 + u) * (1 - u) - 1` is `-u * u`, and the product rounds to 1. With `1 + u` two times the product is above its rounded value.
    """
    found = []
    for f in sorted({FORMATS[i[2]] for i in sites if i[:2] == ("wide", "fma")}):
        one = f.bias << f.frac
        rows = [(one + 1, one - 2, one | f.signbit), (one + 1, one + 1, one + 2 | f.signbit), (one + 1, one - 1, one | f.signbit)]
        names = [name for name, w in inputs if w >= f.width]
        if len(names) == 3:
            found += [dict(zip(names, order)) for row in rows for order in dict.fromkeys(itertools.permutations(row))]
    return found


def find_refutation(source, target_program, inputs, *, count=64, limit=2000):
    """Search `inputs` and `ends` for `region_program.render_refutation`, or return None. The result is a candidate."""
    def numbers(inst):
        """The sign and the case of a NaN result, for the NaN of each operand."""
        if inst[0] in MARKS or inst[0] == "rewrite":
            return range(2 if inst[0] == "flip" else 1)     # Nothing is known about the other results.
        if inst[0] in ("int", "canon", "canonIn"):
            return range(1 if inst[0] == "int" else 2)
        # A minimum or maximum operation has its second operand two times.
        count = {"arith": 2}.get(inst[0], (3 if float_wide.parts(inst)[0] == "fma" else 2) if is_wide(inst) else 1)
        return [*range(6), *(8 * k + 2 * case + s for k in range(1, count) for case in (1, 2) for s in (0, 1))]
    rng, inputs = random.Random(1), sorted(inputs)
    widths = dict(inputs)
    sites = [i for p in (source, target_program) for insts, _ in p.blocks for i in insts if is_fp(i)]
    # The unchanged NaN of the second and of the third operand.
    late = [n for n in (12, 20) if any(n in numbers(i) for i in sites)]
    lists = [special(w, sites, rng) or [0] for _, w in inputs]
    fusions = fusion_entries(sites, inputs)
    same = [dict(zip(widths, row)) for row in itertools.islice(itertools.zip_longest(*lists, fillvalue=0), 128)] if inputs else [{}]
    mixed = [{name: rng.choice(values) for (name, _), values in zip(inputs, lists)} for _ in range(count if len(inputs) > 1 else 0)]

    def corner(inst):
        if is_fp(inst):
            # The bits above those of a NaN: a NaN or a number of the minimum or the maximum, and the flush of its result.
            bits = 0 if not is_wide(inst) or float_wide.parts(inst)[0] == "fma" else 1 + (inst[0] == "wideIn")
            high = rng.getrandbits(bits) << formats(inst)[0].coins if bits else 0
            some = numbers(inst)
            return high | some[rng.randrange(len(some))]
        w = target(inst)[0]
        if float_choice.is_pick(inst) and inst in unknown:
            return 0
        return rng.choice((0, 1, (1 << w) - 1, 1 << w - 1, rng.getrandbits(w)))
    fixed_choices = [lambda inst, k=k: k if is_fp(inst) and inst[0] not in ("int", "rewrite", *MARKS) else 0 for k in (0, 1, 2, 4, 3, *late)]
    # One result that a rewrite flag of the new side permits, or the other sign of its zeros.
    new = [i for insts, _ in target_program.blocks for i in insts]
    # The choice of a rewrite without a rule stays 0: nothing is known about its result.
    unknown = {i for insts, _ in target_program.blocks for i in float_choice.unknown_picks(insts)}
    if any(float_choice.is_pick(i) and i not in unknown for i in new):
        fixed_choices += [lambda inst: int(float_choice.is_pick(inst) and inst not in unknown)]
    if any(i[0] == "flip" for i in new):
        fixed_choices += [lambda inst: int(inst[0] == "flip")]
    for given in itertools.chain(fusions, same, mixed, entry_states(inputs, count, rng)):
        entry = {(widths[name], location(name)): value for name, value in given.items()}
        for choose in [*fixed_choices, *[corner] * 12]:
            try:
                coins, ends = one_run(target_program, entry, choose, limit)
                fuels = [excludes(source, entry, end, fresh, limit) for end, fresh in ends]
            except (Lost, Exhausted):
                continue
            kinds = {end[0] for end, _ in ends}
            if all(fuels) and len(kinds) == 1:
                return given, dict(old=dict(kind="returns", fuel=max(fuels), every=True), new=dict(kind=kinds.pop(), coins=coins))
    return None
