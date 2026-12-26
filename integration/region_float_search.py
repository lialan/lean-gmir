"""Search for proofs and counterexamples of functions with floating-point conversions and arithmetic (Phase 2.9, A2, A3, B2,
B3 and C1).
Untrusted.

`FloatComposer` finds the steps of a composition. It pairs the sites of the two sides by the value that they compute, and it
gives each other site one of the rules of `region_float.RULES`. The windows between them come from region_plan.py.

`refute_constants` runs both programs with symbolic bits, as `FPProgram.refutes` in GMIR/FPRefute.lean does. Its result is a
candidate: the Lean kernel decides.
"""
import bisect
from functools import partial

import float_arith
import float_choice
import float_wide
from float_format import CHOICES, fixed
from float_wide import is_wide
from region_choice import Exhausted, is_site
from region_compose import Failure, fail, literal, reads
from region_core.exec import POISON, Unsupported as NotExecutable
from region_float import MARKS, covers, described, formats, is_conversion, is_fp, parts, relaxes, shape, trip
from region_plan import Logic, PlannedComposer, constant_result
from region_program import LOCATIONS, can_trap, programs, target
from region_unread import unread


MODED = ("castIn", "canonIn")


class Lonely(Exception):
    """Some instructions of the old side that stand for a flag have no partner: their positions in `args[0]`."""


class FloatComposer(PlannedComposer):
    """A composition with sites of conversions and arithmetic.

    `selection` selects results of the choices for the flags of the old side, and `zeros` those of `nsz` for a constant. With
    `merge`, a G_SELECT between one register and itself is a step of its own. A value flag is such a G_SELECT. Without `merge` it
    belongs to a window, so that a statement can use the condition of the flag. With `apart`, two operations on constants with one
    result are no pair, so each one is a step with its own constants."""

    def __init__(self, graphs, coverage, instances, selection=None, zeros=(), merge=True, apart=False, models=None):
        self.models = models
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
        """Index congruent operations and the results of applicable FP rules.

        Each matched step still requires its input relation and site rule.
        """
        known, found = self.known[side], []

        def number(*key):
            return table.setdefault(key, len(table))

        def constant(w, value):
            return number("literal", w, format(value, f"0{(w + 3) // 4}x"))

        def value(w, r):
            return known.get((w, r)) or (number("register", w, r), None)
        blocks = (self.old if side == "old" else self.new).blocks
        idle = set(unread(blocks))
        for insts, _ in blocks:
            row, picks = [], 0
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
                    if above and inst[0] in ("canon", "canonIn") and shape(above[0]) == shape(inst):
                        kept = sources[0]
                    if side == "old" and kept:
                        if above and folds(above[0], inst):
                            self.given.add(target(above[0]))
                        row.append(key)
                        known[w, dst] = kept
                        continue
                elif inst[0] == "pick" and dst not in idle:
                    # Pair read picks by occurrence. Unread sites keep their
                    # own keys and rows without shifting later shared uses.
                    key = number("pick", w, len(found), picks)
                    picks += 1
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

    def fold(self):
        """Solve jointly for constant results, including their integer users."""
        found = joint_fold(self.old.blocks, self.new.blocks, self.zeros, self.models)
        results = found[0] if found else {k: v for k, (_, v) in self.exacts(self.old, singles=True).items()}
        # Dead arms need no constant premise for a result discarded by the selection.
        self.folded = {k: v for k, v in results.items() if k in self.live}

    def exacts(self, prog, singles=False):
        """The operations on constants with one number as their result: register -> (operands, result)."""
        known, found = {}, {}
        for insts, _ in prog.blocks:
            for inst in insts:
                key, value = target(inst), literal(inst)
                if prog is self.old and key in self.zeros:
                    value = self.zeros[key][1]
                eligible = is_fp(inst) and inst[0] not in (*MARKS, "rewrite")
                if eligible and all(x in known for x in reads(inst)) and key[1] < LOCATIONS:
                    args = [known[x] for x in reads(inst)]
                    if singles:
                        results = fixed_results(inst, args)
                        value = next(iter(results)) if len(results) == 1 else None
                    else:
                        value = number_of(inst, args)
                    if value is not None:
                        found[key] = reads(inst), value
                known.pop(key, None)
                if value is not None:
                    known[key] = value
        return found

    def arrange(self):
        self.folded, self.single, self.lone, self.asked, self.joined = {}, set(), set(), set(), set()
        self.given = set()  # Extensions eliminated by a later truncation have lower pairing priority.
        self.live = float_choice.live(self.old.blocks, self.merge)[0]
        self.fresh = self.exacts(self.new)
        if self.pair_inputs:
            self.fold()
        self.exact = self.exacts(self.old)
        self.folded |= {key: value for key, (_, value) in self.exact.items()}
        self.known, table = dict(old={}, new={}), {}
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
            # Congruence between distinct destinations loses the individual
            # literal facts needed by a subsequent constant fold.
            if self.pair_inputs and literal(olds[a]) is not None and target(olds[a]) != target(news[c]):
                return False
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
                        wanted and target(olds[a]) not in self.live, wanted and is_fp(olds[a]) and shape(olds[a]) != shape(inst),
                        wanted and target(olds[a]) in self.given)))
        if self.pair_inputs:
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
        mention."""
        mentioned = {k for insts, term in self.new.blocks for i in insts for k in (target(i), *reads(i))} | {
            k for n in range(len(self.new.blocks)) for w, y, _ in self.phis(self.new, n) for k in [(w, y)]}
        written = [r for r in (target(i)[1] for i in self.old.blocks[b][0][:start]) if r < LOCATIONS]

        def spare(w, a, taken):
            return next((y for y in [*([a] if a in written else []), *written] if (w, y) not in mentioned and y not in taken), None)
        window.spare = spare

    def relate(self, window):
        window.pair_outside(lambda side, k: self.known[side].get(k, (None,))[0])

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
            choice = fixed_results(inst, values).get(goal)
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
            if inst[0] in ("canon", "canonIn") and source is not None and source not in alone and \
                    is_fp(above[source]) and shape(above[source]) == shape(inst):
                return dict(unit, rule="recanon", ins=[(w, x, y)], fields=dict(operand=above[source][-1], mate=y))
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
    if inst[0] == "wideIn":
        return None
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
        if a.is_nan(values[0]):
            return None
        # FPOp.every covers every denormal reading, including both flush choices.
        results = {fixed(a, b, values[0], k, modes) for k in CHOICES}
        return results.pop() if len(results) == 1 else None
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
    if is_conversion(inst):
        _, a, _ = parts(inst)
        # castAt_mod covers both flush bits. For a NaN, FPOp.fixed has
        # default, quieted and carried payloads, each with either sign.
        # The extra-payload case has no environment-independent result.
        return range(3 * 2) if a.is_nan(values[0]) else CHOICES
    return float_arith.choices(inst, formats(inst), values)


def fixed_results(inst, values):
    """The inverse relation of FPOp.fixed on constant operands."""
    found = {}
    for k in choice_numbers(inst, values):
        if (v := permitted(inst, values, k)) is not None:
            found.setdefault(v, k)
    return found


class Fold(Logic):
    """Solve for source selectors shared by all uses. Only selectors have group -1."""

    def __init__(self):
        super().__init__()
        self.opaque, self.folds, self.picks, self.flips = {}, {}, {}, {}
        self.valid = 1

    def term(self, w, key):
        """A structural equality obligation, universally quantified over its value."""
        if key not in self.opaque:
            self.opaque[key] = self.fresh(w, False)
        return self.opaque[key]

    def closed(self, word):
        return all(key.group == -1 for key in self.support([word[0], *word[1]]))

    def transfer(self, w, op, words, trapping):
        """Share an opaque result only for the same typed operation and operand words."""
        form = ("op", w, op, words)
        if not trapping and form not in self.opaque:
            start = len(self.nodes)
            try:
                return self.operation(w, op, words)
            except NotExecutable:
                pass
            except (Exhausted, RecursionError):
                # Discard only this transfer's unfinished diagram. Cached edges
                # can refer to those nodes, so recompute them on demand.
                for row in self.nodes[start:]:
                    del self.unique[row]
                del self.nodes[start:]
                self.cache.clear()
        return self.term(w, form)

    def site(self, inst, args):
        """Lift fixed_results over the reduced diagrams of the operands.

        Split only at selector nodes. Shared operands take the same cofactor.
        Each leaf is the inverse relation of one operation on constants.
        """
        w, _ = key = target(inst)
        cache = {}

        def image(words):
            if words in cache:
                return cache[words]
            if len(cache) >= self.limit:
                raise Exhausted("floating-point operand diagram limit")
            top = min((self.nodes[n][0] for xs in words for n in xs if n > 1), default=None)
            if top is None:
                values = [sum(bit << i for i, bit in enumerate(xs)) for xs in words]
                result = dict.fromkeys(fixed_results(inst, values), 1)
            else:
                bit = self.node(top, 0, 1)
                result = {}
                for branch, guard in ((1, self.neg(bit)), (2, bit)):
                    reduced = tuple(tuple(self.nodes[n][branch] if n > 1 and self.nodes[n][0] == top else n
                                          for n in xs) for xs in words)
                    for v, g in image(reduced).items():
                        result[v] = self.either(result.get(v, 0), self.both(guard, g))
            cache[words] = result
            return result

        images = image(tuple(bits for _, bits in args))
        if not images:
            return self.fresh(w, False)
        ok = self.all(x[0] for x in args)
        selector = self.fresh((len(images) - 1).bit_length(), group=-1)
        word, legal = self.lit(w, None), 0
        for index, (value, guard) in enumerate(images.items()):
            chosen = self.equal(selector[1], self.lit(len(selector[1]), index)[1])
            legal = self.either(legal, self.both(chosen, guard))
            word = self.mux(chosen, self.lit(w, value), word)
        self.valid = self.both(self.valid, self.either(self.neg(ok), legal))
        self.folds[key] = ok, word[1]
        return self.folds[key]

    def block(self, body, old, zeros, b):
        regs, counts = {}, {}

        def paired(width, form):
            # Pair occurrences in instruction order. Distinct sites keep independent choices.
            counts[form] = counts.get(form, 0) + 1
            return self.term(width, (b, form, counts[form]))

        # No proof rule selects an unmatched rewrite. Its ordinary arm is available.
        rewrites = {target(i) for i in body if i[0] == "rewrite"}
        ordinary = {reads(i)[0] for i in body if not is_site(i) and i[2][:2] == ("op", "G_SELECT")
                    and len(reads(i)) == 3 and reads(i)[1] in rewrites}

        def get(key):
            if key in regs:
                return regs[key]
            return self.term(key[0], ("input", b, key))

        for k, inst in enumerate(body):
            w, r = key = target(inst)
            args = tuple(map(get, reads(inst)))
            if old and key in zeros:
                original, result = zeros[key]
                ok, bits = args[0]
                self.valid = self.all((self.valid, ok, self.equal(bits, self.lit(w, original)[1])))
                value = self.lit(w, result)
            elif old and float_choice.is_pick(inst):
                value = self.lit(1, 0) if key in ordinary else self.fresh(1, group=-1)
                self.picks[b, k] = value
            elif old and inst[0] in MARKS:
                value, = args
                if inst[0] == "flip" and self.closed(value):
                    ok, bits = value
                    flip = self.both(self.fresh(1, group=-1)[1][0], self.neg(self.any(bits[:-1])))
                    value = ok, (*bits[:-1], self.xor(bits[-1], flip))
                    self.flips[key] = args[0], value
            elif inst[0] == "anyext":
                (ok, bits), = args
                high = paired(w - len(bits), ("extension", w, len(bits)))[1]
                value = ok, bits + high
            elif is_fp(inst) and inst[0] not in (*MARKS, "rewrite"):
                if old and r < LOCATIONS and all(map(self.closed, args)):
                    value = self.site(inst, args)
                elif inst[0] not in MODED and all(ok == 1 and max(bits) < 2 for ok, bits in args):
                    exact = number_of(inst, [sum(bit << i for i, bit in enumerate(xs)) for _, xs in args])
                    value = self.lit(w, exact) if exact is not None else self.fresh(w, False)
                else:
                    value = paired(w, (shape(inst), *args))
            elif is_site(inst):
                value = paired(w, (inst, *args))
            elif inst[2][0] == "op":
                _, op, _, atoms = inst[2]
                words = tuple(self.lit(a[1], int(a[2], 16)) if a[0] == "lit" else get((a[2], a[1])) for a in atoms)
                value = self.transfer(w, op, words, can_trap(inst))
            else:
                value = args[0] if args else self.lit(w, literal(inst))
            regs[key] = value
        return get


def joint_fold(old, new, zeros, models):
    """Reuse a diagram solution only for exactly the same selected programs and zero signs."""
    if models is None:
        return fold_model(old, new, zeros)
    key = repr((old, new, sorted(zeros.items())))
    if key not in models:
        models[key] = fold_model(old, new, zeros)
    return models[key]


def fold_model(old, new, zeros=()):
    """One model of all paired return obligations, or no proposal."""
    if len(old) != len(new):
        return None
    logic = Fold()
    try:
        for b, ((olds, a), (news, c)) in enumerate(zip(old, new)):
            left, right = logic.block(olds, True, zeros, b), logic.block(news, False, {}, b)
            if a[0] != c[0]:
                return None
            if a[0] == "ret":
                if len(a[2]) != len(c[2]):
                    return None
                for x, y in zip(a[2], c[2]):
                    if x[0] != y[0]:
                        return None
                    mismatch = logic.differs(left(tuple(x)), right(tuple(y)))
                    logic.valid = logic.both(logic.valid, logic.neg(mismatch))
        inputs = {key for key in logic.support([logic.valid]) if key.group != -1}
        model = logic.model(logic.forall(inputs, logic.valid))
    except (NotExecutable, Exhausted, RecursionError):
        return None
    if model is None:
        return None
    selection = [[None] * len(body) for body, _ in old]
    for (b, k), word in logic.picks.items():
        selection[b][k] = model(word)
    signs = {key: (model(x), model(y)) for key, (x, y) in logic.flips.items() if model(x) is not None}
    return {key: model(word) for key, word in logic.folds.items() if model(word) is not None}, selection, signs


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


def literal_arms(old, new, results, selection):
    """Match a folded alternative directly to a literal of the target.
    The selected program still needs the fold and arm premises.
    """
    literals = {(target(i)[0], literal(i)) for body, _ in new for i in body if literal(i) is not None}
    chosen = [list(row) for row in selection]
    for row, (body, _) in zip(chosen, old):
        picks, folded = {}, dict(results)
        for k, inst in enumerate(body):
            if float_choice.is_pick(inst):
                picks[target(inst)] = k
            if inst[0] == "hole":
                source, = reads(inst)
                folded[target(inst)] = folded.get(source)
            if is_site(inst) or inst[2][:2] != ("op", "G_SELECT") or len(reads(inst)) != 3:
                continue
            cond, yes, _ = reads(inst)
            if cond in picks and (yes[0], folded.get(yes)) in literals:
                row[picks[cond]] = 1
    return chosen


class SelectComposer(PlannedComposer):
    """A shared deterministic prefix followed by constant expressions under one i1."""

    @staticmethod
    def arms(body, condition):
        # Propagate a pair of constants through each definition. The kernel also
        # checks poison, every FP choice and all assignments to other registers.
        values = [{(1, condition): bit} for bit in (0, 1)]
        for inst in body:
            operands = reads(inst)
            if can_trap(inst) or any(key not in values[0] for key in operands):
                fail("need-stronger-fact", "open operand or trap in FP select")
            for known in values:
                if is_fp(inst):
                    result = number_of(inst, [known[x] for x in operands])
                elif is_site(inst):
                    result = None
                elif inst[2][0] == "op":
                    result = constant_result(inst, known)
                else:
                    result = known[operands[0]] if operands else literal(inst)
                if type(result) is not int:
                    fail("need-stronger-fact", "no unique constant on an FP select arm")
                known[target(inst)] = result
        return values

    def arrange(self):
        old, new = self.old.blocks[0][0], self.new.blocks[0][0]
        prefix = []
        for a, b in zip(old, new):
            if a != b or is_site(a) or a[2][:2] == ("op", "G_SELECT"):
                break
            prefix.append(a)
        while prefix and literal(prefix[-1]) is not None:
            prefix.pop()
        old, new = old[len(prefix):], new[len(prefix):]
        if not prefix or target(prefix[-1])[0] != 1 or not any(map(is_fp, old)):
            fail("try-other-cut", "no shared condition for FP select")
        condition = target(prefix[-1])[1]
        outs = sorted(self.ending(0, []))
        if not outs:
            fail("try-other-cut", "no observed FP select result")
        left, right = self.arms(old, condition), self.arms(new, condition)
        if any((w, a) not in x or x[w, a] != y.get((w, b)) for x, y in zip(left, right) for w, a, b in outs):
            fail("need-stronger-fact", "different FP select arms")
        units = [dict(kind="shared", old=1, new=1, inst=i) for i in prefix]
        units.append(dict(kind="float", rule="selectFold", old=len(old), new=len(new),
                          ins=[(1, condition, condition)], outs=outs, ca=[], cb=[],
                          wo=list(map(target, old)), wn=list(map(target, new)),
                          fields=dict(condition=condition, outs=list(map(list, outs)))))
        return [units]


def selected(graphs, attempt):
    """The first composition for a selection of the results of the flags of the old side (float_choice.py)."""
    sides, first = programs(graphs), None
    guarded = any(type(i[0]) is int and i[2][:2] == ("op", "G_SELECT") and i[2][3][1] == i[2][3][2]
                  for insts, _ in sides["old"].blocks for i in insts)
    models = {}
    candidates = float_choice.candidates(sides["old"], sides["new"])

    if any(i[0] in MARKS for body, _ in sides["old"].blocks for i in body):
        found = joint_fold(sides["old"].blocks, sides["new"].blocks, {}, models)
        if found:
            direct = literal_arms(sides["old"].blocks, sides["new"].blocks, *found[:2])
            for candidate in (found[1:], (direct, found[2])):
                if candidate not in candidates:
                    candidates.append(candidate)

    def plans():
        for apart in (False, True):
            for selection, zeros in candidates:
                yield apart, selection, zeros, True
                if guarded:
                    yield apart, selection, zeros, False

    for apart, selection, zeros, merge in plans():
        while True:
            try:
                return attempt(partial(FloatComposer, selection=selection, zeros=zeros, merge=merge, apart=apart, models=models))
            except Lonely as exc:
                # The new side has no such instruction. Its operand is one of its results.
                selection = [list(row) for row in selection]
                for b, k in exc.args[0]:
                    selection[b][k] = 0
            except Failure as exc:
                first = first or exc
                break
    if all(len(p.blocks) == 1 and p.blocks[0][1][0] == "ret" and
           any(not is_site(i) and i[2][:2] == ("op", "G_SELECT") for i in p.blocks[0][0]) for p in sides.values()):
        try:
            return attempt(SelectComposer)
        except (Failure, Exhausted, RecursionError):
            pass
    raise first


def literals(value, w):
    return [value >> i & 1 for i in range(w)] if type(value) is int else value


def results(inst, values, fresh, coin):
    """Expose the FloatSolve site relation in the literal notation of FPInst tests."""
    from symbolic_bits import Circuit, bits, value
    from symbolic_float_sites import alternatives

    if POISON in values:
        return [POISON]
    a, f = formats(inst)[0], formats(inst)[-1]
    operands = [bits(a.width, v) for v in values]
    selector = None if coin is None else bits(f.coins + 2, coin)
    out = []
    for guard, word in alternatives(Circuit(), inst, operands, selector):
        if guard == 1:
            if word is None:
                out.append(None)
            elif any(isinstance(b, tuple) for b in word):
                out.append([2 * (fresh + i) if isinstance(b, tuple) else int(b == 1) for i, b in enumerate(word)])
            else:
                out.append(value({1}, word))
    return out


def refute_constants(source, target, inputs, required=()):
    """Return only a candidate. The caller checks both original programs."""
    import symbolic
    from symbolic_float import solve

    def query():
        found = solve(source, target, inputs, 50000, required)
        if found and not source.CHOICES:
            given, ends = found
            found = given, {s: dict(kind=ends[s]["kind"], fuel=len(p.blocks)) for s, p in (("old", source), ("new", target))}
        return dict(status="candidate" if found else "none", found=found)

    answer = symbolic.attempt(query)
    return answer.get("found")
