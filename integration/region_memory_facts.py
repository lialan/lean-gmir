"""Changed calculations that are right only in their place, in a function with memory. Untrusted search.

region_facts.py does this for a function without memory. Here the same local statement (`Context.rule` in GMIR/Facts.lean)
has its old side in equations of the old program: the definitions of the old values, and the conditions of the branches on
the path. An extending load is a load and an ordinary extension, so the equation of the extension gives the range of a loaded
value to the statement. A loaded value itself has no equation, and it is a free input.

`propose` gives one statement for each changed region that `Planner.region` can not use. A region can have code of several
blocks, and a changed operand of a store can have no region. So `propose` also follows the planner: if a block has no proof,
each pair of values that an effect or the end of this block needs is one more statement (`demands`), and the planner tries
again as if it had a proof. An earlier block whose stores leave a difference can be the reason (`places`). With the certificates, `Proposal.close` gives the document of region_memory_search.py. `MemorySim.contextual` in GMIR/MemoryContext.lean needs each equation and each
condition in the memory relation at that point, and the kernel decides it. This module gives no verdict.
"""
from region_core import evidence

import region_memory_search as search
from region_choice import is_site
from region_compose import literal
from region_facts import Available, Expressions
from region_program import can_trap


def masked(planner):
    """The blocks of the old side for `Available`. An access writes a value without an equation, or an unused register."""
    unused = planner.kill
    blocks = []
    for insts, term in planner.old.blocks:
        rows = []
        for inst in insts:
            if inst[0] == "access":
                x, unused = search.defined(inst) or (1, unused), unused + 1
                inst = "pick", *x
            rows.append(inst)
        blocks.append((rows, term))
    return blocks


def constants(prog):
    """Register -> (value, block, position) of each constant."""
    return {(i[0], i[1]): (literal(i), b, k) for b, (insts, _) in enumerate(prog.blocks) for k, i in enumerate(insts)
            if not is_site(i) and literal(i) is not None}


def demands(planner, b, pairs):
    """The pairs of values (width, old, new) that the block `b` needs and that have no simple relation, as places for `goal`.

    `pairs` is the relation of the registers at the start of the block. Accesses, copies to a location and PHIs have the same
    order on both sides, or the pair is of no use.
    """
    (olds, told), (news, tnew) = planner.old.blocks[b], planner.new.blocks[b]
    known = set(pairs)
    accesses = [(i[1], j[1]) for i, j in zip(*([x for x in insts if x[0] == "access"] for insts in (olds, news)))]
    loaded = {(f["w"], f["reg"]): e for e, f in accesses if e["kind"] == f["kind"] == "load"}
    for c in news:
        x = search.defined(c)
        if c[0] == "access":
            if x in loaded and planner.twin(known, loaded[x], c[1]):
                known.add((x[0], loaded[x]["reg"], x[1]))
            continue
        for a in olds:
            y = search.defined(a)
            if a[0] == "access" or not x or not y or x[0] != y[0] or is_site(a) != is_site(c):
                continue
            if planner.match(known, a, c) is not None if not is_site(a) else \
                    a[0] == c[0] == "anyext" and a[1] == c[1] and planner.related(known, a[1], a[-1], c[-1]):
                known.add((x[0], y[1], x[1]))
    wanted = [(e["aw"], e["addr"], f["addr"]) for e, f in accesses if e["aw"] == f["aw"]]
    wanted += [(e["w"], e["reg"], f["reg"]) for e, f in accesses if e["kind"] == f["kind"] == "store" and e["w"] == f["w"]]
    copies = [{i[:2]: i[2][1] for i in insts if not is_site(i) and i[1] >= planner.kill and i[2][0] == "in"}
              for insts in (olds, news)]
    wanted += [(x[0], q, copies[1][x]) for x, q in copies[0].items() if x in copies[1]]
    if told[0] == tnew[0] == "brcond":
        wanted.append((1, told[1], tnew[1]))
    if told[0] == tnew[0] == "ret":
        wanted += [(v, r, s) for (v, r), (w, s) in zip(told[2], tnew[2]) if v == w]
    if told[0] == tnew[0]:
        wanted += [(x[0], x[2][1], y[2][1]) for _, xs, ys, _ in planner.edges(b) for x, y in zip(xs, ys)
                   if x[0] == y[0] and x[2][0] == y[2][0] == "in"]
    where = {search.defined(i): k for k, i in enumerate(news)}
    for w, o, n in dict.fromkeys(wanted):
        if planner.related(known, w, o, n) or max(o, n) >= planner.kill:
            continue
        # The new instructions of this block between the value and values with a partner.
        new, ins, work, seen = [], [], [(w, n)], set()
        while work:
            x = work.pop()
            if x in seen:
                continue
            seen.add(x)
            k, partners = where.get(x), planner.partner(known, *x)
            inst = None if k is None else news[k]
            if partners:
                ins.append((x[0], partners[0], x[1]))
            elif inst and (is_site(inst) or can_trap(inst)):
                break
            elif inst and literal(inst) is None:
                new.append(k)
                work += sorted(search.reads(inst))
        else:
            yield dict(block=b, new=sorted(new), ins=ins, outs=[(w, o, n)])


def places(at, reached):
    """The blocks that can need a statement after a `Failure`, each with the relation of the registers at its start.

    The first one is the block without a proof. A store of another value can leave a range that differs (`weave`, `oldStore`).
    Then its block has steps, and only a later block has no proof. So the blocks with such a range come next.
    """
    yield at
    for b, (pairs, plan) in enumerate(zip(*reached)):
        if plan and b != at[0] and any(mem.dirty or mem.lost for _, mem in plan.ends()):
            yield b, pairs


def goal(planner, available, found):
    """The step of the changed calculation at the place `found` without its certificate, and the text of its statement, or None."""
    b, insts = found["block"], [planner.new.blocks[found["block"]][0][k] for k in found["new"]]
    made, wanted = set(), []
    for inst in insts:
        wanted += [x for x in sorted(search.reads(inst)) if x not in made]
        made.add(search.defined(inst))
    # Only a location has one number on both sides.
    outs = [x for x in found["outs"] if (x[0], x[2]) in made or x[1] != x[2] or x[1] < planner.kill]
    wanted += [(w, n) for w, _, n in outs if (w, n) not in made]
    source = {(w, n): o for w, o, n in found["ins"]}
    olds, news = constants(planner.old), constants(planner.new)
    ins, consts, needs = [], [], []
    for x in dict.fromkeys(wanted):
        value = news.get(x)
        if value and value[1] == b:
            consts.append((*x, value[0]))
            needs.append(value[2])
        elif value:
            # A constant of another block is an input. The equation of the old constant gives its value.
            same = sorted(y for y, v in olds.items() if y[0] == x[0] and v[0] == value[0])
            if not same:
                return None
            ins.append((*same[0], x[1]))
        elif x in source or x[1] >= planner.kill:
            ins.append((x[0], source.get(x, x[1]), x[1]))
        else:
            return None
    if not outs:
        return None
    start = dict.fromkeys([(w, o) for w, o, _ in (*ins, *outs)])
    defs, conditions = available.context(b, len(available.blocks[b][0]), list(start))
    defs = [x for x in defs if x[0] == "def"]
    terms, state = Expressions(), {}
    terms.run([available.instruction(x) for x in defs], state)
    other = {(w, n): state.get((w, o), ("in", (w, o))) for w, o, n in ins}
    other.update({(w, n): ("lit", f"i{w}", f"{v:0{(w + 3) // 4}x}") for w, n, v in consts})
    given = [terms.premise(state, c, taken) for _, c, taken in conditions]
    terms.run(insts, other)
    rows = [(state.get((w, o), ("in", (w, o))), other[w, n]) for w, o, n in outs]
    text, base = terms.render([*given, *rows], len(given))
    step = dict(block=b, old=[x[1:] for x in defs], new=found["new"], needs=sorted(needs), ins=ins, outs=outs, slots=None,
                context=dict(conds=[x[1:] for x in conditions], base=base))
    return step, text


# How often the planner starts again. Each round can add goals for one block per failed search.
ROUNDS = 12


class Proposal:
    def __init__(self, graphs, request, records, refused):
        """`refused` says if strict replay can not accept a statement."""
        self.graphs, self.request, self.records = graphs, request, records
        self.refused = refused
        self.steps, self.seen = [], set()
        self.remaining = ROUNDS
        self.retried_trips = False
        self.alternative = None
        self.collect()

    def collect(self, *, separate=False):
        """Plan with the retained certificates or resume the first search at the point of divergence."""
        planner = search.Planner(self.graphs, self.request, self.records, contexts=self.steps)
        available = Available(masked(planner))
        self.goals, rooted = [], False
        if separate:
            self.goals, self.remaining, rooted = self.alternative
            self.alternative = None
            self.seen = {repr(step) for step, _ in self.goals}
            planner.certified.extend(dict(step, certificate=None) for step, _ in self.goals)

        def add(places):
            """Keep each new statement. Say if there is one."""
            before = len(self.goals)
            for found in places:
                made = goal(planner, available, found)
                if made and repr(made[0]) not in self.seen and not self.refused(made[1]):
                    self.seen.add(repr(made[0]))
                    self.goals.append(made)
                    planner.certified.append(dict(made[0], certificate=None))
            return len(self.goals) > before
        initial = not self.seen and not separate
        if initial:
            rows = [x for x in self.records if not x["failure"] and planner.region(x) is None]
            add(filter(None, (planner.place(x, whole=False) for x in rows)))
        while self.remaining:
            self.remaining -= 1
            last_failure = None
            try:
                planner.solve(True, rooted)
            except search.Failure:
                last_failure = planner.at, planner.reached
            self.retried_trips |= not separate and planner.first_failure is not None
            # A successful retry can depend on an unproved goal. Keep collecting
            # the first search's demands even when only that search failed.
            added = False
            for failure in (planner.first_failure, last_failure):
                if failure is None:
                    continue
                extra = added or last_failure is None
                if separate and extra:
                    break
                before = len(self.goals)
                for at in places(*failure):
                    if add(demands(planner, *at)):
                        # Even a valid extra step can consume a COPY needed on a later edge.
                        # Preserve the first plan's prefix and its own remaining rounds once.
                        if initial and extra and self.alternative is None:
                            self.alternative = self.goals[:before], self.remaining if last_failure else 0, rooted
                        added = True
                        break
            if added:
                continue
            if last_failure is None or rooted or not planner.unrooted:
                break
            rooted = True

    def texts(self):
        return [text for _, text in self.goals]

    def certified(self, answers):
        return [dict(step, certificate=answers[text]["certificate"]) for step, text in self.goals
                if answers[text]["status"] == "PROVED" and answers[text]["certificate"]
                and answers[text]["rewrite"] == evidence.statement_name(answers[text]["certificate"])]

    def recollect(self, answers):
        """Recover demands hidden by rejected steps, then try the independent plan if needed."""
        if not self.retried_trips:
            return False
        kept = self.certified(answers)
        if self.remaining and len(kept) < len(self.goals):
            self.steps.extend(kept)
            self.collect()
            if self.goals:
                return True
        if self.alternative is None:
            return False
        self.steps, self.retried_trips = [], False
        self.collect(separate=True)
        return bool(self.goals)

    def close(self, answers):
        """The document with each step whose statement has a certificate."""
        steps = self.steps + self.certified(answers)
        if not steps:
            raise search.Failure("no changed calculation has a proof with the facts of the old side")
        return search.compose(self.graphs, self.request, self.records, steps)


def propose(graphs, request, records, refused):
    """A proposal with at least one statement, or None. Raises `Failure` or region_program.Unsupported."""
    made = Proposal(graphs, request, records, refused)
    return made if made.goals else None
