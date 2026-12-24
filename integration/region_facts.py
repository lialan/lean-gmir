"""Find the facts that hold at a changed region and propose a composition that uses them (A01). Untrusted search.

A region can be wrong for free inputs and right in its place: `extend_ult_128` in tests/fact_cases.py needs the
branch condition. This module proposes three things, and GMIR/Facts.lean decides them:

* `Available`  which equations of the old program hold at which point. A fact is a reference: `["def", block, k]` is
  the equation of an instruction, and `["edge", register, taken]` is the condition of a branch on one of its edges.
  `["value", ...]` says which values a PHI can have (region_invariants.py). Each edge into its block has a `reason`.
* `ContextComposer`  a composition in which a chosen region reads its inputs through these facts. Its local statement
  is written here, with the conditions as premises (`given N`, see traps.py).
* `annotate`  the facts at the start of each block and after each step. Only facts that a region uses stay.

All facts are about the old side, so the new side can justify nothing. This module gives no verdict.
"""
from region_core import statement
from region_core.canon import expand

import fixed_point
import region_compose
import region_invariants
import region_joins
import traps
from region_compose import Failure, fail, literal, reads
from region_graph import Syntax
from region_float import floating
from region_partial import needs_check, on_edge
from region_program import can_trap, is_site, programs, signature, target

# The size of one local statement. More facts than this do not help a proof that needs a few of them.
DEFINITIONS, CONDITIONS = 24, 8
# The number of PHIs that are compared with another PHI of their block, and how often the groups of equal PHIs can split.
EQUAL, SPLITS = 64, 4


class Available:
    """Forward data flow on the old program. A set of facts is an integer with one bit for each fact."""

    def __init__(self, blocks):
        self.blocks, self.refs, self.number = blocks, [], {}
        self.kill, self.definition = {}, {}
        for b, (insts, term) in enumerate(blocks):
            for k, inst in enumerate(insts):
                # A choice site and an instruction that reads its own result give no equation, and a division can trap. The
                # value of an operation can depend on the question of the edge (GMIR/ChoiceReading.lean).
                if not is_site(inst) and inst[:2] not in reads(inst) and not can_trap(inst) and not on_edge(inst[2]):
                    self.add(("def", b, k), [inst[:2], *reads(inst)])
                    self.definition.setdefault(inst[:2], []).append(("def", b, k))
            if term[0] == "brcond":
                for taken in (True, False):
                    self.add(("edge", term[1], taken), [(1, term[1])])
        self.values, self.reasons = {}, {}
        self.start = self.solve()
        # A value fact starts at the block of its PHI, on each edge into this block.
        self.ranges = region_invariants.Values(blocks, lambda b: sorted(
            x for x in self.at(b, len(blocks[b][0])) if x[0] == "edge"))
        for r in self.ranges.sources:
            self.values[r] = self.ranges.facts(r)
            for ref in self.values[r]:
                self.add(ref, [r])
        if any(self.values.values()):
            self.start = self.solve()
        self.equal_phis()

    def equal_phis(self):
        """Add the facts that a PHI is equal to an earlier PHI of its block.

        The first guess is that all PHIs of one width are equal. An edge that gives two of them different terms divides
        their group. The facts of the guess hold at a backedge, so the result is an induction like that of the ranges.
        """
        into, leader = {}, {}
        for b in range(len(self.blocks)):
            for slot, (to, phis, _) in enumerate(self.edges(b)):
                into.setdefault(to, []).append((b, slot))
                first = {}
                for w, dst, _ in phis:
                    if (w, dst) not in leader:
                        leader[w, dst] = first.setdefault(w, dst), to
        follow = {r: x for r, x in leader.items() if x[0] != r[1]}
        if not 0 < len(follow) <= EQUAL:
            return
        plain = {r: self.values.get(r, []) for r in follow}
        for rest in range(SPLITS, -1, -1):
            for r, (other, _) in follow.items():
                ref = "value", *r, "COPY", other
                self.add(ref, [r, (r[0], other)])
                self.values[r] = [ref, *plain[r]]
            self.start = self.solve()
            wrong = [r for r, (other, to) in follow.items()
                     if not all(self.joint(b, slot, r, other)[0] for b, slot in into[to])]
            if not wrong:
                return
            heads = {}
            for r in wrong:
                self.values[r] = plain[r]
                other, to = follow.pop(r)
                head = heads.setdefault((r[0], other, to), r[1])
                if head != r[1] and rest:
                    follow[r] = head, to
        # The last guess was wrong somewhere, and a fact that stays can rest on it.
        for r in follow:
            self.values[r] = plain[r]
        self.start = self.solve()

    def joint(self, b, slot, r, other):
        """Whether an edge gives two PHIs one term, with the definitions and the inputs of this term."""
        _, phis, edge = self.edges(b)[slot]
        atoms = [next(x[2] for x in phis if x[:2] == (r[0], n)) for n in (r[1], other)]
        defs, _ = self.context(b, len(self.blocks[b][0]), [(a[2], a[1]) for a in atoms if a[0] == "in"], edge)
        terms, state = Expressions(), {}
        terms.run(map(self.instruction, defs), state)
        one, two = (("lit", f"i{a[1]}", a[2]) if a[0] == "lit" else state.get((a[2], a[1]), ("in", (a[2], a[1]))) for a in atoms)
        return one == two, defs, [list(x) for x in dict.fromkeys(statement.walk(terms.table, [one])[1])]

    def add(self, ref, registers):
        if ref not in self.number:
            self.number[ref] = len(self.refs)
            self.refs.append(ref)
            for r in registers:
                self.kill[r] = self.kill.get(r, 0) | 1 << self.number[ref]

    def edges(self, b):
        """The successors of a block: target, PHIs and the fact of the edge."""
        term = self.blocks[b][1]
        if term[0] == "br":
            return [(term[1], term[2], None)]
        if term[0] == "brcond":
            return [(term[2], term[3], ("edge", term[1], True)), (term[4], term[5], ("edge", term[1], False))]
        return []

    def after(self, facts, b, start, stop):
        for k, inst in enumerate(self.blocks[b][0][start:stop], start):
            facts &= ~self.kill.get(target(inst), 0)
            if ("def", b, k) in self.number:
                facts |= 1 << self.number["def", b, k]
        return facts

    def across(self, facts, phis, given):
        if given:
            facts |= 1 << self.number[given]
        for phi in phis:
            facts &= ~self.kill.get(phi[:2], 0)
        for phi in phis:
            for ref in self.values.get(phi[:2], ()):
                facts |= 1 << self.number[ref]
        return facts

    def solve(self):
        """The greatest solution. The entry block has no facts, because the inputs are free."""
        full = (1 << len(self.refs)) - 1
        start = [0] + [full] * (len(self.blocks) - 1)
        work = list(range(len(self.blocks)))[::-1]
        while work:
            b = work.pop()
            end = self.after(start[b], b, 0, None)
            for to, phis, given in self.edges(b):
                now = start[to] & self.across(end, phis, given)
                if now != start[to]:
                    start[to] = now
                    work.append(to)
        return start

    def at(self, b, k):
        """The facts before instruction `k` of a block."""
        facts = self.after(self.start[b], b, 0, k)
        return {ref for ref, n in self.number.items() if facts >> n & 1}

    def instruction(self, ref):
        return region_joins.instruction(ref) if ref[0] == "value" else self.blocks[ref[1]][0][ref[2]]

    def context(self, b, k, registers, edge=None):
        """The facts that say something about the registers: definitions in order, and branch conditions."""
        here = self.at(b, k) | ({edge} if edge else set())
        defined, order = {}, []

        def close(r, limit):
            """Add the definitions below a register. Each one comes after those that it reads.

            The limit also counts the definitions that wait for their operands, so it bounds the depth too. A register
            above the limit is a free input. Only its value facts stay, and the limit counts them.
            """
            if r in defined:
                return
            found = next((x for x in self.definition.get(r, ()) if x in here), None)
            size = sum(x is not None for x in defined.values()) + sum(x[0] == "value" for x in order)
            if found is None or size >= limit:
                defined[r] = None
                found = [x for x in self.values.get(r, ()) if x in here]
                for x in found:
                    if x[3] == "COPY":
                        close((r[0], x[4]), limit)      # The facts of the other PHI are then facts of this one.
                order.extend(found)
                return
            defined[r] = found
            for x in reads(self.instruction(found)):
                close(x, limit)
            order.append(found)
        for r in registers:
            close(r, DEFINITIONS)
        conditions, rest = [], sorted((x for x in here if x[0] == "edge"), key=lambda x: self.number[x])
        # No execution arrives here if two conditions contradict each other. This matters for each statement, so these
        # conditions come before the limit.
        for c, taken in self.ranges.contradiction([x[1:] for x in rest]):
            conditions.append(("edge", c, taken))
            rest.remove(conditions[-1])
            close((1, c), 2 * DEFINITIONS)
        while len(conditions) < CONDITIONS:
            # A condition matters if it shares a register that is no constant with the rest of the statement.
            known = {r for r, x in defined.items() if x is None or literal(self.instruction(x)) is None}
            found = next((x for x in rest if self.below((1, x[1]), here) & known), None)
            if found is None:
                break
            rest.remove(found)
            conditions.append(found)
            close((1, found[1]), 2 * DEFINITIONS)
        return order, conditions

    def below(self, r, here):
        seen, todo = set(), [r]
        while todo:
            r = todo.pop()
            if r in seen:
                continue
            found = next((x for x in self.definition.get(r, ()) if x in here), None)
            if found is None or literal(self.instruction(found)) is None:
                seen.add(r)
            if found is not None:
                todo.extend(x for x in reads(self.instruction(found)) if x not in seen)
        return seen


    def reason(self, b, slot, ref):
        """Why the value fact `ref` holds after an edge: the facts before it, and the local statement or None."""
        key = b, slot, ref
        if key not in self.reasons:
            _, phis, edge = self.edges(b)[slot]
            _, w, r, op, n = ref
            if op == "COPY":
                _, defs, base = self.joint(b, slot, (w, r), n)
                self.reasons[key] = {"from": b, "slot": slot, "fact": list(ref), "defs": [list(x) for x in defs], "conds": [],
                                     "base": base, "certificate": None}, None
                return self.reasons[key]
            atom = next(x[2] for x in phis if x[:2] == (w, r))
            row = {"from": b, "slot": slot, "fact": list(ref), "defs": [], "conds": [], "base": [], "certificate": None}
            text = None
            if atom[0] == "in":
                defs, conditions = self.context(b, len(self.blocks[b][0]), [(w, atom[1])], edge)
                if self.ranges.follows(atom, ref):
                    conditions = []
                terms, state = Expressions(), {}
                terms.run(map(self.instruction, defs), state)
                given = [terms.premise(state, c, taken) for _, c, taken in conditions]
                value = state.get((w, atom[1]), ("in", (w, atom[1])))
                equal = terms.node(op, (), (f"i{w}",), (value, ("lit", f"i{w}", n)))
                text, base = terms.render([*given, (equal, value), (value, equal)], len(given))
                row.update(defs=[list(x) for x in defs], conds=[list(x) for x in conditions], base=base)
            self.reasons[key] = row, text
        return self.reasons[key]


class ContextSyntax(Syntax):
    """The rewrite syntax with premises. The first `given` outputs of the statement are the premises."""

    def __init__(self, given):
        self.given = given

    def header(self, dag):
        return [*Syntax.header(dag), *([f"given {self.given}"] if self.given else [])]


class Expressions:
    """Hash-consed expressions over the old registers, as `Context.sym` and `symExec` make them."""

    def __init__(self):
        self.table, self.index = {}, {}

    def node(self, op, flags, kinds, args, slot=0):
        key = op, tuple(flags), tuple(kinds), tuple(args)
        if key not in self.index:
            self.index[key] = len(self.table)
            self.table[self.index[key]] = (op, list(flags), list(kinds), list(args))
        return "n", self.index[key], slot

    def condition(self, n):
        """The trap condition of a node, or None if it never traps."""
        op, _, (kind, *_), args = self.table[n]
        if op not in traps.DIVISIONS:
            return None
        value = int(args[1][2], 16) if args[1][0] == "lit" else None
        return None if traps.safe(op, int(kind[1:]), value) else (op[2] == "S", kind, *args)

    def run(self, insts, state):
        """Execute symbolically. Return the trap conditions in the order of `trapConds`."""
        def atom(a):
            return ("lit", f"i{a[1]}", a[2]) if a[0] == "lit" else state.get((a[2], a[1]), ("in", (a[2], a[1])))
        found = []
        for w, dst, expr in insts:
            if expr[0] != "op":
                state[w, dst] = atom(expr)
                continue
            # An operation with two results is two instructions here. Both are results of one node.
            first = expr[3][0][2] if expr[3][0][0] == "in" else expr[3][0][1]
            op, flags, kinds, slot = signature(expr[1], w, first)
            ref = state[w, dst] = self.node(op, flags, kinds, [atom(a) for a in fixed_point.written(op, expr[3])], slot)
            if condition := self.condition(ref[1]):
                found.append(condition)
        return found

    def premise(self, state, c, taken):
        """The condition of an edge as an output pair of the statement (`Context.given`)."""
        one, zero, value = ("lit", "i1", "1"), ("lit", "i1", "0"), state.get((1, c), ("in", (1, c)))
        return (value if taken else self.node("G_ICMP:eq", (), ("i1",), (value, zero))), one

    def shown(self, roots):
        """The trap conditions of one side of the statement, in the order of `traps.expand`."""
        order, _ = statement.walk(self.table, roots)
        return list(dict.fromkeys(c for c in map(self.condition, order) if c))

    def render(self, rows, given):
        """The text of the statement and the old registers that it reads, in the order of its inputs."""
        left, right = ([r[s] for r in rows] for s in (0, 1))
        inputs = list(dict.fromkeys([*statement.walk(self.table, left)[1], *statement.walk(self.table, right)[1]]))
        build = statement.Builder({x: k for k, x in enumerate(inputs)})
        a, _ = build.side(self.table, left)
        b, _ = build.side(self.table, right)
        dag = dict(inputs=[f"i{w}" for w, _ in inputs], nodes=build.nodes, outputs=[list(x) for x in zip(a, b)])
        return statement.render(dag, ContextSyntax(given)), [list(x) for x in inputs]


def peel(graphs, coverage, instances, chosen):
    """Take code out of the chosen regions that a fact can replace.

    The planner makes a region larger until its statement holds for free inputs. Here the facts do that work. An
    instruction that both sides have goes back to the context. An old instruction in another block than the change
    stays on the old side alone. Its equation is still a fact.
    """
    limit = {s: len(graphs[s]["instrs"]) for s in ("old", "new")}
    home = {s: region_compose.block_of(graphs[s]) for s in ("old", "new")}
    producer = {s: {f"{ins['id']}#{k}": i for i, ins in enumerate(graphs[s]["instrs"]) for k in range(len(ins["defs"]))}
                for s in ("old", "new")}
    mate = {}
    for block in coverage["contextBlocks"]:
        pairs = zip(expand(block["oldNodes"], limit["old"]), expand(block["newNodes"], limit["new"])) \
            if block["map"] == "parallel" else map(tuple, block["map"])
        mate.update((b, a) for a, b in pairs)

    def same(x, y):
        """Two operands that a relation can connect."""
        if x["type"] != y["type"]:
            return False
        if "def" not in x or "def" not in y:
            return x == y
        i, j = producer["old"][x["def"]], producer["new"][y["def"]]
        a, b = graphs["old"]["instrs"][i], graphs["new"]["instrs"][j]
        return mate.get(j) == i or a["opKey"] == b["opKey"] == "const" and a["reads"] == b["reads"]

    context, deletions, rows = list(coverage["contextBlocks"]), list(coverage["deletions"]), []
    for k, row in enumerate(instances):
        if k not in chosen:
            rows.append(row)
            continue
        olds, news = (list(expand(row["coveredIds"][s], limit[s])) for s in ("old", "new"))
        for j in list(news):
            b = graphs["new"]["instrs"][j]
            for i in olds:
                a = graphs["old"]["instrs"][i]
                if (a["defs"] and all(a[x] == b[x] for x in ("opKey", "flags", "defs")) and not a["writes"]
                        and a["opKey"] != "phi" and home["old"][i] == home["new"][j] and len(a["reads"]) == len(b["reads"])
                        and all(map(same, a["reads"], b["reads"]))):
                    mate[j] = i
                    olds.remove(i)
                    news.remove(j)
                    context.append(dict(map=[[i, j]], oldNodes=[[i, i + 1]], newNodes=[[j, j + 1]]))
                    break
        # The change is in the block that defines the last output.
        ends = {home[s][producer[s][p[s]]] for p in row["outputs"] for s in ("old", "new")
                if p[s] in producer[s] and producer[s][p[s]] in dict(old=olds, new=news)[s]}
        blocks = ends | {home["new"][j] for j in news}
        if len(blocks) > 1:
            fail("try-other-cut", f"region {row['regionId']} changes more than one block")
        away = [i for i in olds if home["old"][i] not in blocks]
        deletions += [dict(side="old", kind="context", nodes=[[i, i + 1]]) for i in away]
        rows.append(dict(row, coveredIds=dict(old=[[i, i + 1] for i in olds if i not in away],
                                              new=[[j, j + 1] for j in news])))
    return dict(coverage, contextBlocks=context, deletions=deletions), rows


def absorb(graphs, coverage, instances, chosen):
    """Give a chosen region each duplicate that only this region reads.

    A side can compute one value twice, for example the comparison of a branch and the same comparison in the access to
    a vector. Only one of them has a partner. The other one is a part of the change if no other code reads it.
    """
    readers = {s: {} for s in ("old", "new")}
    for s, graph in graphs.items():
        outside = [x["value"] for e in graph["edges"] for x in e["transfer"]]
        outside += [e["condition"]["read"] for e in graph["edges"] if e["condition"]]
        outside += [o["read"] for e in graph["exits"] for o in e["observes"]]
        rows = [(i, r) for i, ins in enumerate(graph["instrs"]) for r in [*ins["reads"], *(w["value"] for w in ins["writes"])]]
        for i, r in [*rows, *((None, r) for r in outside)]:
            if "def" in r:
                readers[s].setdefault(r["def"].rpartition("#")[0], set()).add(i)
    owner = {s: {i: k for k, row in enumerate(instances) for i in expand(row["coveredIds"][s], len(graphs[s]["instrs"]))}
             for s in ("old", "new")}
    spare = {(s, i) for block in coverage["contextBlocks"] if block["map"] != "parallel"
             for s, found in region_compose.matching(block, graphs, True)[1].items() for i in found}
    taken, again = dict(old={}, new={}), True
    while again:
        again = False
        for s, i in sorted(spare):
            ins = graphs[s]["instrs"][i]
            users = {owner[s].get(r) for r in readers[s].get(ins["id"], ())}
            if ins["opKey"] != "const" and ins["effects"] is None and len(users) == 1 and users <= chosen:
                taken[s][i], = owner[s][i], = users
                spare.remove((s, i))
                again = True
    if not taken["old"] and not taken["new"]:
        return coverage, instances

    def left(block, s):
        return [[i, i + 1] for i in expand(block[s + "Nodes"], len(graphs[s]["instrs"])) if i not in taken[s]]
    blocks = [b if b["map"] == "parallel" else dict(
        b, map=[x for x in b["map"] if x[0] not in taken["old"] and x[1] not in taken["new"]],
        oldNodes=left(b, "old"), newNodes=left(b, "new")) for b in coverage["contextBlocks"]]
    rows = [dict(row, coveredIds={s: [[i, i + 1] for i in sorted(
        {*expand(row["coveredIds"][s], len(graphs[s]["instrs"])), *(i for i, n in taken[s].items() if n == k)})]
        for s in ("old", "new")}) if k in chosen else row for k, row in enumerate(instances)]
    return dict(coverage, contextBlocks=blocks), rows


class ContextComposer(region_compose.Composer):
    """A composition whose chosen regions read their inputs through facts."""

    def __init__(self, graphs, coverage, instances, chosen, scheduled=False):
        self.chosen, self.available = chosen, None
        coverage, instances = peel(graphs, *absorb(graphs, coverage, instances, chosen), chosen)
        super().__init__(graphs, coverage, instances, scheduled)

    def folded(self, k, side, indexes):
        # A fact replaces each producer that the statement folds.
        return [] if k in self.chosen else super().folded(k, side, indexes)

    def region_unit(self, k, olds, news, keep=()):
        if k not in self.chosen:
            return super().region_unit(k, olds, news, keep)
        lists = dict(old=[self.inst("old", i) for i in olds], new=[self.inst("new", i) for i in news])
        if any(map(is_site, [*lists["old"], *lists["new"]])):
            # `Context.rule` is about deterministic code. A changed site needs a plan (region_plan.py), which has no facts.
            fail("need-stronger-fact", f"region {self.instances[k]['regionId']} contains a nondeterministic value")
        own = {s: [(i[0], i[1]) for i in lists[s]] for s in lists}
        lits = {s: [(i[0], i[1], literal(i)) for i in lists[s] if literal(i) is not None] for s in lists}
        return dict(kind="region", old=len(olds), new=len(news), row=self.instances[k], lists=lists, joined=list(keep),
                    lo=lits["old"], ln=lits["new"], wo=own["old"], wn=own["new"], keep=0, certificate=None)

    def block_units(self, b):
        units, at = super().block_units(b), 0
        for unit in units:
            if unit["kind"] == "region" and "lists" in unit and "text" not in unit:
                self.write_statement(unit, b, at)
            at += unit["old"]
        return units

    def source(self, w, n, own):
        """The old register that the new register `n` refines before the region `own`. The relation is checked later."""
        for row in self.instances:
            # The outputs of the region itself are related only after it.
            for p in (*row["inputs"], *(() if row is own else row["outputs"])):
                if p["old"] is not None and p["new"] is not None:
                    width, o, m = self.port(p)
                    if (width, m) == (w, n):
                        return o
        return n

    def write_statement(self, unit, b, at):
        """The local statement of a region, over the old registers that its facts read."""
        if self.available is None:
            self.available = Available(self.old.blocks)
        row, lists = unit["row"], unit["lists"]
        dag, exits = row["dag"], sorted(row["outputs"], key=lambda p: p["slot"])
        outs, flips = list(unit["joined"]), [False] * len(unit["joined"])
        for p in exits:
            w, o, n = self.port(p)
            if (w, o) in unit["wo"] or (w, n) in unit["wn"] or o != n:
                root = dag["outputs"][p["slot"]][0]
                outs.append((w, o, n))
                flips.append(root[0] == "n" and dag["nodes"][root[1]][0] == "not")
        if not outs:
            fail("try-other-cut", f"region {row['regionId']} has no output after its facts")
        # The new side reads known literals and old values.
        ins, consts, made = [], [], set()
        wanted = []
        for inst in lists["new"]:
            wanted.extend(r for r in reads(inst) if r not in made)
            made.add(inst[:2])
        wanted.extend((w, n) for w, _, n in outs if (w, n) not in made)
        for w, n in dict.fromkeys(wanted):
            value = self.constant("new", w, n)
            if value is not None:
                consts.append((w, n, value))
            else:
                ins.append((w, self.source(w, n, row), n))
        made, start = set(), []
        for inst in lists["old"]:
            start.extend(r for r in reads(inst) if r not in made)
            made.add(inst[:2])
        start.extend((w, o) for w, o, _ in ins)
        start.extend((w, o) for w, o, _ in outs if (w, o) not in made)
        defs, conditions = self.available.context(b, at, list(dict.fromkeys(start)))
        if row["status"] == "PROVED":
            # The region holds for free inputs. The definitions replace the producers that it had, and a condition or a
            # value fact would only make the statement larger.
            conditions, defs = [], [x for x in defs if x[0] == "def"]

        terms, state = Expressions(), {}
        terms.run([self.available.instruction(x) for x in defs], state)
        other = {(w, n): state.get((w, o), ("in", (w, o))) for w, o, n in ins}
        if any(x[0] == "lit" for x in other.values()) and any(map(can_trap, lists["new"])):
            fail("need-stronger-fact", "a divisor is a literal on the old side only")
        other.update({(w, n): ("lit", f"i{w}", f"{v:0{(w + 3) // 4}x}") for w, n, v in consts})
        given = [terms.premise(state, c, taken) for _, c, taken in conditions]
        old_conditions, new_conditions = terms.run(lists["old"], state), terms.run(lists["new"], other)
        rows = []
        for (w, o, n), flip in zip(outs, flips, strict=True):
            value = state.get((w, o), ("in", (w, o)))
            if flip:
                value = terms.node("not", (), ("i1",), (value,))
            rows.append((value, other[w, n]))
        rows = [*given, *rows]
        assume, show = (terms.shown([r[s] for r in rows]) for s in (0, 1))
        if not set(assume) <= set(old_conditions) or not set(show) <= set(new_conditions):
            fail("need-stronger-fact", "a condition of the local statement is not a condition of the region")
        shared = list(dict.fromkeys(c for c in new_conditions if c not in show and c in old_conditions))
        known = [*show, *shared]
        if any(c not in known for c in new_conditions):
            fail("need-stronger-fact", "a division condition of the new side has no reason")
        text, base = terms.render(rows, len(given))
        unit.update(
            ins=ins, outs=outs, flips=flips, ca=[], cb=consts, text=text, traps=dict(
                assume=[old_conditions.index(c) for c in assume], show=[new_conditions.index(c) for c in show],
                shared=[old_conditions.index(c) for c in shared], all=[known.index(c) for c in new_conditions]),
            context=dict(region=row["regionId"], defs=[list(x) for x in defs],
                         conds=[list(x) for x in conditions], base=base))


def annotate(doc, available):
    """Write the facts at the start of each block and after each step, by a backward pass from their uses."""
    blocks = available.blocks
    need = [set() for _ in blocks]

    def arrivals(b):
        return [(slot, x) for slot, (target, _, _) in enumerate(available.edges(b))
                for x in sorted(need[target], key=available.number.get)]

    def fresh(b, slot):
        """The facts that the PHIs of an edge start."""
        return {x for phi in available.edges(b)[slot][1] for x in available.values.get(phi[:2], ())}

    def before_edge(b):
        """The facts that must hold before the jump of a block."""
        found = set()
        for slot, x in arrivals(b):
            given = available.edges(b)[slot][2]
            if x in fresh(b, slot):
                row, _ = available.reason(b, slot, x)
                found |= {tuple(y) for y in (*row["defs"], *row["conds"]) if tuple(y) != given}
            elif x != given:
                found.add(x)
        return found

    def walk(b, put=None):
        now, stop = before_edge(b), len(blocks[b][0])
        for step in reversed(doc["blocks"][b]["steps"]):
            if put:
                put(step, now)
            start = stop - step["old"]
            now = {x for x in now if not (x[0] == "def" and x[1] == b and start <= x[2] < stop)}
            if "context" in step:
                now |= {tuple(x) for part in ("defs", "conds") for x in step["context"][part]}
            stop = start
        return now
    changed = True
    while changed:
        changed = False
        for b in reversed(range(len(blocks))):
            now = walk(b)
            if now != need[b]:
                need[b], changed = now, True

    def ordered(facts):
        return [list(x) for x in sorted(facts, key=available.number.get)]
    if need[0]:
        fail("need-stronger-fact", "a fact has no reason at the entry")
    for b in range(len(blocks)):
        walk(b, lambda step, now: step.update(facts=ordered(now)))
    doc["facts"] = [ordered(x) for x in need]
    reasons = [available.reason(b, slot, x) for b in range(len(blocks)) for slot, x in arrivals(b) if x in fresh(b, slot)]
    if reasons:
        doc["joins"] = [row for row, _ in reasons]
    return reasons


class Proposal:
    """A composition whose contextual statements still need their certificates."""

    def __init__(self, graphs, coverage, instances, chosen, scheduled=False):
        composer = ContextComposer(graphs, coverage, instances, chosen, scheduled)
        self.doc = composer.document()
        steps = [s for block in self.doc["blocks"] for s in block["steps"] if "context" in s]
        units = [u for units in composer.units for u in units if "text" in u]
        self.goals = [(step, unit["text"]) for step, unit in zip(steps, units, strict=True)]
        if {s["context"]["region"] for s in steps} != {instances[k]["regionId"] for k in chosen}:
            fail("try-other-cut", "a changed region has no place in the composition")
        self.reasons = annotate(self.doc, composer.available)

    def texts(self):
        return [text for _, text in [*self.goals, *self.reasons] if text]

    def close(self, answers):
        """Take the certificates. Return the complete document."""
        rows = {}
        named = [(step, text, step["context"]["region"], "its facts") for step, text in self.goals]
        named += [(row, text, region_joins.name(k), f"the facts before the jump of block {row['from']}")
                  for k, (row, text) in enumerate(self.reasons) if text]
        for row, text, name, where in named:
            answer = answers[text]
            if answer["status"] != "PROVED":
                fail("need-stronger-fact", f"region {name} is {answer['status']} under {where}")
            row["certificate"] = answer["certificate"]
            rows[name] = dict(region=name, rewrite=answer["rewrite"], certificate=answer["certificate"],
                              certificateSha256=answer["certificateSHA256"])
        self.doc["contexts"] = [rows[k] for k in sorted(rows)]
        return self.doc


def propose(graphs, coverage, instances):
    """Use facts for the regions without a proof, then also for each region whose code is in several blocks.

    Return None if there is no such region: then facts change nothing.
    """
    home = {s: region_compose.block_of(graphs[s]) for s in ("old", "new")}
    open_ = {k for k, x in enumerate(instances) if x["status"] != "PROVED"}
    wide = {k for k, x in enumerate(instances) if any(
        len({home[s][i] for i in expand(x["coveredIds"][s], len(graphs[s]["instrs"]))}) > 1 for s in ("old", "new"))}
    if (open_ or wide) and any(floating(graphs[s]) for s in ("old", "new")) and needs_check(*programs(graphs).values()):
        fail("need-stronger-fact", "a function with a floating-point site and an operation that has a range has no theorem with facts")
    failure = None
    for chosen in dict.fromkeys(map(frozenset, (open_, open_ | wide))):
        # The lanes of vector operations are interleaved, so a region can need another order (region_schedule.py).
        for scheduled in (False, True) if chosen else ():
            try:
                return Proposal(graphs, coverage, instances, chosen, scheduled)
            except Failure as exc:
                failure = failure or exc
    if failure:
        raise failure
    return None
