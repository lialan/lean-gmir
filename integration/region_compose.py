"""Propose a `Composition/v1` document for one function pair. Untrusted search.

The input is the Phase 1 evidence: both graphs, the coverage and the instance
records. The result names the relation at each program point and the lemma
for each step. `region_program.check` renders it and Lean decides it. A wrong
proposal is rejected there; nothing here is trusted.

The relation at a point has four parts (GMIR/Simulation.lean, `Rel`):
* one fixed kill set: registers that only one side defines, or that a changed
  region defines;
* pairs `old ⊑ new` that the regions establish;
* constants that a later region inlines;
* complements `not old ⊑ new` of branch conditions, for a branch with exchanged
  successors.
A forward data-flow pass computes the pairs and constants that hold at each
block entry. It starts from all facts and removes what an edge cannot keep,
so a loop needs no separate invariant search: the fixed point at the header
is the invariant.
"""
from collections import Counter

from region_core.canon import digest, expand

import region_edges
import region_partial
import region_program
import region_schedule
import region_traps
from region_choice import REASON as CHOICE_GAP
from region_program import CHUNK, CONCLUSION, Unsupported, can_trap, is_site, numbering, opcode, target
from region_unread import reads


class Failure(Exception):
    """No composition was found. `args[0]` is a planner failure name, `args[1]` the detail."""

    def __str__(self):
        return ": ".join(map(str, self.args))


def fail(name, detail, release=(), divide=None, joints=()):
    """`release` lists context pairs (old index, new index). With them inside a region the failure can go away.

    `divide` is the id of a region with instructions in two blocks. As two regions it can be composed.
    `joints` lists value pairs (old name, new name). With a region that ends at each pair it can be composed.
    """
    failure = Failure(name, detail)
    failure.release, failure.divide, failure.joints = list(release), divide, list(joints)
    raise failure


def literal(inst):
    if is_site(inst):
        return None
    expr = inst[2]
    return int(expr[2], 16) if expr[0] == "lit" else None


def unread(graph):
    """The pure instructions whose results nothing reads, for example the lanes of a vector that later code splits.

    An instruction that only such instructions read is one of them too.
    """
    def names(reads):
        return {r["def"] for r in reads if "def" in r}
    used = [names(ins["reads"]) | names(w["value"] for w in ins["writes"]) for ins in graph["instrs"]]
    outside = names([x["value"] for e in graph["edges"] for x in e["transfer"]]
                    + [e["condition"]["read"] for e in graph["edges"] if e["condition"]]
                    + [o["read"] for e in graph["exits"] for o in e["observes"]])
    count = Counter(x for row in used for x in row)
    out, again = set(), True
    while again:
        again = False
        for k, ins in enumerate(graph["instrs"]):
            made = {f"{ins['id']}#{n}" for n in range(len(ins["defs"]))}
            if k not in out and made and ins["effects"] is None and not ins["writes"] and ins["opKey"] != "phi" and \
                    not made & outside and not any(count[x] for x in made):
                out.add(k)
                count.subtract(used[k])
                again = True
    return out


def matching(block, graphs, loose=False):
    """One partner for each instruction of a context block with an explicit map.

    A side can load one constant several times. A constant without a partner of its own stays on its side
    alone (`spare`), and so does an instruction that nothing reads. Another instruction without a partner has no
    rule here. With `loose` the composer has rules for it: `region_plan` can put it into a window, and
    `region_float_search` has a step for a conversion.
    """
    pairs, used = [], dict(old=set(), new=set())
    for a, b in sorted(map(tuple, block["map"])):
        if a not in used["old"] and b not in used["new"]:
            pairs.append((a, b))
            used["old"].add(a)
            used["new"].add(b)
    spare = {s: [i for i in expand(block[s + "Nodes"], len(graphs[s]["instrs"])) if i not in used[s]]
             for s in ("old", "new")}
    alone = [] if loose else [(s, i) for s in spare for i in spare[s] if graphs[s]["instrs"][i]["opKey"] != "const"]
    idle = {s: unread(graphs[s]) for s in graphs} if alone else {}
    if any(i not in idle[s] for s, i in alone):
        # An instruction with several partners can join the changed part with all of them, for example equal lanes.
        rows = sorted(set(map(tuple, block["map"])))
        left, right = ([p[k] for p in rows] for k in (0, 1))
        fail("needs-expansion", "context map is not parallel",
             [p for p in rows if left.count(p[0]) > 1 or right.count(p[1]) > 1])
    return dict(old=[a for a, _ in pairs], new=[b for _, b in pairs]), spare


def classify(graphs, coverage, instances, side, loose=False):
    """Map each instruction index to its role."""
    graph, kinds = graphs[side], {}

    def put(index, role):
        if index in kinds:
            fail("try-other-cut", f"{side} node {index} has two roles")
        kinds[index] = role
    limit = len(graph["instrs"])
    for k, block in enumerate(coverage["contextBlocks"]):
        if block["map"] == "parallel":
            nodes = expand(block[side + "Nodes"], limit)
        else:
            paired, spare = matching(block, graphs, loose)
            nodes = paired[side]
            for index in spare[side]:
                put(index, ("delete", "duplicate"))
        for offset, index in enumerate(nodes):
            put(index, ("context", k, offset))
    for row in coverage["deletions"]:
        if row["side"] == side:
            for index in expand(row["nodes"], limit):
                put(index, ("delete", row["kind"]))
    for gap in coverage.get("gaps", ()):
        if gap["name"] == CHOICE_GAP and "nodes" in gap and gap[side] is not None:
            # A one-sided step keeps the choice in the program and checks its frame in Lean.
            put(gap["nodes"][1], ("delete", "choice"))
    for k, row in enumerate(instances):
        for index in expand(row["coveredIds"][side], limit):
            put(index, ("region", k))
    return kinds


class Composer:
    LOOSE = False   # A context block can have an instruction without a partner.
    PLANS = False   # `region_plan.PlannedComposer` finds its units itself.

    def __init__(self, graphs, coverage, instances, scheduled=False):
        self.graphs, self.instances = graphs, instances
        # The unit of the alignment is one result: (instruction index, result slot). An instruction
        # without a result has slot 0.
        self.kinds = {s: {item: role for index, role in classify(graphs, coverage, instances, s, self.LOOSE).items()
                          for item in self.items(s, index)} for s in ("old", "new")}
        # `programs` also rejects a function whose choices have no agreed meaning.
        real = region_program.programs(graphs)
        old = self.old = self.selected(real["old"])
        partner = {}
        for item, role in self.kinds["old"].items():
            if role[0] == "context":
                partner[role[1:], item[1]] = item
        self.partner = {item: partner.get((role[1:], item[1])) for item, role in self.kinds["new"].items()
                        if role[0] == "context"}
        if self.PLANS:
            self.pair_roundings()
        plain, names = numbering(graphs["new"]["instrs"])[0], {}
        # The rounding direction of a fixed-point operation is a register that MIR does not have.
        up = region_program.UP
        base = max([old.size, *(n + 1 for name, n in old.names.items() if name.endswith(up))])
        for index, ins in enumerate(graphs["new"]["instrs"]):
            for slot in range(len(ins["defs"])):
                mate, name = self.partner.get((index, slot)), f"{ins['id']}#{slot}"
                source = None if mate is None else graphs["old"]["instrs"][mate[0]]
                paired = source is not None and source["defs"] == ins["defs"]
                names[name] = old.names[f"{source['id']}#{slot}"] if paired else base + plain[name]
        for k, name in enumerate(n for n in real["new"].names if n.endswith(up)):
            index = real["new"].index[name.removesuffix(up)]
            mate = self.partner.get((index, 0))
            here = None if mate is None else graphs["old"]["instrs"][mate[0]]["id"] + up
            names[name] = old.names.get(here, base + real["new"].size + k)
        self.names = names
        if len(graphs["old"]["blocks"]) != len(graphs["new"]["blocks"]):
            fail("try-other-cut", "the block counts differ")
        self.block_order = self.block_map()
        new = self.new = type(old)(graphs["new"], names, self.block_order)
        for prog in (old, new):
            if prog.CHOICES and not self.PLANS and (sorted(prog.where.values()) != [
                    (b, k) for b, (insts, _) in enumerate(prog.blocks) for k in range(len(insts))]):
                # An undef operand or a use of IMPLICIT_DEF puts a site before its instruction, and so does the
                # rounding direction of a fixed-point operation. Only `region_plan` has units for them, and
                # `region_schedule` needs a unit for each instruction.
                fail("need-stronger-fact", "an instruction has an undefined operand")
        self.schedule = None
        if scheduled:
            if old.FLOATS:
                # GMIR/FPProgram.lean has no theorem about another order.
                fail("try-other-cut", "no other order of a function with a floating-point site")
            self.schedule = region_schedule.propose(old, new, self.kinds, self.partner, reads, target)
            if self.schedule is None:
                fail("try-other-cut", "no other order of the instructions")
            old = self.old = region_schedule.arranged(old, self.schedule["old"])
            new = self.new = region_schedule.arranged(new, self.schedule["new"])
        self.order = {}
        for side, prog in (("old", old), ("new", new)):
            rows = [[] for _ in prog.blocks]
            for item, (b, _) in sorted(prog.where.items(), key=lambda entry: entry[1]):
                rows[b].append(item)
            self.order[side] = rows
        # A constant that the alignment pairs across two blocks is loaded once on each side,
        # each in its own block. Its readers take it as a known literal.
        self.split, self.literals = dict(old=set(), new=set()), set()
        for j, i in self.partner.items():
            if i in old.where and j in new.where and old.where[i][0] != new.where[j][0]:
                a, c = self.inst("old", i), self.inst("new", j)
                if literal(a) is not None and a == c:
                    self.split["old"].add(i)
                    self.split["new"].add(j)
                    self.literals.add((a[0], a[1]))
        self.mate = {i: j for j, i in self.partner.items() if i is not None}
        if self.PLANS:
            return
        # A pass can find one more constant that the two sides load in a different order.
        # Then its readers change too, so the pass runs again.
        for _ in range(len(self.partner) + 2):
            self.dirty = False
            self.units = [self.block_units(b) for b in range(len(old.blocks))]
            if not self.dirty:
                break
        self.facts()

    def selected(self, program):
        """The program that the steps have on the old side. `region_float_search` can select results of its choices."""
        return program

    def facts(self):
        """The kill set, the constants and the live registers that follow from the units."""
        old = self.old
        self.kill = set()
        for units in self.units:
            for unit in units:
                if unit["kind"] in ("oldOnly", "newOnly", "region", "planned", "float") or \
                        unit["kind"] in ("site", "congruent") and unit["wo"] != unit["wn"]:
                    # A lane of a physical register has no place in the kill set (`region_program.COMPACT`). It needs none if the
                    # step itself relates the two values that it writes there (`frameOK` in GMIR/Simulation.lean).
                    self.kill.update((w, r) for w, r in unit["wo"] + unit["wn"]
                                     if r < region_program.COMPACT or (w, r, r) not in unit.get("outs", ()))
        for b in range(len(old.blocks)):
            for xs, ys in self.edges(b):
                # A PHI on one side only makes no claim.
                self.kill.update({x[:2] for x in xs} ^ {y[:2] for y in ys})
        self.needed = dict(old=set(), new=set())
        for units in self.units:
            for unit in units:
                if unit["kind"] in ("region", "congruent", "planned", "float"):
                    self.needed["old"].update((w, i) for w, i, _ in unit["ca"])
                    self.needed["new"].update((w, i) for w, i, _ in unit["cb"])
                elif unit.get("divisor"):
                    self.needed["new"].add(unit["divisor"][:2])
        for b in range(len(old.blocks)):
            for xs, ys in self.edges(b):
                for x, y in self.partners(xs, ys):
                    if x[2][0] == "in" and y[2][0] == "lit":
                        self.needed["old"].add((x[2][2], x[2][1]))
                    if x[2][0] == "lit" and y[2][0] == "in":
                        self.needed["new"].add((y[2][2], y[2][1]))

        # A relation keeps a claim only while a later instruction reads its register.
        self.entry = {side: self.liveness(side) for side in ("old", "new")}
        for b, units in enumerate(self.units):
            at = dict(old=0, new=0)
            for unit in units:
                for side in ("old", "new"):
                    at[side] += unit[side]
                unit["live"] = {side: self.after[side][b][at[side]] for side in ("old", "new")}

    def pair_roundings(self):
        """Pair the fixed-point operations with a rounding direction that the alignment put into a region.

        A local statement has no such operation, so each one needs a partner: the next one with the same key.
        """
        used, open_ = set(self.partner.values()), {}
        for index, ins in enumerate(self.graphs["old"]["instrs"]):
            if (index, 0) not in used and region_program.inexact(ins["opKey"]):
                open_.setdefault((ins["opKey"], *ins["defs"]), []).append((index, 0))
        for index, ins in enumerate(self.graphs["new"]["instrs"]):
            mates = open_.get((ins["opKey"], *ins["defs"]))
            if mates and self.partner.get((index, 0)) is None:
                self.partner[index, 0] = mates.pop(0)

    def items(self, side, index):
        """The results of one instruction as alignment units."""
        return [(index, slot) for slot in range(max(1, len(self.graphs[side]["instrs"][index]["defs"])))]

    def liveness(self, side):
        """Backward data flow. Return the live set at each block entry and keep it after each instruction."""
        prog = self.old if side == "old" else self.new
        count = len(prog.blocks)
        ends = []
        for insts, term in prog.blocks:
            if term[0] == "ret":
                used, phis = set(map(tuple, term[2])), []
            elif term[0] == "brcond":
                used, phis = {(1, term[1])}, [*term[3], *term[5]]
            else:
                used, phis = set(), term[2]
            ends.append(used | {r for inst in phis for r in reads(inst)})
        entry = [set() for _ in range(count)]
        self.after = getattr(self, "after", {})
        changed = True
        while changed:
            changed = False
            rows = []
            for b in reversed(range(count)):
                insts, term = prog.blocks[b]
                targets = [term[1]] if term[0] == "br" else [term[2], term[4]] if term[0] == "brcond" else []
                live = set(ends[b]).union(*(entry[t] for t in targets if 0 <= t < count))
                row = [live]
                for inst in reversed(insts):
                    live = (live - {target(inst)}) | set(reads(inst)) | self.recalled(side, b, inst)
                    row.append(live)
                rows.append(row[::-1])
                if live != entry[b]:
                    entry[b], changed = live, True
            self.after[side] = rows[::-1]
        return entry

    def recalled(self, side, b, inst):
        """The registers that the rule of this instruction reads and the instruction does not."""
        return set()

    def prune(self, facts, old, new):
        pairs, co, cn, flips = facts
        return (frozenset(p for p in pairs if (p[0], p[1]) in old and (p[0], p[2]) in new),
                frozenset(c for c in co if c[:2] in old), frozenset(c for c in cn if c[:2] in new),
                frozenset(f for f in flips if (1, f[0]) in old and (1, f[1]) in new))

    def inst(self, side, index):
        prog = self.old if side == "old" else self.new
        b, k = prog.where[index]
        return prog.blocks[b][0][k]

    def constant(self, side, w, number):
        """The literal that defines a register, if a constant instruction defines it."""
        prog = self.old if side == "old" else self.new
        table = getattr(self, "_const_" + side, None)
        if table is None:
            table = {}
            for insts, _ in prog.blocks:
                for inst in insts:
                    if literal(inst) is not None:
                        table[inst[0], inst[1]] = literal(inst)
            setattr(self, "_const_" + side, table)
        return table.get((w, number))

    def number(self, side, name):
        if name.startswith("entry/"):
            # A location that the function receives. Both sides read it under one number.
            return region_program.location(name[6:])
        if side == "old":
            return self.old.names[name]
        return self.names[name]

    def port(self, p):
        """One region port as `(width, old register, new register)`. A one-sided location serves both."""
        old, new = p["old"], p["new"]
        if old is None or new is None:
            only = old or new
            if only is None or not only.startswith("entry/"):
                fail("missing-source", f"port {p['id']} has one side only")
            old = new = only
        return (region_program.width(p["type"]), self.number("old", old), self.number("new", new))

    def folded(self, k, side, indexes):
        """Registers that one side of the region reads and that are no input, no constant and not its own."""
        row = self.instances[k]
        known = {(w, n if side == "new" else o) for w, o, n in (self.port(p) for p in row["inputs"])}
        missing = []
        for index in indexes:
            inst = self.inst(side, index)
            for key in reads(inst):
                if key not in known and self.constant(side, *key) is None and key not in missing:
                    missing.append(key)
            known.add(target(inst))
        return missing

    def region_unit(self, k, olds, news, keep=()):
        row = self.instances[k]
        if row["status"] != "PROVED" or not row["certificate"]:
            fail("need-stronger-fact", f"region {row['regionId']} has no local proof")
        lists = dict(old=[self.inst("old", i) for i in olds], new=[self.inst("new", i) for i in news])
        if any(map(is_site, [*lists["old"], *lists["new"]])):
            fail("need-stronger-fact", f"region {row['regionId']} contains a nondeterministic value")
        ins = [self.port(p) for p in sorted(row["inputs"], key=lambda p: p["slot"])]
        exits = sorted(row["outputs"], key=lambda p: p["slot"])
        outs = [*keep, *map(self.port, exits)]
        # The statement complements the old side of an output that a branch with exchanged successors reads.
        dag = row["dag"]
        roots = [dag["outputs"][p["slot"]][0] for p in exits]
        flips = [False] * len(keep) + [r[0] == "n" and dag["nodes"][r[1]][0] == "not" for r in roots]
        # Ports with equal expressions have one output in the certificate.
        slots = [p["slot"] for p in exits]
        consts = {}
        for side in ("old", "new"):
            own = {(i[0], i[1]) for i in lists[side]}
            found = []
            for inst in lists[side]:
                for w, r in reads(inst):
                    value = self.constant(side, w, r)
                    if value is not None and (w, r) not in own and (w, r, value) not in found:
                        found.append((w, r, value))
            # An output that a constant outside the region defines is a literal in the certificate.
            for w, o, n in outs:
                r = o if side == "old" else n
                value = self.constant(side, w, r)
                if value is not None and (w, r) not in own and (w, r, value) not in found:
                    found.append((w, r, value))
            consts[side] = found
        step = dict(ins=ins, oldConst=consts["old"], newConst=consts["new"])
        try:
            region_partial.matches("region", lists, step)
        except LookupError as exc:
            joints = self.operand_joints(row)
            if joints:
                fail("try-other-cut", region_partial.REASON + str(exc), joints=joints)
        # A literal that the region itself loads is a constant fact after the region.
        lits = {side: [(i[0], i[1], literal(i)) for i in lists[side] if literal(i) is not None]
                for side in ("old", "new")}
        return dict(kind="region", old=len(olds), new=len(news), ins=ins, outs=outs, flips=flips, ca=consts["old"],
                    keep=len(keep), slots=slots if len(set(slots)) < len(slots) else None,
                    lo=lits["old"], ln=lits["new"],
                    cb=consts["new"], certificate=row["certificate"],
                    wo=[(i[0], i[1]) for i in lists["old"]], wn=[(i[0], i[1]) for i in lists["new"]],
                    traps=self.trap_plan(lists, ins, consts, dag))

    def operand_joints(self, row):
        """The operand pairs of the operations with a range that both sides of a region have, in program order.

        The operands can be equal without equal expressions. Then their own region proves it, and the operation
        gets one input for both sides. Both values must come from the region: a value of unchanged code has a
        partner there, and a plan cannot give it a second one.
        """
        sides, made = [], []
        for side in ("old", "new"):
            instrs = self.graphs[side]["instrs"]
            own = [instrs[i] for i in expand(row["coveredIds"][side], len(instrs))]
            sides.append([x for x in own if region_partial.has_range(x["opKey"])])
            made.append({f"{x['id']}#{k}" for x in own if x["opKey"] != "const" for k in range(len(x["defs"]))})
        joints = []
        for a, b in zip(*sides):
            if a["opKey"] != b["opKey"] or a["defs"] != b["defs"]:
                return []
            for x, y in zip(a["reads"], b["reads"], strict=True):
                if x.get("def") in made[0] and y.get("def") in made[1] and (x["def"], y["def"]) not in joints:
                    joints.append((x["def"], y["def"]))
        return joints if len(sides[0]) == len(sides[1]) else []

    @staticmethod
    def trap_plan(lists, ins, consts, dag=None):
        """The reason for each trap of the new side (`InstsSim.traps`), or None if no reason is necessary."""
        try:
            return region_traps.plan(lists, ins, consts, dag)
        except LookupError as exc:
            fail("need-stronger-fact", f"the new side of a region can trap: {exc}")

    def safe_divisor(self, inst):
        """The constant fact `(width, register, value)` that makes a division of the new side safe, or None."""
        atom = inst[2][3][1]
        value = self.constant("new", atom[2], atom[1]) if atom[0] == "in" else None
        return (atom[2], atom[1], value) if region_traps.traps.safe(opcode(inst[2]), inst[0], value) else None

    def site_unit(self, a, b):
        """One choice on each side. The old choice follows the new one (`ChoicesSim.freeze` and the other lemmas)."""
        same = is_site(a) and is_site(b) and (a[0] == b[0] or (a[0], b[0]) == ("pick", "freeze"))
        if not same or target(a) != target(b) or a[0] == b[0] in ("anyext", "cast", "canon", "castIn", "canonIn") and a[:-2] != b[:-2]:
            fail("need-stronger-fact", "a nondeterministic value has another form on the new side")
        if a[0] in ("flip", "hole", "rewrite"):
            # The step has a rule of its own, and such a composition has no certificate of a region. `region_plan` makes it.
            fail("need-stronger-fact", "the flag of a floating-point operation needs a planned composition")
        ins = [(w, r, n) for (w, r), (_, n) in zip(reads(a), reads(b))] if a[0] == b[0] else []
        return dict(kind="site", old=1, new=1, ins=ins, outs=[(*target(a), target(b)[1])], ca=[], cb=[],
                    wo=[target(a)], wn=[target(b)])

    def congruent_unit(self, a, b):
        if a[0] != b[0] or a[2][0] != b[2][0] or (a[2][0] == "op" and a[2][1] != b[2][1]):
            fail("try-other-cut", "paired context instructions have different operations")
        left = a[2][3] if a[2][0] == "op" else [a[2]]
        right = b[2][3] if b[2][0] == "op" else [b[2]]
        ins, consts, others = [], [], []
        for x, y in zip(left, right, strict=True):
            if x[0] == "in" and y[0] == "in" and x[2] == y[2]:
                if x[1] == y[1] and (x[2], x[1]) in self.literals:
                    fact = (x[2], x[1], self.constant("old", x[2], x[1]))
                    for facts in (consts, others):
                        if fact not in facts:
                            facts.append(fact)
                elif x[1] != y[1] and None is not self.constant("old", x[2], x[1]) == self.constant("new", y[2], y[1]):
                    # Each side reads its own load of one constant.
                    for facts, atom in ((consts, x), (others, y)):
                        fact = (atom[2], atom[1], self.constant("old", x[2], x[1]))
                        if fact not in facts:
                            facts.append(fact)
                elif (x[2], x[1], y[1]) not in ins:
                    ins.append((x[2], x[1], y[1]))
            elif x != y:
                fail("missing-source", "paired context instructions read different literals")
        return dict(kind="congruent", old=1, new=1, ins=ins, outs=[(a[0], a[1], b[1])], ca=consts, cb=others,
                    wo=[(a[0], a[1])], wn=[(b[0], b[1])], certificate=None,
                    traps=self.trap_plan(dict(old=[a], new=[b]), ins, dict(old=consts, new=others)))

    def block_units(self, b):
        olds, news = self.order["old"][b], self.order["new"][b]
        i = j = 0
        units = []
        while i < len(olds) or j < len(news):
            ko = self.kinds["old"].get(olds[i]) if i < len(olds) else None
            kn = self.kinds["new"].get(news[j]) if j < len(news) else None
            if i < len(olds) and ko is None or j < len(news) and kn is None:
                fail("needs-expansion", f"block {b} has an instruction without coverage")
            if ko and kn and ko[0] == kn[0] == "context" and self.partner.get(news[j]) == olds[i] and (
                    is_site(self.inst("old", olds[i])) or is_site(self.inst("new", news[j]))):
                units.append(self.site_unit(self.inst("old", olds[i]), self.inst("new", news[j])))
                i, j = i + 1, j + 1
            elif i < len(olds) and olds[i] in self.split["old"]:
                a = self.inst("old", olds[i])
                units.append(dict(kind="oldOnly", old=1, new=0, inst=a, wo=[(a[0], a[1])], wn=[]))
                i += 1
            elif j < len(news) and news[j] in self.split["new"]:
                a = self.inst("new", news[j])
                units.append(dict(kind="newOnly", old=0, new=1, inst=a, wo=[], wn=[(a[0], a[1])]))
                j += 1
            elif ko and kn and ko[0] == kn[0] == "context" and self.partner.get(news[j]) == olds[i]:
                a, c = self.inst("old", olds[i]), self.inst("new", news[j])
                if a == c and not any(key in self.literals for key in reads(a)):
                    units.append(dict(kind="shared", old=1, new=1, inst=a))
                else:
                    units.append(self.congruent_unit(a, c))
                i, j = i + 1, j + 1
            elif ko and ko[0] == "delete":
                a = self.inst("old", olds[i])
                units.append(dict(kind="oldOnly", old=1, new=0, inst=a, wo=[target(a)], wn=[]))
                i += 1
            elif kn and kn[0] == "delete":
                a = self.inst("new", news[j])
                divisor = self.safe_divisor(a) if can_trap(a) else None
                if can_trap(a) and divisor is None:
                    fail("need-stronger-fact", "the new side adds an instruction that can trap")
                units.append(dict(kind="newOnly", old=0, new=1, inst=a, wo=[], wn=[target(a)], divisor=divisor))
                j += 1
            elif ko and ko[0] == "context" and literal(self.inst("old", olds[i])) is not None:
                # The other side loads this constant at another place: each side loads it alone.
                a = self.inst("old", olds[i])
                self.split["old"].add(olds[i])
                if olds[i] in self.mate:
                    self.split["new"].add(self.mate[olds[i]])
                self.literals.add((a[0], a[1]))
                self.dirty = True
                units.append(dict(kind="oldOnly", old=1, new=0, inst=a, wo=[(a[0], a[1])], wn=[]))
                i += 1
            elif kn and kn[0] == "context" and literal(self.inst("new", news[j])) is not None:
                a = self.inst("new", news[j])
                self.split["new"].add(news[j])
                if self.partner.get(news[j]) is not None:
                    self.split["old"].add(self.partner[news[j]])
                self.literals.add((a[0], a[1]))
                self.dirty = True
                units.append(dict(kind="newOnly", old=0, new=1, inst=a, wo=[], wn=[(a[0], a[1])]))
                j += 1
            elif (ko and ko[0] == "region") or (kn and kn[0] == "region"):
                k = ko[1] if ko and ko[0] == "region" else kn[1]
                row = self.instances[k]
                limit = {s: len(self.graphs[s]["instrs"]) for s in ("old", "new")}
                want = {s: [x for index in expand(row["coveredIds"][s], limit[s]) for x in self.items(s, index)
                            if x in (self.old if s == "old" else self.new).where] for s in ("old", "new")}
                for side, prog in (("old", self.old), ("new", self.new)):
                    if len({prog.where[x][0] for x in want[side]}) > 1:
                        fail("try-other-cut", f"region {row['regionId']} has instructions in two blocks",
                             divide=row["regionId"])
                span = {}
                for side, order, at in (("old", olds, i), ("new", news, j)):
                    # The region takes every instruction up to its last member. A constant between
                    # two members joins the region: it reads nothing, so the rule is the same.
                    last = max((order.index(x) for x in want[side] if x in order), default=at - 1)
                    span[side] = order[at:last + 1]
                    if not set(want[side]) <= set(span[side]):
                        fail("try-other-cut", f"region {row['regionId']} is interleaved with other code")
                # A shared instruction between the members, or in another place on the other side,
                # joins the region on both sides. Its output stays related.
                mate = dict(old=self.mate, new=self.partner)
                moved, changed = [], True
                while changed:
                    changed = False
                    for side, other, order, at in (("old", "new", news, j), ("new", "old", olds, i)):
                        for x in span[side]:
                            role = self.kinds[side].get(x, ("",))[0]
                            if x in want[side] or (role in ("delete", "context")
                                                   and literal(self.inst(side, x)) is not None):
                                continue
                            y = mate[side].get(x) if role == "context" else None
                            if y is None:
                                fail("try-other-cut", f"region {row['regionId']} is interleaved with other code")
                            if y not in span[other]:
                                # The partner comes after the span. Only constants may stand between.
                                after, more = at + len(span[other]), []
                                while after + len(more) < len(order) and order[after + len(more)] != y and \
                                        self.kinds[other].get(order[after + len(more)], ("",))[0] in ("delete", "context") \
                                        and literal(self.inst(other, order[after + len(more)])) is not None:
                                    more.append(order[after + len(more)])
                                if after + len(more) >= len(order) or order[after + len(more)] != y:
                                    fail("try-other-cut", f"region {row['regionId']} is interleaved with other code",
                                         [(x[0], y[0]) if side == "old" else (y[0], x[0])])
                                span[other] = span[other] + more + [y]
                                changed = True
                            pair = (x, y) if side == "old" else (y, x)
                            if pair not in moved:
                                moved.append(pair)
                shared = []
                for x, y in moved:
                    a, c = self.inst("old", x), self.inst("new", y)
                    if a != c:
                        fail("try-other-cut", f"region {row['regionId']} is interleaved with changed code",
                             [(x[0], y[0])])
                    shared.append((a[0], a[1], c[1]))
                # The local statement can hold a producer that other code also uses. That producer
                # is a shared instruction just before the region. It joins the region on both sides
                # and its output stays related.
                keep, back = shared, 0
                while (self.folded(k, "old", olds[i - back:i] + span["old"])
                       or self.folded(k, "new", news[j - back:j] + span["new"])):
                    last = units[-1] if units else None
                    if last is None or last["kind"] != "shared":
                        fail("try-other-cut", f"region {row['regionId']} reads a producer that is not next to it")
                    units.pop()
                    back += 1
                    keep.insert(0, (last["inst"][0], last["inst"][1], last["inst"][1]))
                    if back > 64:
                        fail("try-other-cut", f"region {row['regionId']} folds too many producers")
                units.append(self.region_unit(k, olds[i - back:i] + span["old"], news[j - back:j] + span["new"], keep))
                i, j = i + len(span["old"]), j + len(span["new"])
            else:
                fail("try-other-cut", f"block {b} cannot be aligned in program order")
        return units

    def exchanged(self, b):
        """The two conditional branches of a block have the same two successors in the opposite order."""
        told, tnew = self.old.blocks[b][1], self.new.blocks[b][1]
        return told[0] == tnew[0] == "brcond" and told[2] != told[4] and (told[2], told[4]) == (tnew[4], tnew[2])

    @staticmethod
    def partners(xs, ys):
        """The PHIs of one edge that define one register, in any order."""
        table = {y[:2]: y for y in ys}
        return [(x, table[x[:2]]) for x in xs if x[:2] in table]

    def edges(self, b):
        """Pairs of PHI lists, one pair for each successor in the order of the old terminator."""
        told, tnew = self.old.blocks[b][1], self.new.blocks[b][1]
        if self.exchanged(b):
            return [(told[3], tnew[5]), (told[5], tnew[3])]
        if told[0] == "br":
            return [(told[2], tnew[2])] if tnew[0] == "br" else []
        if told[0] == "brcond":
            return [(told[3], tnew[3]), (told[5], tnew[5])] if tnew[0] == "brcond" else []
        return []

    def targets(self, b):
        term = self.old.blocks[b][1]
        return [term[1]] if term[0] == "br" else [term[2], term[4]] if term[0] == "brcond" else []

    def related(self, facts, w, a, b):
        return (w, a, b) in facts[0] or (a == b and (w, a) not in self.kill)

    def keep(self, w, a, b):
        return a != b or (w, a) in self.kill

    def apply(self, unit, facts, strict):
        pairs, co, cn, flips = facts
        kind = unit["kind"]
        if kind == "shared":
            w, dst, _ = inst = unit["inst"]
            if strict and not all(self.related(facts, x, r, r) for x, r in reads(inst)):
                fail("need-stronger-fact", f"a shared instruction reads register {reads(inst)} without a relation")
            pairs = {p for p in pairs if (p[0], p[1]) != (w, dst) and (p[0], p[2]) != (w, dst)}
            if (w, dst) in self.kill:
                pairs.add((w, dst, dst))
            co = {c for c in co if c[:2] != (w, dst)}
            cn = {c for c in cn if c[:2] != (w, dst)}
            flips = {f for f in flips if w != 1 or dst not in f}
            value = literal(inst)
            if value is not None:
                if (w, dst) in self.needed["old"]:
                    co.add((w, dst, value))
                if (w, dst) in self.needed["new"]:
                    cn.add((w, dst, value))
        elif kind in ("oldOnly", "newOnly"):
            inst = unit["inst"]
            w, dst = target(inst)
            value = literal(inst)
            if kind == "oldOnly":
                pairs = {p for p in pairs if (p[0], p[1]) != (w, dst)}
                co = {c for c in co if c[:2] != (w, dst)}
                flips = {f for f in flips if (1, f[0]) != (w, dst)}
                if value is not None and (w, dst) in self.needed["old"]:
                    co.add((w, dst, value))
            else:
                if strict and unit.get("divisor") and unit["divisor"] not in cn:
                    fail("missing-source", "the constant divisor of an added division is not known there")
                pairs = {p for p in pairs if (p[0], p[2]) != (w, dst)}
                cn = {c for c in cn if c[:2] != (w, dst)}
                flips = {f for f in flips if (1, f[1]) != (w, dst)}
                if value is not None and (w, dst) in self.needed["new"]:
                    cn.add((w, dst, value))
        else:
            if strict:
                for w, a, b in unit["ins"]:
                    if not self.related(facts, w, a, b):
                        fail("missing-source", f"region input ({w}, {a}, {b}) has no relation")
                if not set(unit["ca"]) <= co or not set(unit["cb"]) <= cn:
                    fail("missing-source", "a region constant is not known at the region")
            wo, wn = set(unit["wo"]), set(unit["wn"])
            pairs = {p for p in pairs if (p[0], p[1]) not in wo and (p[0], p[2]) not in wn}
            marks = unit.get("flips") or [False] * len(unit["outs"])
            pairs.update(o for o, flip in zip(unit["outs"], marks) if not flip and self.keep(*o))
            flips = {f for f in flips if (1, f[0]) not in wo and (1, f[1]) not in wn}
            flips.update(o[1:] for o, flip in zip(unit["outs"], marks) if flip)
            co = {c for c in co if c[:2] not in wo} | {c for c in unit.get("lo", ()) if c[:2] in self.needed["old"]}
            cn = {c for c in cn if c[:2] not in wn} | {c for c in unit.get("ln", ()) if c[:2] in self.needed["new"]}
        return self.prune((pairs, co, cn, flips), unit["live"]["old"], unit["live"]["new"])

    def block_map(self):
        """The blocks of the new side in the order of the old side, or None when the orders agree.

        The paired context instructions and the regions say which blocks belong
        together. The two sides may list the same control flow in different
        orders. Lean checks the returned order (`Program.Refines.relabel`).
        """
        at = {s: block_of(self.graphs[s]) for s in ("old", "new")}
        count = len(self.graphs["old"]["blocks"])
        votes = {}
        for item, mate in self.partner.items():
            if mate is not None and item[0] in at["new"] and mate[0] in at["old"]:
                votes.setdefault(at["new"][item[0]], set()).add(at["old"][mate[0]])
        limit = {s: len(self.graphs[s]["instrs"]) for s in ("old", "new")}
        for row in self.instances:
            here = {s: {at[s][i] for i in expand(row["coveredIds"][s], limit[s]) if i in at[s]} for s in ("old", "new")}
            if len(here["old"]) == 1 and len(here["new"]) == 1:
                votes.setdefault(next(iter(here["new"])), set()).update(here["old"])
        if any(len(v) != 1 for v in votes.values()):
            return None
        order = [None] * count
        for b, (a,) in ((b, tuple(v)) for b, v in votes.items()):
            if order[a] is not None:
                return None
            order[a] = b
        free = [b for b in range(count) if b not in votes]
        for a in range(count):
            if order[a] is None:
                order[a] = free.pop(0)
        if order[0] != 0 or order == list(range(count)):
            return None
        return order

    def edge(self, phis, facts, strict, target=None):
        xs, ys = phis
        pairs, co, cn, flips = facts
        mates = self.partners(xs, ys)
        if strict:
            for x, y in mates:
                if x[2][0] == "in" and y[2][0] == "in":
                    ok = self.related(facts, x[0], x[2][1], y[2][1])
                elif x[2][0] == "lit" and y[2][0] == "lit":
                    ok = x[2] == y[2]
                elif x[2][0] == "in":
                    ok = (x[0], x[2][1], int(y[2][2], 16)) in co
                else:
                    ok = (y[0], y[2][1], int(x[2][2], 16)) in cn
                if not ok:
                    fail("need-stronger-fact", f"PHI {x[:2]} has no relation on an edge")
        dsts = {x[:2] for x in xs} | {y[:2] for y in ys}
        pairs = {p for p in pairs if (p[0], p[1]) not in dsts and (p[0], p[2]) not in dsts}
        both = {x[:2] for x, _ in mates}
        pairs.update((w, d, d) for w, d in both if (w, d) in self.kill)
        after = (frozenset(pairs), frozenset(c for c in co if c[:2] not in dsts),
                 frozenset(c for c in cn if c[:2] not in dsts),
                 frozenset(f for f in flips if not {(1, f[0]), (1, f[1])} & dsts))
        if target is None:
            return after
        # A PHI result is live at the block entry: the edge defines it.
        keep = {side: self.entry[side][target] | {i[:2] for i in part} for side, part in (("old", xs), ("new", ys))}
        return self.prune(after, keep["old"], keep["new"])

    def leave(self, b, facts, strict):
        for unit in self.units[b]:
            facts = self.apply(unit, facts, strict)
        return facts

    def start(self):
        """The facts at the function entry, where all registers of the two sides are equal."""
        return (frozenset(),) * 4

    def solve(self):
        count = len(self.units)
        empty = (frozenset(),) * 4
        gamma = [None] * count
        gamma[0] = self.start()
        work = [0]
        while work:
            b = work.pop()
            out = self.leave(b, gamma[b], False)
            for phis, target in zip(self.edges(b), self.targets(b)):
                if not 0 <= target < count:
                    fail("try-other-cut", "an edge leaves the function")
                after = self.edge(phis, out, False, target)
                if target == 0:
                    after = empty
                merged = after if gamma[target] is None else tuple(a & c for a, c in zip(gamma[target], after))
                if merged != gamma[target]:
                    gamma[target] = merged
                    work.append(target)
        return [g or empty for g in gamma]

    def document(self):
        gamma = self.solve()
        from region_float import is_fp
        table, relations = {}, []

        def rel(facts):
            key = tuple(tuple(sorted(part)) for part in facts)
            if key not in table:
                table[key] = len(relations)
                relations.append(dict(pairs=[list(x) for x in key[0]], oldConst=[list(x) for x in key[1]],
                                      newConst=[list(x) for x in key[2]],
                                      **(dict(flips=[list(x) for x in key[3]]) if key[3] else {})))
            return table[key]
        blocks = []
        for b, units in enumerate(self.units):
            told, tnew = self.old.blocks[b][1], self.new.blocks[b][1]
            if told[0] != tnew[0] or len(self.edges(b)) != len(self.targets(b)):
                fail("try-other-cut", f"block {b} ends in different terminators")
            facts, steps = gamma[b], []
            for unit in units:
                after = self.apply(unit, facts, True)
                kind = unit["kind"]
                if kind == "shared":
                    last = steps[-1] if steps else None
                    if after == facts and last and last["kind"] == "same" and last["old"] < CHUNK:
                        last["old"] += 1
                        last["new"] += 1
                    else:
                        steps.append(dict(kind="same" if after == facts else "step", old=1, new=1, to=rel(after)))
                elif kind in ("oldOnly", "newOnly"):
                    rule = dict(kind="float", rule=kind[:3]) if is_fp(unit["inst"]) else dict(kind=kind)
                    steps.append(dict(rule, old=unit["old"], new=unit["new"], to=rel(after)))
                elif kind == "site":
                    steps.append(dict(kind=kind, old=1, new=1, to=rel(after)))
                elif kind == "float":
                    steps.append(dict(kind=kind, old=unit["old"], new=unit["new"], to=rel(after), rule=unit["rule"], **unit["fields"]))
                elif kind == "planned":
                    steps.append(dict(
                        kind=kind, old=unit["old"], new=unit["new"], to=rel(after), ins=unit["slots"],
                        outs=[[m, *o] for m, o in zip(unit["masks"], unit["outs"], strict=True)],
                        oldConst=[list(x) for x in unit["ca"]], newConst=[list(x) for x in unit["cb"]],
                        plans=unit["plans"], coins=unit["coins"], certificate=unit["certificate"],
                        **(dict(ghosts=unit["ghosts"]) if unit.get("ghosts") else {})))
                else:
                    steps.append(dict(
                        kind=kind, old=unit["old"], new=unit["new"], to=rel(after),
                        ins=[list(x) for x in unit["ins"]], outs=[list(x) for x in unit["outs"]],
                        oldConst=[list(x) for x in unit["ca"]], newConst=[list(x) for x in unit["cb"]],
                        certificate=unit["certificate"], **(dict(keep=unit["keep"]) if unit.get("keep") else {}),
                        **(dict(flips=unit["flips"]) if any(unit.get("flips", ())) else {}),
                        **(dict(slots=unit["slots"]) if unit.get("slots") else {}),
                        **(dict(traps=unit["traps"]) if unit["traps"] else {}),
                        **(dict(context=unit["context"]) if "context" in unit else {})))
                facts = after
            for phis in self.edges(b):
                self.edge(phis, facts, True)
            if told[0] == "brcond":
                a, c = told[1], tnew[1]
                if not ((a, c) in facts[3] if self.exchanged(b) else
                        self.related(facts, 1, a, c) or told[2] == told[4] and (a, c) in facts[3]):
                    fail("need-stronger-fact", f"the condition of block {b} has no relation")
            blocks.append(dict(steps=steps))
        doc = dict(schema="Composition/v1", revision=6, conclusion=CONCLUSION,
                    graphs={s: digest(self.graphs[s]) for s in ("old", "new")}, names=dict(new=self.names),
                    kill=[list(x) for x in sorted(self.kill)], relations=relations,
                    gamma=[rel(g) for g in gamma], blocks=blocks,
                    **(dict(blockOrder=self.block_order) if self.block_order else {}),
                    **(dict(schedule=self.schedule) if self.schedule else {}))
        doc["edgeProofs"] = region_edges.obligations(self.old, self.new, doc)
        return doc


def block_of(graph):
    """Instruction index to the index of its block."""
    index = {ins["id"]: k for k, ins in enumerate(graph["instrs"])}
    return {index[name]: b for b, block in enumerate(graph["blocks"]) for name in block["instrs"]}


def compose(graphs, coverage, instances):
    """Return a composition document, or raise `Failure` or `Unsupported`."""
    try:
        return Composer(graphs, coverage, instances).document()
    except Failure as first:
        # The regions of a block can be interleaved. Try again with each region as one interval.
        try:
            return Composer(graphs, coverage, instances, scheduled=True).document()
        except Failure:
            raise first from None
