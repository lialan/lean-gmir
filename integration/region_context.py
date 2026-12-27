"""Lean text for a composition with facts (A01). Trusted part, used by `region_program.render`.

A document names each fact. This module writes the equation of the named instruction, or of the named edge, from the
bound old program. It writes no fact of its own. Lean checks with GMIR/Facts.lean that each fact holds where the
document says so (`FactFlow.mk`), and that each contextual statement is the statement of its certificate (`rfl`).

* `composition.facts[b]`          the facts at the start of block `b`
* `composition...steps[k].facts`  the facts after the step
* `composition...steps[k].context`  the facts that a changed region uses, and the inputs of its local statement
* `composition.joins`             the reasons for the facts about PHIs (region_joins.py)
* `composition.contexts`          the certificates of these local statements
"""
from region_core.canon import expand, require

import region_joins
import region_reads
from mir import conditions

FIELDS = {"region", "defs", "conds", "base"}


def rows(value, name):
    require(type(value) is list and all(type(x) is int and x >= 0 for x in value), name)
    return "[" + ", ".join(map(str, value)) + "]"


def trap_rows(plan):
    """Indices into old, new and shared conditions, in the order checked by Lean."""
    keys = ("assume", "show", "shared", "all")
    require(type(plan) is dict and plan.keys() == set(keys), "composition step traps")
    return tuple(rows(plan[key], "composition step traps") for key in keys)


def guarded(text):
    """The certificate has premises or trap conditions, so its statement is a `guardRule`."""
    return any(conditions(text.decode()))


class Facts:
    """The facts of one composition document as Lean terms."""

    def __init__(self, doc, blocks, lean_inst, cases, each=False):
        """`each`: the claim is about each reading of an operation with a range (GMIR/Reading.lean)."""
        self.blocks, self.lean_inst, self.each = blocks, lean_inst, each
        self.start = doc["facts"]
        require(type(self.start) is list and len(self.start) == len(blocks), "composition.facts")
        require(self.start[0] == [], "composition.facts of the entry block")
        self.names = {}
        named = [r for part in self.start for r in part]
        for block in doc["blocks"]:
            for step in block["steps"]:
                require(type(step.get("facts")) is list, "composition step facts")
                named += step["facts"]
                if "context" in step:
                    require(type(step["context"]) is dict and step["context"].keys() == FIELDS, "composition step context")
                    named += step["context"]["defs"] + step["context"]["conds"]
        self.values = {}
        self.joins = region_joins.Joins(self, doc, cases, guarded)
        for ref in [*named, *self.joins.named()]:
            self.fact(ref)

    def fact(self, ref):
        """The Lean name of a fact."""
        if type(ref) is list and ref[:1] == ["value"]:
            region_joins.instruction(ref)
            return self.values.setdefault(tuple(ref), f"V_{len(self.values)}")
        require(type(ref) is list and len(ref) == 3, "composition fact")
        kind, a, b = ref
        require(type(a) is int and a >= 0, "composition fact")
        if kind == "edge":
            require(type(b) is bool, "composition fact edge")
            return f"(Inst.edge {a} {str(b).lower()})"
        require(kind == "def" and type(b) is int and a < len(self.blocks) and 0 <= b < len(self.blocks[a][0]),
                "composition fact instruction")
        # The first field of a choice site is its name. A site has no equation: its result is a choice.
        require(type(self.blocks[a][0][b][0]) is int, "composition fact of a nondeterministic value")
        self.names[a, b] = f"F_{a}_{b}"
        return self.names[a, b]

    def list(self, refs):
        return "[" + ", ".join(map(self.fact, refs)) + "]"

    def option(self, ref):
        return "none" if ref is None else f"(some {self.fact(ref)})"

    def context(self, row):
        """The `Context` of a local statement."""
        for ref in row["defs"]:
            require(ref[0] in ("def", "value"), "composition context defs")
        for ref in row["conds"]:
            require(ref[0] == "edge", "composition context conds")
        conds = "[" + ", ".join(f"({c}, {str(t).lower()})" for _, c, t in row["conds"]) + "]"
        return f"⟨{self.list(row['defs'])}, {conds}, [{', '.join(map(self.pair, row['base']))}]⟩"

    def header(self):
        """The equation of each named instruction, and the facts at the start of each block."""
        out = [f"def {name} : Inst := {self.lean_inst(self.blocks[b][0][k])}" for (b, k), name in sorted(self.names.items())]
        out += [f"def {name} : Inst := {self.lean_inst(region_joins.instruction(ref))}" for ref, name in self.values.items()]
        return [*out, f"def P : Nat → List Inst := {region_reads.by_block(map(self.list, self.start), '[]')}"]

    @staticmethod
    def origins(before, after, made=lambda ref: None, edge=None):
        """The reason for each fact in `after`."""
        out = []
        for ref in after:
            k = made(ref)
            if k is not None:
                out.append(f".made {k}")
            elif ref == edge:
                out.append(".edge")
            else:
                require(ref in before, "composition fact without a reason")
                out.append(f".before {before.index(ref)}")
        return "[" + ", ".join(out) + "]"

    def step(self, b, k, at, count, before, step, contextual, relations, names, sites=None):
        """The step theorem with the facts before and after it.

        `sites` has the two lists of a program with choices, if the claim is about each reading.
        """
        def made(ref):
            return ref[2] - at if ref[0] == "def" and ref[1] == b and at <= ref[2] < at + count else None
        why = self.origins(before, step["facts"], made)
        flow = f"(.mk {why} (by decide +kernel) rfl)"
        if sites:
            # The second flow is about the other answer to the question of the edge (GMIR/ChoiceRangeFacts.lean).
            proof = f".det r_{b}_{k} {flow} (by decide +kernel)" if contextual else f".step s_{b}_{k} {flow} {flow}"
            return (f"theorem f_{b}_{k} : EachChoicesOn {self.list(before)} {relations[0]} {sites['old']} {sites['new']} "
                    f"{relations[1]} {self.list(step['facts'])} := {proof}")
        sim = f"s_{b}_{k}" if contextual else f"(s_{b}_{k}.under _)"
        on = "EachSimOn" if self.each else "InstsSimOn"
        return (f"theorem f_{b}_{k} : {on} {self.list(before)} {relations[0]} {names['old']} {names['new']} "
                f"{relations[1]} {self.list(step['facts'])} := .step {sim} {flow}")

    @staticmethod
    def kept(before, after):
        """The facts after a step that proves none. Lean checks that the step writes none of their registers."""
        require(all(ref in before for ref in after), "composition fact without a reason")
        return f"(.kept {rows([before.index(ref) for ref in after], 'facts')} (by decide +kernel) rfl)"

    def site(self, b, k, before, step, relations, texts):
        """The step theorem of a choice site. Lean checks that each fact about another register stays."""
        keep, only = self.kept(before, step["facts"]), " (by decide +kernel)" if self.each else ""
        on, rule = ("EachChoicesOn", "site") if self.each else ("ChoicesSimOn", "step")
        return (f"theorem f_{b}_{k} : {on} {self.list(before)} {relations[0]} {texts['old']} {texts['new']} "
                f"{relations[1]} {self.list(step['facts'])} := .{rule} s_{b}_{k} {keep}{only}")

    def instructions(self, step):
        """The instructions that define old registers in the context of a step."""
        return [region_joins.instruction(ref) if ref[0] == "value" else self.blocks[ref[1]][0][ref[2]]
                for ref in step["context"]["defs"]]

    def used(self, before, step):
        """The positions of the facts of a context (`qs`)."""
        return rows([before.index(r) for r in (*step["context"]["defs"], *step["context"]["conds"])], "facts")

    def region(self, b, k, before, step, names, relations, ins, consts, outs, case, text):
        """The theorem of a changed region that uses facts."""
        context, plan, a, c = step["context"], step.get("traps"), names["old"], names["new"]
        # This rule states each output of its certificate on its own.
        require(step["oldConst"] == [] and not step.get("keep") and "slots" not in step, "composition step context constants")
        assume, show, shared, every = trap_rows(plan)
        used = [*context["defs"], *context["conds"]]
        require(all(x in before for x in used), "composition step context without a fact")
        x = f"X_{b}_{k}"
        cs = f"({x}.given [] ++ pick ({x}.oldConds {a} []) {assume})"
        ct = f"(pick ({x}.newConds {c} {ins} [] {consts}) {show})"
        rule = f"({x}.rule {a} {c} {ins} [] {consts} {outs})"
        guard = guarded(text)
        require(guard or not (plan["assume"] or plan["show"] or context["conds"]), "composition step context premises")
        proved = f"b_{b}_{k} ▸ {case}.verified"
        return [
            f"def {x} : Context := {self.context(context)}",
            f"theorem b_{b}_{k} : {f'guardRule {cs} {ct} {rule}' if guard else rule} = {case}.rewrite := rfl",
            f"theorem v_{b}_{k} : TrapValid {cs} {ct} {rule} := "
            + (f"guardRule_valid.1 ({proved})" if guard else f".plain ({proved})"),
            f"theorem {'i' if self.each else 's'}_{b}_{k} : InstsSimUnder {self.list(before)} {relations[0]} {a} {c} {relations[1]} := "
            f".context (qs := {self.used(before, step)}) "
            f"(us := {shared}) (ks := {every}) "
            f"rfl v_{b}_{k} rfl (by decide +kernel)"]

    @staticmethod
    def pair(x):
        require(type(x) is list and len(x) == 2 and all(type(n) is int and n >= 0 for n in x), "composition step context.base")
        return f"({x[0]}, {x[1]})"


def certificates(doc):
    """The local certificates of the contextual statements. Check that each region step with facts has one."""
    listed = doc.get("contexts", [])
    require(("facts" in doc) == ("contexts" in doc), "composition.contexts")
    names = [x["certificate"] for x in listed]
    steps = [s for b in doc["blocks"] for s in b["steps"] if "context" in s]
    used = {s["context"]["region"]: s["certificate"] for s in steps}
    require(len(used) == len(steps), "composition.contexts names a region of two steps")
    used.update(region_joins.certificates(doc))
    require(used == {x["region"]: x["certificate"] for x in listed} and len(listed) == len(used), "composition.contexts")
    return names


def owned(doc, graphs, regions):
    """Check that each step with facts belongs to the region that it names.

    Lean checks the instructions of a step and not the name. The step can have no instruction of another region, and it must
    have an instruction or an output of its own. `region_facts.peel` and `absorb` can move an instruction out of a region or
    give it one that no region has, so the lists are not equal.
    """
    import region_program    # It imports this file.
    sides = region_program.steps_of(doc, graphs, region_program.programs(graphs))
    owner = {side: {i: r["id"] for r in regions for i in expand(r[key]["coveredIds"], len(graphs[side]["instrs"]))}
             for side, key in (("old", "source"), ("new", "target"))}
    places = {side: {at: item[0] for item, at in prog.where.items()} for side, prog in sides.items()}

    def number(side, name):
        return region_program.location(name[6:]) if name.startswith("entry/") else sides[side].names[name]
    outputs = {r["id"]: {(region_program.width(p["type"]), number("old", p["old"]), number("new", p["new"]))
                         for x in r["exits"] for p in x["outputs"]} for r in regions}
    for b, block in enumerate(doc["blocks"]):
        at = dict(old=0, new=0)
        for step in block["steps"]:
            found = {owner[s].get(places[s].get((b, k))) for s in at for k in range(at[s], at[s] + step[s])} - {None}
            at = {s: at[s] + step[s] for s in at}
            if "context" in step:
                name = step["context"]["region"]
                require(name in outputs and found <= {name}, "composition step context.region has code of another region")
                require(found or outputs[name] & set(map(tuple, step["outs"])),
                        "composition step context.region has no code and no output of the region")
