"""Programs with nondeterministic values: import, Lean text, echo and execution.

`ChoiceProgram` extends `region_program.Program` with the choice sites of
GMIR/Choice.lean. A deterministic instruction has the same tuple as before. A
site is one of these tuples:

    ("pick", w, dst)              G_IMPLICIT_DEF, an undef operand, one use of an IMPLICIT_DEF register
    ("freeze", w, dst, src)       G_FREEZE
    ("anyext", v, w, dst, src)    G_ANYEXT from width v to width w
    ("use", w, dst, src, flag)    one use of a register that has no value if the flag is 1

Semantic sources at the model pin 37a1706d0eac1774701a0a44d9fb4fa542f56fde:

* GenericOpcode.md: G_IMPLICIT_DEF is "an undefined value", G_ANYEXT leaves "the
  high bits unspecified", G_FREEZE "is used to stop propagation of undef and poison".
* GlobalISel/Utils.cpp, canCreateUndefOrPoison: a cast, so also G_ANYEXT, does not
  create undef or poison. A combine can thus move a freeze over it. This holds only if
  all uses of one G_ANYEXT read the same high bits.
* The same function family lists G_IMPLICIT_DEF as undef but not as poison.
* MachineOperand.h, IsUndef: the value of an undef use "doesn't matter", and undef uses
  of one register in one instruction can rely on the same value.
* TargetOpcodes.def: IMPLICIT_DEF "defines a register without a value", "both undef and poison are
  selected to it", and "each use may observe a different value".
* ProcessImplicitDefs.cpp makes each use of an IMPLICIT_DEF register an undef operand, and
  changes a COPY or a PHI that reads only undef operands to IMPLICIT_DEF.

G_IMPLICIT_DEF and IMPLICIT_DEF thus have different rules:

* IMPLICIT_DEF has no Lean instruction. Each MIR instruction that uses its register gets a new
  value each time it executes. All operands of that instruction with the register share the
  value, also if a family made several graph instructions from it (`ChoiceProgram.uses`).
  COPY and PHI are not uses: they pass on that the register has no value. For a PHI
  with other incoming values, and for a physical location, this depends on the path, and a
  flag register of width 1 records it. A freeze is a use, so its result is stable.
* For G_IMPLICIT_DEF the pin does not say if all uses read the same value. LLVM IR undef
  permits a new value for each use. The model gives one value to each execution of the
  definition. `sharing` lists the definitions for which the two readings can give different
  behaviors. A function with such a definition must not get a function verdict.

`region_program.programs` selects this class for both sides if one of them has a choice. The proof,
the refutation and strict replay then use it. The flags, the poison rules and the traps come from
region_program.py and region_semantics.py, not from here.
"""
import itertools
import random
import re

from family import PARTS
import region_partial
from region_core.canon import require
from region_core.exec import POISON
import families
from region_graph import check_operands, integer, results
import region_vector
from region_program import (FUEL, LOCATIONS, UP, Program, Unsupported, declared, echo_inst, echo_term, inexact, is_result, lean_atom,
                            lean_inst, lean_list, lean_term, location, signature, site_fields, triples, width)
from region_semantics import function, traps

REASON = "nondeterministic-value"
UNDEF = re.compile(r"undef:(\d+):(\w+):(\d+)")


class Exhausted(Exception):
    """The enumeration has more states than its limit. This says nothing about the program."""


def pure_choice(ins):
    """The only gap of the instruction is its nondeterministic value."""
    effects = ins["effects"] or {}
    return effects.get("unknowns") == [REASON] and not any(v for k, v in effects.items() if k != "unknowns")


def nondeterministic(graph):
    """The function has an instruction whose only gap is its nondeterministic value."""
    return any(ins["valueIdentity"] != "structural" and pure_choice(ins) for ins in graph["instrs"])


def source(read):
    """The definition or the location that an operand reads."""
    return read.get("def", read.get("loc"))


def moves(graph):
    """The definitions that IMPLICIT_DEF or a COPY of an undef operand makes, and each COPY and PHI as (target, source)."""
    start, copies = set(), []
    for ins in graph["instrs"]:
        key, *extra = ins["opKey"].split(" ")
        if ins["defs"] and (key == "IMPLICIT_DEF" or key == "COPY" and any(map(UNDEF.fullmatch, extra))):
            start.add(ins["id"] + "#0")
        elif key == "COPY":
            copies += [(ins["id"] + "#0", source(r)) for r in ins["reads"] if ins["defs"]]
            copies += [(w["location"], source(w["value"])) for w in ins["writes"]]
    copies += [(t["def"], source(t["value"])) for e in graph["edges"] for t in e["transfer"]]
    return start, copies


def implicit_definitions(graph):
    """The registers that ProcessImplicitDefs.cpp at the pin changes to IMPLICIT_DEF.

    It changes a COPY or a PHI when each operand is undef. So a PHI that reads itself stays a PHI.
    """
    (found, copies), size = moves(graph), -1
    while size != len(found):
        size = len(found)
        found |= {to for to, _ in copies if not to.startswith("$") and all(f in found for t, f in copies if t == to)}
    return found


def undefined_values(graph):
    """The definitions and locations that IMPLICIT_DEF leaves without a value: (on all paths, on some paths).

    A location is always in the second set, because it can have a value before the first write.
    """
    start, copies = moves(graph)
    some, size = set(start), -1
    while size != len(some):
        size = len(some)
        some |= {to for to, frm in copies if frm in some}
    always, size = {v for v in some if not v.startswith("$")}, -1
    while size != len(always):
        size = len(always)
        always -= {to for to, frm in copies if frm not in always}
    return always, some - always


class ChoiceProgram(Program):
    """One side as `GMIR.ChoiceProgram`. `where` gives the first Lean instruction of a MIR instruction.

    `ambiguous` is the result of `sharing`. If it is not empty, no claim about this program is a claim
    about the function: use `require_supported` before a function verdict.
    """
    CHOICES = True

    def __init__(self, graph, names=None, order=None):
        self.ambiguous = sharing(graph)
        self.always, self.sometimes = undefined_values(graph)
        # The locations, and the PHIs that ProcessImplicitDefs.cpp does not change to IMPLICIT_DEF.
        self.moved = sorted((self.always | self.sometimes) - implicit_definitions(graph))
        # Instructions with an undef operand and an ordinary use of a register without a value.
        self.mixed = [ins["id"] for ins in graph["instrs"] if any(map(UNDEF.fullmatch, ins["opKey"].split(" ")[1:]))
                      and any(source(r) in self.always or source(r) in self.sometimes for r in ins["reads"])]
        self.flags, self.tails = {}, {}
        # MIR instruction or block -> register without a value -> the read of the value that it selected.
        self.selected = {}
        # A composition also numbers the rounding directions, so that both sides use one number for one choice.
        given = {} if names is None else {k: n for k, n in names.items() if k.endswith(UP)}
        require(all(type(n) is int and 0 <= n < LOCATIONS for n in given.values()) and
                len(set(names.values() if names else ())) == len(names or ()), "composition.names must be distinct")
        self.given = given
        super().__init__(graph, None if names is None else {k: n for k, n in names.items() if k not in given}, order)
        require(given.keys() <= self.names.keys(), "composition.names definitions")
        for b, sites in self.tails.items():
            self.blocks[b][0].extend(sites)
        # A location has its entry value until the first write. The order of these instructions depends on
        # the names only, so each block order gives one program.
        start = [(1, n, ("lit", 1, "0")) for v, n in sorted(self.flags.items()) if v.startswith("$")]
        if start:
            if any(e["to"] == graph["entry"] for e in graph["edges"]):
                raise Unsupported("entry-block-loop")
            self.blocks[0][0][:0] = start
            self.where = {i: (b, k if b else k + len(start)) for i, (b, k) in self.where.items()}

    def require_unambiguous(self):
        if self.ambiguous:
            raise Unsupported("ambiguous-undefined-value: {} has {}".format(*self.ambiguous[0]))

    def require_supported(self):
        """Each condition for a function verdict, proved or refuted. The renderer calls this, so strict replay does too."""
        self.require_unambiguous()
        if self.moved:
            # The pin has no rule for a PHI with a value on one path, and it follows a location only in one block.
            raise Unsupported("implicit-def-copy: " + self.moved[0])
        if self.mixed:
            # MachineOperand.h permits one value for the undef uses of a register. The pin does not say that an
            # ordinary use of an IMPLICIT_DEF register shares it, so no verdict depends on that.
            raise Unsupported("implicit-def-undef-operand: " + self.mixed[0])

    def fresh(self, name, w):
        """The number of a register that MIR does not have."""
        number = self.given[name] if name in self.given else max(
            [len(self.index), *(n + 1 for n in (*self.names.values(), *self.given.values()))])
        require(number < LOCATIONS, "composition.names range")
        self.names = {**self.names, name: number}
        self.types = {**self.types, name: w}
        return number

    def flag(self, value):
        if value not in self.flags:
            self.flags[value] = self.fresh(value + "!undef", 1)
        return self.flags[value]

    def carry(self, name, w, number, read):
        """COPY and PHI: the value, and also the flag if the target needs one."""
        atom, value = self.atom(read, w), source(read)
        if name in self.always:
            return []
        if value in self.always:
            atom = ("lit", w, "0" * ((w + 3) // 4))
        if name not in self.sometimes:
            return [(w, number, atom)]
        flag = ("in", self.flag(value), 1) if value in self.sometimes else ("lit", 1, str(int(value in self.always)))
        return [(w, number, atom), (1, self.flag(name), flag)]

    def uses(self, owner, reads):
        """The sites before one instruction, and its operands.

        The choice belongs to the MIR instruction and the register, and not to the graph instruction. A family can make several
        graph instructions from one MIR instruction. They stand next to each other in one block (`region_graph.derived`), so the
        first one that reads the register has the site, and the others read the same value.
        """
        sites, result, owner = [], [], region_vector.owner(owner)
        taken = self.selected.setdefault(owner, {})
        for r in reads:
            value = source(r)
            if value in self.always or value in self.sometimes:
                if value not in taken:
                    _, src, w = self.atom(r)
                    if "loc" in r:
                        # Only an exit reads a location in this way, so no later read sees the change.
                        dst, taken[value] = src, r
                    else:
                        name = f"{owner}!{value}"
                        dst, taken[value] = self.fresh(name, w), dict({"def": name}, type=r["type"])
                    sites.append(("pick", w, dst) if value in self.always else ("use", w, dst, src, self.flag(value)))
                r = taken[value]
            result.append(r)
        return sites, result

    def transfer(self, edge):
        return [i for t in edge["transfer"]
                for i in self.carry(t["def"], self.types[t["def"]], self.names[t["def"]], t["value"])]

    def terminator(self, block, edges, exits, blocks):
        number = len(self.blocks)
        if block in exits:
            leave = exits[block]
            sites, reads = self.uses(block, [o["read"] for o in leave["observes"]])
            exits = {block: dict(leave, observes=[dict(o, read=r) for o, r in zip(leave["observes"], reads)])}
        else:
            # Both edges of one branch read the condition once.
            sites, reads = self.uses(block, [e["condition"]["read"] for e in edges if e["condition"]])
            rest = iter(reads)
            edges = [dict(e, condition=dict(e["condition"], read=next(rest))) if e["condition"] else e for e in edges]
        self.tails[number] = sites
        return super().terminator(block, edges, exits, blocks)

    def instructions(self, ins):
        plain = ins["valueIdentity"] == "structural" or not pure_choice(ins)
        key, *extra = ins["opKey"].split(" ")
        name = ins["id"] + "#0"
        if plain and key == "COPY" and not extra:
            (w, number, _), = super().instructions(ins)
            if ins["writes"]:
                return self.carry(ins["writes"][0]["location"], w, number, ins["writes"][0]["value"])
            return self.carry(name, w, number, ins["reads"][0])
        sites, reads = self.uses(ins["id"], ins["reads"])
        if plain:
            return [*sites, *super().instructions(dict(ins, reads=reads))]
        uses, temporary = [UNDEF.fullmatch(x) for x in extra], {}
        if uses and region_vector.owner(ins["id"]) != ins["id"]:
            # An undef use names a slot of the MIR instruction, so a part of the instruction cannot state it.
            raise Unsupported("undef use in a part of an instruction")
        if None in uses or len(ins["defs"]) != results(key, ins["defs"]) or ins["writes"]:
            raise Unsupported("unmodeled-opcode")
        # The value operands by slot: the ordinary uses fill the slots that the undef uses leave.
        free = [k for k in range(len(reads) + len(uses)) if k not in {int(u[1]) for u in uses}]
        ordinary, slots = dict(zip(free, ins["reads"])), dict(zip(free, reads))
        for use in uses:
            slot, ty, share = int(use[1]), use[2], int(use[3])
            if not integer(ty):
                raise Unsupported("unmodeled-type")
            # SHARE can be an ordinary use of the register. If the register has no value, that use has a site.
            other = source(ordinary[share]) if share in ordinary else None
            if other in self.sometimes:
                raise Unsupported("undef use of a register without a value on some paths")
            if other in self.always:
                slots[slot] = slots[share]
            else:
                if share not in temporary:
                    temporary[share] = f"{ins['id']}!{slot}"
                    sites.append(("pick", width(ty), self.fresh(temporary[share], width(ty))))
                slots[slot] = dict({"def": temporary[share]}, type=ty)
        reads = [slots[k] for k in sorted(slots)]
        types = [r["type"] for r in reads]
        if not all(map(integer, [*ins["defs"], *types])):
            raise Unsupported("unmodeled-type")
        w, dst = width(ins["defs"][0]), self.names[name]
        if name in self.always:
            # IMPLICIT_DEF, or a COPY of an undef operand. The sites are at the uses.
            if ins["flags"] or types != ([] if key == "IMPLICIT_DEF" else ins["defs"]):
                raise Unsupported("unmodeled-opcode")
            return []
        if choice := families.CHOICES.get(key):
            if ins["flags"] or len(reads) != choice.operands or choice.site is None:
                raise Unsupported("unmodeled-opcode")
            atom = self.atom(reads[0]) if reads else None
            if atom and atom[0] != "in":
                raise Unsupported("unmodeled-opcode")
            site = choice.site(w, dst, atom)
            if site is None:
                raise Unsupported("operand-type")
            return [*sites, site]
        if inexact(key):
            decl, scale = declared(key)
            if ins["flags"] or types != ins["defs"] * decl.operands or decl.rounding(scale, w) != REASON:
                raise Unsupported("unmodeled-opcode")
            # One direction for each execution. All uses of the result read the same value.
            up = self.fresh(ins["id"] + UP, 1)
            args = [*map(self.atom, reads), ("in", up, 1)]
            return [*sites, ("pick", 1, up), (w, dst, ("op", key, w, args))]
        if not families.modeled(key):
            raise Unsupported("unmodeled-opcode")
        if not is_result(key):      # `Program.instructions` checks the shape of the operations with several results.
            check_operands(key, ins["defs"], types)
        # Both results of one instruction read the same choice, because the site stands before the two of them.
        return [*sites, *super().instructions(dict(ins, opKey=key, reads=reads, valueIdentity="structural", effects=None))]

    def echo(self):
        """The value that `ChoiceProgram.json` prints."""
        return dict(schema="LeanChoiceProgram/v1", blocks=[
            dict(insts=[list(i) if is_site(i) else echo_inst(i) for i in insts], term=echo_term(term))
            for insts, term in self.blocks])

    def lean(self):
        blocks = [f"⟨{lean_list(map(lean_site, insts))}, {lean_term(term)}⟩" for insts, term in self.blocks]
        return f"⟨{lean_list(blocks)}, by decide +kernel⟩"


def is_site(inst):
    return type(inst[0]) is str


def lean_site(inst):
    if is_site(inst):
        return "." + " ".join(map(str, inst))
    return f".det {lean_inst(inst)}"


def site_reads(inst):
    """The registers `(width, number)` that a site reads."""
    site, fields = site_fields(inst)
    return site.reads(fields)


def written_value(inst):
    """The value that a site writes as a Lean function of the registers and the choice number (`ChoiceInst.Writes`)."""
    site, fields = site_fields(inst)
    return site.writes(fields)


def lean_site_step(old, new):
    """The proof of a step with a site: one site on both sides, or a site of one side alone."""
    test = "(by decide +kernel)"
    if new is None:
        return f".oldOnly (i := {lean_site(old)}) (f := {written_value(old)}) (fun _ _ => rfl) {test}"
    if old is None:
        return f".newOnly (j := {lean_site(new)}) (g := {written_value(new)}) (fun _ _ => rfl) {test}"
    kinds = old[0], new[0]
    lemma = "pickFreeze" if kinds == ("pick", "freeze") else old[0]
    require(kinds[0] == kinds[1] or lemma == "pickFreeze", "composition site step kinds")
    return f".{lemma} " + " ".join([test] * (1 if lemma == "pickFreeze" else families.SITES[lemma].tests))


# A changed region with sites (GMIR/ChoiceRegion.lean)


def high_bits(v, w):
    """The bits of a number of width `w` that an extension from width `v` does not specify."""
    return (1 << w) - (1 << v)


def plannable(key):
    """A plan can have this operation. Its Lean form needs only the operands."""
    op = declared(key)[0]
    return op is not None and op.planned and "+" not in key and op.expand is None and ("#" in key) == is_result(key)


def lean_plan(expr, w):
    """The planned value of an old site: an expression over registers and coins. Lean checks that it is correct."""
    require(type(expr) is list and len(expr) in (3, 4), "composition plan expression")
    kind, *rest = expr
    if kind == "in":
        require(all(type(x) is int and x >= 0 for x in rest) and rest[1] == w, "composition plan register")
        return lean_atom(("in", *rest))
    if kind == "lit":
        bits, digits = rest
        require(bits == w and type(digits) is str and re.fullmatch("[0-9a-f]+", digits) and not int(digits, 16) >> w,
                "composition plan literal")
        return lean_atom(("lit", bits, digits))
    require(kind == "op" and len(rest) == 3, "composition plan expression")
    key, out, args = rest
    require(type(key) is str and out == w and type(args) is list and plannable(key), "composition plan operation")
    texts = []
    for a in args:
        require(type(a) is list and len(a) in (3, 4), "composition plan operand")
        # The width is the second field of a literal and the third field of the others.
        texts.append(lean_plan(a, a[1] if a[0] == "lit" else a[2]))
    name, numbered, slot = key.partition("#")
    op, extra = declared(key)
    require(families.exact(name) and len(texts) == op.operands, "composition plan operation")
    # No integer of this model has an offset of more than three digits.
    require(not extra.isdecimal() or len(extra) <= 3, "composition plan operation")
    if numbered:        # `G_UADDO#` without a number is not the result 0.
        # Lean compares the rule with the certificate, so a slot that the operation does not have fails there too.
        # An empty slot is an error and not slot 0.
        slots = len(op.lean) if type(op.lean) is tuple else PARTS
        require(re.fullmatch("0|[1-9][0-9]?", slot) and int(slot) < slots, "composition plan operation")
    return f"({families.text(op, texts, args, extra, int(slot or 0))} : Expr {w})"


def lean_planned(inst, plan):
    """One old instruction as `Planned`."""
    if not is_site(inst):
        require(plan is None, "composition plan of an instruction without a choice")
        return f".det {lean_inst(inst)}"
    require(type(plan) is dict, "composition plan is missing")
    kind, *rest = inst
    numbers = " ".join(map(str, rest))
    if plan.keys() == {"coin"}:
        require(kind == "freeze" and type(plan["coin"]) is int and plan["coin"] >= 0, "composition plan coin")
        return f".free {numbers} {plan['coin']}"
    if plan.keys() == {"again"}:
        require(kind == "freeze" and type(plan["again"]) is int and plan["again"] >= 0, "composition plan coin")
        return f".again {numbers} {plan['again']}"
    require(plan.keys() == {"expr", "mask"} and type(plan["mask"]) is int and plan["mask"] >= 0
            and (kind != "pick" or plan["mask"] == 0), "composition plan fields")
    value = lean_plan(plan["expr"], rest[1 if kind == "anyext" else 0])
    return f".{kind} {numbers} {value}" + ("" if kind == "pick" else f" {plan['mask']}")


def lean_planned_step(name, step, olds, news, case):
    """The definitions and theorems of one step `ChoicesSim.planned`: (lines, old list, new list)."""
    plans, coins = step["plans"], step["coins"]
    require(type(plans) is list and len(plans) == len(olds) and type(coins) is list and len(coins) == len(news)
            and all(type(k) is int and k >= 0 for k in coins), "composition planned step")
    triples(step["outs"], 4, "composition planned outputs")
    outs = lean_list(f"({m}, false, {w}, {a}, {b})" for m, w, a, b in step["outs"])
    olds, news = map(lean_planned, olds, plans), (f"({lean_site(i)}, {k})" for i, k in zip(news, coins))
    rule = (f"planRule p_{name} q_{name} {triples(step['ins'], 3, 'ins')} {triples(step['oldConst'], 3, 'oldConst')} "
            f"{triples(step['newConst'], 3, 'newConst')} {outs}")
    lines = [
        f"def p_{name} : List Planned := {lean_list(olds)}",
        f"def q_{name} : List (ChoiceInst × Nat) := {lean_list(news)}",
        f"theorem b_{name} : {rule} = {case}.rewrite := rfl",
        f"theorem v_{name} : ({rule}).Valid := b_{name} ▸ {case}.verified"]
    return lines, f"(p_{name}.map Planned.site)", f"(q_{name}.map (·.1))"


def lean_planned_proof(name, step):
    """The proof of the step. `ghosts` lists the inputs that only the old side has, each with a new register that nothing mentions."""
    ghosts = step.get("ghosts", [])
    triples(ghosts, 3, "composition planned ghosts")
    require("ghosts" not in step or ghosts and all(g in step["ins"] for g in ghosts), "composition planned ghosts")
    text = f".planned v_{name} (by decide +kernel)"
    for w, a, y in reversed(ghosts):
        text = f".ghost {w} {a} {y} (by decide +kernel) ({text})"
    return text


# Definitions with an ambiguous reading


def repeats(out, at, define):
    """Block `at` can run again before block `define` runs again. `out` lists the successors of each block."""
    seen, todo = {define}, list(out.get(at, ()))
    while todo:
        b = todo.pop()
        if b == at:
            return True
        if b not in seen:
            seen.add(b)
            todo += out.get(b, ())
    return False


def sharing(graph):
    """List (definition, reason) where one value for each definition can differ from one for each use.

    Follow each undefined value to its uses. The two readings agree if each value on the way has one
    use that runs once for each definition, until a freeze or an observation. An undefined branch
    condition is also listed: LLVM IR makes it undefined behavior.

    The two results of one instruction count together: with a value for each use, a reader of the sum and
    a reader of the carry can see different values of one undefined operand.

    An IMPLICIT_DEF register has a value for each use in the model, so its uses are not ambiguous.
    The result of an operation that uses it is one value, as for an undef operand.

    A vector operation is several instructions. If it reads an IMPLICIT_DEF register, its lanes can be
    correlated, so they count together: one MIR instruction reads the vector, in one operand (`lanes`).
    """
    lacking = frozenset().union(*undefined_values(graph))
    uses, places, home = {}, {}, {i: b["id"] for b in graph["blocks"] for i in b["instrs"]}

    last = len(graph["instrs"])

    def use(read, kind, block, result=None, position=last):
        if "def" in read:
            uses.setdefault(read["def"], []).append((kind, block, result, position))
        elif "loc" in read:
            places.setdefault(read["loc"], []).append((kind, block, position))
    instrs = {ins["id"]: ins for ins in graph["instrs"]}
    for k, ins in enumerate(graph["instrs"]):
        block = home[ins["id"]]
        if ins["opKey"] == "brcond":
            continue
        for r in ins["reads"]:
            kind = "freeze" if ins["opKey"].split(" ")[0] == "G_FREEZE" else "value"
            use(r, kind, block, f"{ins['id']}#0" if ins["defs"] else None, k)
        for w in ins["writes"]:
            use(w["value"], "place", block, w["location"], k)
    conditions = set()
    for e in graph["edges"]:
        if e["condition"] and (e["from"], canonical_read(e["condition"]["read"])) not in conditions:
            # The two edges of one branch read the condition once.
            conditions.add((e["from"], canonical_read(e["condition"]["read"])))
            use(e["condition"]["read"], "branch", e["from"])
        for t in e["transfer"]:
            use(t["value"], "value", e["from"], t["def"])
    for x in graph["exits"]:
        for o in x["observes"]:
            use(o["read"], "observe", x["block"])
    out, found = {}, []
    for e in graph["edges"]:
        out.setdefault(e["from"], []).append(e["to"])

    def readers(result, at, position):
        """The uses of a location after a write in block `at`.

        A read before the write in the same block sees the old value, if no block runs again.
        """
        return [k for k, b, p in places.get(result, ()) if b != at or p > position or repeats(out, at, None)]
    parts = {}
    for ins in graph["instrs"]:
        parts.setdefault(region_vector.owner(ins["id"]), []).append(ins)

    def lanes(owner):
        """The reason for the values of one vector operation that reads an IMPLICIT_DEF register, or None."""
        def reader(use):
            kind, at, result, position = use
            return region_vector.owner(graph["instrs"][position]["id"] if position < last else result or f"{kind} {at}")
        values = {i["id"] + "#0" for i in parts[owner] if region_vector.shared_read(i["id"])}
        block, seen = home[parts[owner][0]["id"]], set()
        while owner not in seen:
            seen.add(owner)
            for ins in parts[owner]:
                if any(r.get("def") in values for r in ins["reads"]):
                    values |= {f"{ins['id']}#{k}" for k in range(len(ins["defs"]))}
            rows = [(v, u) for v in sorted(values) for u in uses.get(v, ()) if reader(u) != owner]
            if not rows:
                return None
            who = {reader(u) for _, u in rows}
            # The results of one instruction count together, as below.
            results = {region_vector.result(instrs[i], int(k)) for v, _ in rows for i, _, k in [v.rpartition("#")]}
            if len(who) > 1 or len(results) > 1 or len({v for v, _ in rows}) < len(rows) or len(rows) > 1 and any(
                    map(region_vector.combines, parts.get(min(who), ()))):
                return "several uses"
            kind, at, *_ = rows[0][1]
            if at != block and repeats(out, at, block):
                return "a use that a loop repeats"
            if kind == "branch":
                return "a branch condition"
            if kind == "place":
                for _, (_, _, result, position) in rows:
                    if readers(result, at, position) not in ([], ["observe"]):
                        return "a use of " + result
            if kind in ("freeze", "observe", "place"):
                return None
            owner, read_by = min(who), {u[2].partition("#")[0] for _, u in rows if u[2]}
            values = {f"{i}#{k}" for i in read_by for k in range(len(instrs[i]["defs"]))}
            block = home.get(parts[owner][0]["id"], at)
        return None
    for owner, rows in parts.items():
        picks = [i["id"] for i in rows if region_vector.shared_read(i["id"])]
        if picks and (reason := lanes(owner)):
            found.append((picks[0], reason))
    for name, ins in instrs.items():
        if region_vector.shared_read(name):
            continue
        key, *extra = ins["opKey"].split(" ")
        if name + "#0" in lacking:
            if any(kind == "branch" for kind, *_ in uses.get(name + "#0", ())):
                found.append((name, "a branch condition"))
            continue
        if not ins["defs"] or key == "G_FREEZE" or key != "G_IMPLICIT_DEF" and not any(
                map(UNDEF.fullmatch, extra)) and not any(source(r) in lacking for r in ins["reads"]):
            continue
        value, block, seen = name + "#0", home[name], set()
        while value is not None and value not in seen:
            seen.add(value)
            owner = value.partition("#")[0]
            slots = range(len(instrs[owner]["defs"])) if owner in instrs else ()
            reads = [u for v in ([f"{owner}#{k}" for k in slots] or [value]) for u in uses.get(v, [])]
            if not reads:
                break
            (kind, at, result, position), reason = reads[0], None
            seen_by = readers(result, at, position) if kind == "place" else []
            if len(reads) > 1:
                reason = "several uses"
            elif at != block and repeats(out, at, block):
                reason = "a use that a loop repeats"
            elif kind == "branch":
                reason = "a branch condition"
            elif kind == "place" and len(seen_by) > 1:
                reason = "several uses of " + result
            elif kind == "place" and set(seen_by) - {"observe"}:
                reason = "a use of " + result
            if reason:
                found.append((name, reason))
                break
            if kind in ("freeze", "observe", "place"):
                break
            value, block = result, home.get((result or "").partition("#")[0], at)
    return found


def canonical_read(read):
    return tuple(sorted((k, str(v)) for k, v in read.items()))


# Execution. The results are untrusted: tests and searches use them, a proof never does.


def read(regs, atom):
    return regs.get((atom[2], atom[1]), POISON) if atom[0] == "in" else int(atom[2], 16)


def evaluate(inst, regs):
    """The value of a deterministic instruction, or None if it traps."""
    w, _, expr = inst
    if expr[0] != "op":
        return read(regs, expr)
    _, key, _, args = expr
    widths = [a[2] if a[0] == "in" else a[1] for a in args]
    op, flags, outs, slot = signature(key, w, widths[0])
    types = tuple(f"i{v}" for v in widths)
    values = [read(regs, a) for a in args]
    if traps(op, types, values):
        return None
    return function(op, flags, types, outs)(*values)[slot]


def run_one(inst, regs, number):
    """`ChoiceInst.run`: the registers after one instruction with one choice number, or None for UB."""
    if not is_site(inst):
        value = evaluate(inst, regs)
        return None if value is None else {**regs, (inst[0], inst[1]): value}
    site, fields = site_fields(inst)
    return {**regs, **site.also(fields, number),
            (fields.w, fields.dst): site.run(fields, lambda w, r: regs.get((w, r), POISON), number)}


def numbers(inst, regs):
    """Choice numbers that give each result of the instruction once."""
    if not is_site(inst):
        return range(1)
    site, fields = site_fields(inst)
    return site.numbers(fields, lambda w, r: regs.get((w, r), POISON))


def jump(term, regs):
    """`Jump.exec`: ("next", block, registers), ("undefined",) or ("returns", tag, values)."""
    if term[0] == "ret":
        # A physical location is visible by its name, a virtual register only by its position.
        return "returns", term[1], tuple((w, r if r >= LOCATIONS else None, regs.get((w, r), POISON)) for w, r in term[2])
    if term[0] == "br":
        target, phis = term[1:]
    else:
        condition = regs.get((1, term[1]), POISON)
        if condition == POISON:
            return ("undefined",)
        target, phis = term[2:4] if condition else term[4:6]
    values = [((i[0], i[1]), evaluate(i, regs)) for i in phis]
    return "next", target, {**regs, **dict(values)}


def execute(program, coins, entry):
    """`ChoiceProgram.follow`: one execution. `coins` has the choice numbers of each visited block."""
    at, regs = 0, dict(entry)
    for block in coins:
        insts, term = program.blocks[at]
        for k, inst in enumerate(insts):
            regs = run_one(inst, regs, block[k] if k < len(block) else 0)
            if regs is None:
                return ("undefined",)
        result = jump(term, regs)
        if result[0] != "next":
            return result
        _, at, regs = result
    return ("limit",)


def behaviors(program, entry, limit=200000):
    """Every behavior from one entry state. This is exact: a finite state graph with a cycle diverges.

    `entry` maps (width, number) to a value. A missing register is poison.
    """
    spent = 0

    def freeze(regs):
        return frozenset(regs.items())

    def successors(node):
        nonlocal spent
        spent += 1
        if spent > limit:
            raise Exhausted(f"more than {limit} steps")
        at, regs = node
        insts, term = program.blocks[at]
        states = {regs}
        ends = set()
        for inst in insts:
            after = set()
            for state in states:
                before = dict(state)
                for n in numbers(inst, before):
                    spent += 1
                    if spent > limit:
                        raise Exhausted(f"more than {limit} steps")
                    done = run_one(inst, before, n)
                    if done is None:
                        ends.add(("undefined",))
                    else:
                        after.add(freeze(done))
            states = after
        results = [jump(term, dict(s)) for s in states]
        found.update(ends, (r for r in results if r[0] != "next"))
        return iter({(r[1], freeze(r[2])) for r in results if r[0] == "next"})
    found, start = set(), (0, freeze(entry))
    active, done, stack = {start}, set(), [(start, successors(start))]
    while stack:
        node, rest = stack[-1]
        to = next(rest, None)
        if to is None:
            stack.pop()
            active.discard(node)
            done.add(node)
        elif to in active:
            found.add(("diverges",))
        elif to not in done:
            active.add(to)
            stack.append((to, successors(to)))
    return found


def paths(program, entry, limit=200000):
    """Yield (coins, end) for each execution. `coins` is an argument of `ChoiceProgram.follow`.

    A program that can diverge ends with `Exhausted`.
    """
    spent, stack = 0, [(0, dict(entry), [])]
    while stack:
        spent += 1
        if spent > limit:
            raise Exhausted(f"more than {limit} steps")
        at, regs, coins = stack.pop()
        insts, term = program.blocks[at]
        partial = [(regs, [])]
        for inst in insts:
            after = []
            for state, taken in partial:
                for n in numbers(inst, state):
                    spent += 1
                    if spent > limit:
                        raise Exhausted(f"more than {limit} steps")
                    done = run_one(inst, state, n)
                    if done is None:
                        yield [*coins, [*taken, n]], ("undefined",)
                    else:
                        after.append((done, [*taken, n]))
            partial = after
        for state, taken in partial:
            end, here = jump(term, state), [*coins, taken]
            if end[0] == "next":
                stack.append((end[1], end[2], here))
            else:
                yield here, end


def refutation(source, target, entry, limit=200000):
    """Return (fuel, coins) for `ChoiceProgram.refutes`, or None if this entry state refutes nothing.

    The fuel bounds every source execution. The coins give one target execution that no source
    execution allows. The result is a candidate: the Lean kernel decides.
    """
    ends, fuel = set(), 0
    for coins, end in paths(source, entry, limit):
        ends.add(end)
        fuel = max(fuel, len(coins))
    if any(end[0] != "returns" for end in ends):
        return None
    return next(((fuel, coins) for coins, end in paths(target, entry, limit)
                 if not any(allows(s, end) for s in ends)), None)


def lean_choice_ends(ends):
    """The evidence of `ChoiceProgram.refutes`: a bound for every source execution, and the choices of one target execution."""
    old, new = ends["old"], ends["new"]
    require(old.keys() == {"kind", "fuel", "every"} and old["kind"] == "returns" and old["every"] is True
            and type(old["fuel"]) is int and 1 <= old["fuel"] <= FUEL, "refutation source executions")
    require(new.keys() == {"kind", "coins"} and new["kind"] in ("returns", "undefined"), "refutation target execution")
    coins = new["coins"]
    require(type(coins) is list and 1 <= len(coins) <= FUEL and all(
        type(row) is list and all(type(n) is int and n >= 0 for n in row) for row in coins), "refutation target choices")
    return old["fuel"], lean_list(lean_list(map(str, row)) for row in coins)


def sampled(program, entry, choose, steps):
    """One execution that `choose` controls, or None if it needs more than `steps` instructions."""
    at, regs, coins = 0, dict(entry), []
    while True:
        insts, term = program.blocks[at]
        steps -= 1 + len(insts)
        if steps < 0:
            return None
        coins.append([])
        for inst in insts:
            n = choose(inst) if is_site(inst) else 0
            coins[-1].append(n)
            regs = run_one(inst, regs, n)
            if regs is None:
                return coins, ("undefined",)
        end = jump(term, regs)
        if end[0] != "next":
            return coins, end
        _, at, regs = end


def entry_states(inputs, count, rng):
    """Assignments of the inputs `(location, width)`. A missing input is poison."""
    if sum(w for _, w in inputs) <= 8:
        tables = [[None, *range(1 << w)] for _, w in inputs]
        rows = itertools.islice(itertools.product(*tables), 4 * count)
    else:
        def corner(w):
            top = (1 << w) - 1
            value = rng.choice((None, 0, 1, 2, top, top - 1, 1 << w - 1, (1 << w - 1) - 1, rng.getrandbits(w)))
            return value if value is None else value & top      # The value 2 does not fit in one bit.
        # A freeze and a flag need a poison input, a comparison needs a boundary value.
        fixed = [[None] * len(inputs), [0] * len(inputs), [1] * len(inputs), [(1 << w) - 1 for _, w in inputs]]
        rows = itertools.chain(fixed, ([corner(w) for _, w in inputs] for _ in range(count)))
    for row in rows:
        yield {name: value for (name, _), value in zip(inputs, row) if value is not None}


def find_refutation(source, target, inputs, *, count=64, limit=2000):
    """Search `inputs` and `ends` for `render_choice_refutation`, or return None. The result is a candidate.

    The source is examined completely, so a state with more than `limit` source steps gives no answer.
    The target choices are the corner values and random values: any one of them is sufficient.
    """
    rng, widths = random.Random(1), dict(inputs)
    limited = region_partial.needs_check(source, target)
    for given in entry_states(sorted(inputs), count, rng):
        entry = {(widths[name], location(name)): value for name, value in given.items()}
        try:
            found = list(paths(source, entry, limit))
        except Exhausted:
            continue
        if any(end[0] != "returns" for _, end in found):
            continue
        # No unspecified result can take part in a counterexample (GMIR/InRange.lean).
        if limited and not all(region_partial.follow(source, entry, coins) for coins, _ in found):
            continue
        ends, fuel = {end for _, end in found}, max(len(coins) for coins, _ in found)

        def corner(inst):
            w = inst[2 if inst[0] == "anyext" else 1]
            return rng.choice((0, 1, (1 << w) - 1, 1 << w - 1, rng.getrandbits(w)))

        def runs():
            for fixed in (lambda inst: 0, lambda inst: 1, lambda inst: (1 << inst[2 if inst[0] == "anyext" else 1]) - 1):
                yield sampled(target, entry, fixed, limit)
            for _ in range(24):
                yield sampled(target, entry, corner, limit)
        for run in runs():
            if run and not any(allows(s, run[1]) for s in ends) and not (
                    limited and not region_partial.follow(target, entry, run[0])):
                return given, dict(old=dict(kind="returns", fuel=fuel, every=True), new=dict(kind=run[1][0], coins=run[0]))
    return None


def allows(source, target):
    """`Outcome.Allows` with `ObsRefines`."""
    if source[0] == "undefined":
        return True
    if source[0] != target[0]:
        return False
    return source[0] == "diverges" or source[1] == target[1] and len(source[2]) == len(target[2]) and all(
        a[:2] == b[:2] and a[2] in (POISON, b[2]) for a, b in zip(source[2], target[2]))


def refines(source, target):
    """`SetRefines`: each target behavior has a source behavior that allows it as one joint result."""
    return bool(target) and all(any(allows(s, t) for s in source) for t in target)
