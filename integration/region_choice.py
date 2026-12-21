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

* IMPLICIT_DEF has no Lean instruction. Each instruction that uses its register gets a new
  value each time it executes. All operands of that instruction with the register share the
  value. COPY and PHI are not uses: they pass on that the register has no value. For a PHI
  with other incoming values, and for a physical location, this depends on the path, and a
  flag register of width 1 records it. A freeze is a use, so its result is stable.
* For G_IMPLICIT_DEF the pin does not say if all uses read the same value. LLVM IR undef
  permits a new value for each use. The model gives one value to each execution of the
  definition. `sharing` lists the definitions for which the two readings can give different
  behaviors. A function with such a definition must not get a function verdict.

C2 connects this module to the production proof, refutation and replay. Until then the
production path reports `nondeterministic-value` for these functions. The flags, the poison
rules and the traps come from region_program.py and region_semantics.py, not from here.
"""
import re

from region_core.canon import require
from region_core.exec import POISON
from region_graph import check_operands, integer, opcode_table
from region_program import (LOCATIONS, Program, Unsupported, echo_inst, echo_term, lean_inst, lean_list, lean_term,
                            width)
from region_semantics import function, traps

SITES = ("G_IMPLICIT_DEF", "G_FREEZE", "G_ANYEXT")
REASON = "nondeterministic-value"
UNDEF = re.compile(r"undef:(\d+):(\w+):(\d+)")


class Exhausted(Exception):
    """The enumeration has more states than its limit. This says nothing about the program."""


def pure_choice(ins):
    """The only gap of the instruction is its nondeterministic value."""
    effects = ins["effects"] or {}
    return effects.get("unknowns") == [REASON] and not any(v for k, v in effects.items() if k != "unknowns")


def source(read):
    """The definition or the location that an operand reads."""
    return read.get("def", read.get("loc"))


def undefined_values(graph):
    """The definitions and locations that IMPLICIT_DEF leaves without a value: (on all paths, on some paths).

    A location is always in the second set, because it can have a value before the first write.
    """
    start, copies = set(), []
    for ins in graph["instrs"]:
        key, *extra = ins["opKey"].split(" ")
        if ins["defs"] and (key == "IMPLICIT_DEF" or key == "COPY" and any(map(UNDEF.fullmatch, extra))):
            start.add(ins["id"] + "#0")
        elif key == "COPY":
            copies += [(ins["id"] + "#0", source(r)) for r in ins["reads"] if ins["defs"]]
            copies += [(w["location"], source(w["value"])) for w in ins["writes"]]
    copies += [(t["def"], source(t["value"])) for e in graph["edges"] for t in e["transfer"]]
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
    about the function: use `require_unambiguous` before a function verdict.
    """

    def __init__(self, graph, names=None, order=None):
        self.ambiguous = sharing(graph)
        self.always, self.sometimes = undefined_values(graph)
        self.flags, self.tails = {}, {}
        super().__init__(graph, names, order)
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

    def fresh(self, name, w):
        """The number of a register that MIR does not have."""
        number = max([len(self.index), *(n + 1 for n in self.names.values())])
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
        """The sites before one instruction, and its operands. Each register without a value has one site."""
        sites, taken, result = [], {}, []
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
        if None in uses or len(ins["defs"]) != 1 or ins["writes"]:
            raise Unsupported("unmodeled-opcode")
        for use in uses:
            slot, ty, share = int(use[1]), use[2], int(use[3])
            if not integer(ty):
                raise Unsupported("unmodeled-type")
            if share == slot:
                temporary[slot] = f"{ins['id']}!{slot}"
                sites.append(("pick", width(ty), self.fresh(temporary[slot], width(ty))))
            reads.insert(slot, dict({"def": temporary[share]}, type=ty))
        types = [r["type"] for r in reads]
        if not all(map(integer, [*ins["defs"], *types])):
            raise Unsupported("unmodeled-type")
        w, dst = width(ins["defs"][0]), self.names[name]
        if name in self.always:
            # IMPLICIT_DEF, or a COPY of an undef operand. The sites are at the uses.
            if ins["flags"] or types != ([] if key == "IMPLICIT_DEF" else ins["defs"]):
                raise Unsupported("unmodeled-opcode")
            return []
        if key in SITES:
            want = 0 if key == "G_IMPLICIT_DEF" else 1
            if ins["flags"] or len(reads) != want:
                raise Unsupported("unmodeled-opcode")
            if not reads:
                return [*sites, ("pick", w, dst)]
            atom = self.atom(reads[0])
            if atom[0] != "in":
                raise Unsupported("unmodeled-opcode")
            _, src, v = atom
            if key == "G_FREEZE" and v == w:
                return [*sites, ("freeze", w, dst, src)]
            if key == "G_ANYEXT" and v < w:
                return [*sites, ("anyext", v, w, dst, src)]
            raise Unsupported("operand-type")
        operation = key.partition(":")[0]
        if (operation if operation == "G_SEXT_INREG" else key) not in opcode_table()["operations"]:
            raise Unsupported("unmodeled-opcode")
        check_operands(key, ins["defs"], types)
        return [*sites, self.instruction(dict(ins, opKey=key, reads=reads, valueIdentity="structural", effects=None))]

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


# Definitions with an ambiguous reading


def cyclic(graph):
    """Some block can run again."""
    out = {}
    for e in graph["edges"]:
        out.setdefault(e["from"], set()).add(e["to"])
    done, active = set(), set()

    def visit(root):
        stack = [(root, iter(sorted(out.get(root, ()), key=str)))]
        active.add(root)
        while stack:
            at, rest = stack[-1]
            to = next(rest, None)
            if to is None:
                stack.pop()
                active.discard(at)
                done.add(at)
            elif to in active:
                return True
            elif to not in done:
                active.add(to)
                stack.append((to, iter(sorted(out.get(to, ()), key=str))))
        return False
    return any(b["id"] not in done and visit(b["id"]) for b in graph["blocks"])


def sharing(graph):
    """List (definition, reason) where one value for each definition can differ from one for each use.

    Follow each undefined value to its uses. The two readings agree if each value on the way has one
    use that runs once for each definition, until a freeze or an observation. An undefined branch
    condition is also listed: LLVM IR makes it undefined behavior.

    An IMPLICIT_DEF register has a value for each use in the model, so its uses are not ambiguous.
    The result of an operation that uses it is one value, as for an undef operand.
    """
    lacking = frozenset().union(*undefined_values(graph))
    uses, places, home = {}, {}, {i: b["id"] for b in graph["blocks"] for i in b["instrs"]}

    def use(read, kind, block, result=None):
        if "def" in read:
            uses.setdefault(read["def"], []).append((kind, block, result))
        elif "loc" in read:
            places.setdefault(read["loc"], []).append(kind)
    instrs = {ins["id"]: ins for ins in graph["instrs"]}
    for ins in graph["instrs"]:
        block = home[ins["id"]]
        if ins["opKey"] == "brcond":
            continue
        for r in ins["reads"]:
            kind = "freeze" if ins["opKey"].split(" ")[0] == "G_FREEZE" else "value"
            use(r, kind, block, f"{ins['id']}#0" if ins["defs"] else None)
        for w in ins["writes"]:
            use(w["value"], "place", block, w["location"])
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
    loops, found = cyclic(graph), []
    for name, ins in instrs.items():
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
            reads = uses.get(value, [])
            if not reads:
                break
            (kind, at, result), reason = reads[0], None
            if len(reads) > 1:
                reason = "several uses"
            elif loops and at != block:
                reason = "a use in another block of a function with a loop"
            elif kind == "branch":
                reason = "a branch condition"
            elif kind == "place" and len(places.get(result, ())) > 1:
                reason = "several uses of " + result
            elif kind == "place" and set(places.get(result, ())) - {"observe"}:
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
    op, *flags = key.split("+")
    types = tuple(f"i{a[2] if a[0] == 'in' else a[1]}" for a in args)
    values = [read(regs, a) for a in args]
    if traps(op, types, values):
        return None
    return function(op, tuple(flags), types, (f"i{w}",))(*values)[0]


def run_one(inst, regs, number):
    """`ChoiceInst.run`: the registers after one instruction with one choice number, or None for UB."""
    if not is_site(inst):
        value = evaluate(inst, regs)
        return None if value is None else {**regs, (inst[0], inst[1]): value}
    kind, *rest = inst
    if kind == "pick":
        w, dst = rest
        return {**regs, (w, dst): number % (1 << w)}
    if kind == "freeze":
        w, dst, src = rest
        value = regs.get((w, src), POISON)
        return {**regs, (w, dst): number % (1 << w) if value == POISON else value}
    if kind == "use":
        w, dst, src, flag = rest
        missing = regs.get((1, flag), POISON)
        value = missing if missing == POISON else number % (1 << w) if missing else regs.get((w, src), POISON)
        return {**regs, (w, dst): value}
    v, w, dst, src = rest
    value = regs.get((v, src), POISON)
    high = number % (1 << w) & ~((1 << v) - 1)
    return {**regs, (w, dst): POISON if value == POISON else value | high}


def numbers(inst, regs):
    """Choice numbers that give each result of the instruction once."""
    if not is_site(inst):
        return range(1)
    kind, *rest = inst
    if kind == "pick" or kind == "freeze" and regs.get((rest[0], rest[2]), POISON) == POISON:
        return range(1 << rest[0])
    if kind == "use":
        return range(1 << rest[0] if regs.get((1, rest[3]), POISON) == 1 else 1)
    if kind == "freeze" or regs.get((rest[0], rest[3]), POISON) == POISON:
        return range(1)
    return range(0, 1 << rest[1], 1 << rest[0])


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
