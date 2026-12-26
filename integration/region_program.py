"""Complete programs and the composition proof of Phase 2. Trusted part.

`Program` projects one `FlowGraph/v1` document to the program that
GMIR/Program.lean defines. `render` writes the Lean source of a function-level
proof from a `Composition/v1` document, the two bound graphs and the local
certificates. The search proposes the document. It writes no Lean text.

Lean checks every relation, every step and the final theorem in the kernel.
Lean also prints both programs back, and `check` compares them with the
projection. The reader that made the graphs stays outside Lean.

A claim names two programs: `Program(graph)` for each side. A proof and a
refutation use the same two. A composition can number the new side in another
way, and only its inner steps do: `GMIR/Rename.lean` carries the result to the
numbers of the claim.
"""
import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path
from types import SimpleNamespace

import families
import proof
import region_context
import region_pointer
import region_edges
import region_partial
import region_reads
import region_schedule
import traps
from families import vectors
from family import PARTS, Flagged, atom_width
from mir import FLAGS
from region_core.canon import RegionError, canonical, digest, require
from region_core.contract import REFINES as CONCLUSION, TOTAL
from region_core.storage import overlapping, view
from worker import LEAN_GUARD, run_tree

ROOT = Path(__file__).resolve().parents[1]
# Definitions have the numbers below LOCATIONS and physical registers the others. A register of these classes has a number
# below COMPACT, so the kill set of a composition, which is a bit set, can hold it.
LOCATIONS, COMPACT, NAMED = 1 << 20, 1 << 21, 1 << 40
# The observer of the theorem sees a location from this number on. The kernel compares the number in each proof.
PLACES = f"example : firstLocation = {LOCATIONS} := rfl"
CLASSES = {k: n for n, k in enumerate(("vgpr", "sgpr", "agpr", "ttmp", "w", "x", "b", "h", "s", "d", "q", "r"))}
SPECIAL = {k: n for n, k in enumerate(("scc", "vcc", "vcc_lo", "vcc_hi", "exec", "exec_lo", "exec_hi", "m0", "mode"))}
CHUNK = 1000
SOURCE_BITS = 8

# The families have the Lean text of each operation. Three forms of a key occur in a program:
#
# * the opcode, with its immediate as in `G_SEXT_INREG:8`.
# * `+flag` for each flag, in the order of `mir.FLAGS`: the first flag is the inner condition. A flag makes the value poison
#   when its condition fails: `requireBit condition value`. `flagged` in `integration/fixed.py` states the same condition
#   for a local statement, node for node, and Lean compares the two expressions. GMIR/Flags.lean proves what each
#   condition means.
# * `#slot` for one result of an operation with several results (M01, M02). Such an operation is one instruction of the
#   Lean program for each result. They read the same operands and stand next to each other, so all values come from one
#   evaluation. This is correct because these operations are deterministic: an operation with a choice (Package C) must
#   not be split in this way, because the instructions would choose independently. No flag is legal on these
#   operations, so a key has `+` or `#` and never both.
FLAGGED = frozenset(name for name, op in families.OPERATIONS.items() if op.flags)
# The operations with two different results: the number of operands and the Lean text of each result.
RESULTS = {name: (op.operands, op.lean) for name, op in families.OPERATIONS.items() if type(op.lean) is tuple}
CONTROL = ("phi", "br", "brcond")
# The register of a rounding direction is named after its instruction.
UP = "!up"


class Unsupported(Exception):
    """The function is outside the Lean program model. The message names the gap."""


def width(kind):
    match = re.fullmatch(r"i([1-9][0-9]{0,3})", kind)
    if not match:
        raise Unsupported("unmodeled-type")
    return int(match[1])


def opcode(expr):
    """The generic opcode of one program expression, without flags and result slot. None for a copy or a literal."""
    return re.split("[+#]", expr[1])[0] if expr[0] == "op" else None


def declared(key):
    """The family declaration and the immediate of an operation key, also with flags or a slot."""
    return families.split(re.split("[+#]", key)[0])


def inexact(key):
    """The operation has a rounding direction that changes the result, so its value is a choice."""
    decl, extra = declared(key)
    return bool(decl and decl.rounding and re.fullmatch(decl.immediate.key, extra)) and not families.exact(key)


def permitted(op, outs, ins, extra, args):
    """What the Lean model needs beyond `types`. A family can name the gap."""
    found = op.limits is None or op.limits(outs, ins, extra, args)
    if type(found) is str:
        raise Unsupported(found)
    return found


def can_trap(inst):
    return not is_site(inst) and inst[2][0] == "op" and declared(inst[2][1])[0].traps is not None


def signature(key, w, first):
    """The operation of an instruction with result width `w` and first operand width `first`, for the executor.

    Return (opcode, flags, result types, slot).
    """
    name, _, slot = key.partition("#")
    op, *flags = name.split("+")
    if not slot:
        return op, tuple(flags), (f"i{w}",), 0
    return op, tuple(flags), tuple(f"i{n}" for n in declared(op)[0].outs(first, w)), int(slot)


def is_result(key):
    """The key names one result of an operation with several results."""
    decl = declared(key)[0]
    return decl is not None and decl.outs is not None


def numbering(instrs):
    """The register number of each definition: the position of its instruction. A second result comes after
    all instructions, so a function without such results has the numbers of the earlier model."""
    names, extra = {}, len(instrs)
    for k, ins in enumerate(instrs):
        for slot in range(len(ins["defs"])):
            names[f"{ins['id']}#{slot}"] = extra if slot else k
            extra += bool(slot)
    return names, extra


def location(name):
    """The register number of a physical register. Two names never have one number."""
    text = name.removeprefix("$")
    if text != name and text in SPECIAL:
        return LOCATIONS + (len(CLASSES) << 16) + SPECIAL[text]
    parts = [re.fullmatch(r"([a-z]+)(0|[1-9][0-9]{0,2})", x) for x in text.split("_")] if text != name else [None]
    if all(parts) and parts[0][1] in CLASSES and len(parts) <= 64:
        kind, first = parts[0][1], int(parts[0][2])
        if [x[0] for x in parts] == [f"{kind}{first + k}" for k in range(len(parts))]:
            return LOCATIONS + (CLASSES[kind] << 16) + (first << 6) + len(parts) - 1
    # Any other name is its own number. No kill set can hold it.
    return NAMED + int.from_bytes(name.encode(), "big")


def lean_atom(atom):
    if atom[0] == "in":
        return f"(.input {atom[1]} : Expr {atom[2]})"
    return f"(.lit 0x{atom[2]}#{atom[1]} : Expr {atom[1]})"


def legal_flags(key):
    """The flags of an operation that this model states, in the order of the statement."""
    op = declared(key)[0]
    return [flag for flag in FLAGS if op and op.flags and flag in op.flags]


def flag_tree(key, w, args):
    """A flagged instruction as nested nodes `(op, widths, slot, operands)` over its operand atoms."""
    op, *flags = key.split("+")
    conditions, x = declared(op)[0].flags or {}, Flagged(op, w, args)
    result = x.value
    for flag in flags:
        require(flag in conditions, "instruction flag " + key)
        result = ("node", "require", [w], 0, [conditions[flag](x), result])
    return result


def result_tree(key, w, args):
    """One result of an operation with several results. The node has all of them, and the slot selects one."""
    name, slot = key.split("#")
    op, extra = declared(name)
    widths = [atom_width(a) for a in args]
    outs = op.outs(widths[0], w) if op and op.outs and args else []
    require(2 <= len(outs) <= PARTS and slot.isdecimal() and str(int(slot)) == slot and int(slot) < len(outs)
            and outs[int(slot)] == w and len(args) == op.operands and op.types(outs, widths, extra), "instruction result " + key)
    return ("node", name, outs, int(slot), args)


def tree_of(key, w, args):
    """The expression of an instruction as nested nodes, in the form that Lean prints."""
    if "+" in key:
        return flag_tree(key, w, args)
    if "#" in key:
        return result_tree(key, w, args)
    op, extra = declared(key)
    return op.expand(w, args, extra) if op.expand else ("node", key, [w], 0, args)


def lean_tree(tree):
    if tree[0] != "node":
        return lean_atom(tree)
    _, key, widths, slot, operands = tree
    texts = [lean_tree(x) for x in operands]
    if key == "require":
        text = ".requireBit {} {}".format(*texts)
    else:
        op, extra = declared(key)
        text = families.text(op, texts, operands, extra, slot)
    return f"({text} : Expr {widths[slot]})"


def lean_expr(expr):
    if expr[0] != "op":
        return lean_atom(expr)
    _, key, w, args = expr
    op, extra = declared(key)
    if "+" in key or "#" in key or op.expand:
        return lean_tree(tree_of(key, w, args))
    return families.text(op, [lean_atom(a) for a in args], args, extra)


def lean_inst(inst):
    return f"⟨{inst[0]}, {inst[1]}, {lean_expr(inst[2])}⟩"


def echo_inst(inst):
    """The value that `Inst.json` prints."""
    w, dst, expr = inst
    if expr[0] != "op":
        return [w, dst, list(expr), []]
    nodes = []

    def emit(tree):
        # `Expr.emit` prints the operands from left to right, then the node. It gives a node that it
        # has seen before its first number.
        if tree[0] != "node":
            return list(tree)
        _, op, widths, slot, operands = tree
        item = [op, widths, [emit(x) for x in operands]]
        if item not in nodes:
            nodes.append(item)
        return ["n", nodes.index(item), slot]
    return [w, dst, emit(tree_of(expr[1], w, expr[3])), nodes]


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def lean_term(term):
    if term[0] == "br":
        return f".br {term[1]} {lean_list(map(lean_inst, term[2]))}"
    if term[0] == "brcond":
        return (f".brcond {term[1]} {term[2]} {lean_list(map(lean_inst, term[3]))} "
                f"{term[4]} {lean_list(map(lean_inst, term[5]))}")
    return f".ret {json.dumps(term[1])} {lean_list(f'({w}, {r})' for w, r in term[2])}"


def echo_term(term):
    if term[0] == "br":
        return ["br", term[1], [echo_inst(i) for i in term[2]]]
    if term[0] == "brcond":
        return ["brcond", term[1], term[2], [echo_inst(i) for i in term[3]], term[4],
                [echo_inst(i) for i in term[5]]]
    return ["ret", term[1], [list(o) for o in term[2]]]


class Program:
    """One side as Lean sees it. `names` gives the number of each definition."""
    CHOICES = False     # `region_choice.ChoiceProgram` can have choice sites.
    FLOATS = False      # `region_float.FPProgram` can have floating-point sites too.

    def several(self, ins):
        """`instructions` has a rule for this instruction with several results."""
        return is_result(ins["opKey"].split(" ")[0])

    def __init__(self, graph, names=None, order=None):
        """`order` lists the blocks of the graph in another order. The entry block stays first."""
        instrs = graph["instrs"]
        # A literal operand of a bit-field instruction is the constant that defines the register.
        self.literals = {f"{ins['id']}#0": ins["reads"][0] for ins in instrs
                         if ins["opKey"] == "const" and len(ins["defs"]) == 1 and len(ins["reads"]) == 1
                         and "imm" in ins["reads"][0]}
        self._keys = {ins["id"]: ins["opKey"] for ins in instrs}
        self.index = {ins["id"]: k for k, ins in enumerate(instrs)}
        if any(len(ins["defs"]) > 1 and not self.several(ins) for ins in instrs):
            raise Unsupported("unmodeled-multi-result")
        defined = {f"{ins['id']}#{k}": t for ins in instrs for k, t in enumerate(ins["defs"])}
        plain, self.size = numbering(instrs)
        names = plain if names is None else names
        require(type(names) is dict and names.keys() == defined.keys(), "composition.names definitions")
        numbers = list(names.values())
        if self.size > LOCATIONS:
            raise Unsupported("verifier-limit: instructions")
        require(all(type(n) is int and 0 <= n < LOCATIONS for n in numbers) and
                len(set(numbers)) == len(numbers), "composition.names must be distinct")
        self.names, self.types = names, {k: width(v) for k, v in defined.items()}
        if graph["unknowns"]:
            raise Unsupported("unknown-instruction")
        layout = list(range(len(graph["blocks"]))) if order is None else order
        require(type(layout) is list and sorted(layout) == list(range(len(graph["blocks"]))) and layout[:1] == [0],
                "composition.blockOrder")
        blocks = {graph["blocks"][i]["id"]: k for k, i in enumerate(layout)}
        if graph["blocks"][0]["id"] != graph["entry"]:
            raise Unsupported("entry-block-order")
        exits = {x["block"]: x for x in graph["exits"]}
        final = {x["instr"] for x in graph["exits"]}
        edges = {}
        for edge in graph["edges"]:
            edges.setdefault(edge["from"], []).append(edge)
        # `where` maps (instruction, result slot) to a block and a position: slot 0 to the first Lean instruction
        # of the MIR instruction, and each later slot k of n results to the instruction n - k from the end, so the
        # results are the last instructions in slot order. A write has slot 0.
        self.blocks, self.where = [], {}
        for b, block in enumerate(graph["blocks"][i] for i in layout):
            insts = []
            for name in block["instrs"]:
                ins = instrs[self.index[name]]
                if ins["opKey"] in CONTROL or name in final:
                    continue
                self.where[self.index[name], 0] = (b, len(insts))
                insts.extend(self.instructions(ins))
                count = len(ins["defs"])
                for slot in range(1, count):
                    self.where[self.index[name], slot] = (b, len(insts) - count + slot)
            self.blocks.append((insts, self.terminator(block["id"], edges.get(block["id"], []), exits, blocks)))

    def atom(self, operand, expect=None):
        w = width(operand["type"])
        if expect is not None and w != expect:
            raise Unsupported("operand-type")
        if "def" in operand:
            if self.types.get(operand["def"]) != w:
                raise Unsupported("operand-type")
            return ("in", self.names[operand["def"]], w)
        if "loc" in operand:
            return ("in", location(operand["loc"]), w)
        value = int(operand["imm"], 16)
        if value >> w:
            raise Unsupported("operand-type")
        return ("lit", w, format(value, f"0{(w + 3) // 4}x"))

    def instructions(self, ins):
        """The Lean instructions of one MIR instruction: one for each result. `region_choice.py` adds the choice sites."""
        key = ins["opKey"]
        if not is_result(key):
            return [self.instruction(ins)]
        op, extra = declared(key)
        if ins["flags"]:
            raise Unsupported("instruction-flags")
        if ins["writes"] or any(v for k, v in (ins["effects"] or {}).items() if k != "mayTrap" or not op.traps):
            raise Unsupported("unmodeled-effect")
        args, results = [self.atom(r) for r in ins["reads"]], [width(t) for t in ins["defs"]]
        widths = [atom_width(a) for a in args]
        if ins["valueIdentity"] != "structural" or not families.exact(key) or len(args) != op.operands or \
                len(results) < 2 or results != op.outs(widths[0], results[0]) or not op.types(results, widths, extra) or \
                not permitted(op, results, widths, extra, args):
            raise Unsupported("unmodeled-opcode")
        # Each instruction runs after the earlier ones, and all must read the same values. So none may write an operand.
        targets = [self.names[f"{ins['id']}#{slot}"] for slot in range(len(results))]
        if any(a[0] == "in" and a[1] in targets for a in args):
            raise Unsupported("operand-type")
        return [(w, targets[slot], ("op", f"{key}#{slot}", w, args)) for slot, w in enumerate(results)]

    def instruction(self, ins):
        effects = ins["effects"] or {}
        # A flag that is not legal here, or that this model does not state, is a gap. It is never dropped.
        flags = [f for f in legal_flags(ins["opKey"]) if f in ins["flags"]]
        if len(flags) != len(ins["flags"]):
            raise Unsupported("instruction-flags")
        if any(v for k, v in effects.items() if k != "mayTrap"):
            raise Unsupported("unmodeled-effect")
        if ins["writes"]:
            write, = ins["writes"] if len(ins["writes"]) == 1 else (None,)
            if ins["defs"] or write is None or ins["opKey"] != "COPY" or \
                    any(write[k] is not None for k in ("bitRange", "laneSet", "guard")):
                raise Unsupported("unmodeled-write")
            value = self.atom(write["value"])
            return (value[2] if value[0] == "in" else value[1], location(write["location"]), value)
        if len(ins["defs"]) != 1 or ins["valueIdentity"] != "structural":
            raise Unsupported("nondeterministic-value" if ins["defs"] else "unmodeled-instruction")
        w, dst, key = width(ins["defs"][0]), self.names[ins["id"] + "#0"], ins["opKey"]
        reads = ins["reads"]
        op, extra = declared(key)
        if key == "const" or op and op.copy:
            if len(reads) != 1 or key != "const" and not families.exact(key) or (key == "const") != ("imm" in reads[0]):
                raise Unsupported("unmodeled-opcode")
            return (w, dst, self.atom(reads[0], w))
        if op and op.literals is not None:
            if len(reads) != op.operands:
                raise Unsupported("unmodeled-opcode")
            # Lean takes these operands as literals if each one is a constant of the function. If not, they are registers.
            if all(r.get("def") in self.literals for r in reads[op.literals:]):
                reads = [*reads[:op.literals], *(self.literals[r["def"]] for r in reads[op.literals:])]
        args = [self.atom(r) for r in reads]
        widths = [atom_width(a) for a in args]
        # `types` is the rule of `check_operands`. `limits` is what the Lean model needs beyond it.
        if not (op and families.exact(key) and (len(args) == op.operands or op.variadic and len(args) > op.operands)
                and op.types([w], widths, extra) and permitted(op, [w], widths, extra, args)):
            raise Unsupported("unmodeled-opcode")
        if op.rounding:
            # The result is exact, so the rounding direction does not count (`FixOp.value_scale_zero`).
            args.append(("lit", 1, "0"))
        return (w, dst, ("op", "+".join([key, *flags]), w, args))

    def transfer(self, edge):
        return [(self.types[t["def"]], self.names[t["def"]], self.atom(t["value"], self.types[t["def"]]))
                for t in edge["transfer"]]

    def terminator(self, block, edges, exits, blocks):
        if block in exits:
            leave = exits[block]
            if edges:
                raise Unsupported("unmodeled-control")
            tag = leave["kind"] if leave["instr"] is None else self._keys[leave["instr"]]
            seen = []
            for obs in sorted(leave["observes"], key=lambda o: o["slot"]):
                atom = self.atom(obs["read"], width(obs["type"]))
                if atom[0] != "in":
                    raise Unsupported("unmodeled-observation")
                seen.append((atom[2], atom[1]))
            return ("ret", tag, seen)
        edges = sorted(edges, key=lambda e: e["slot"])
        if len(edges) == 1 and edges[0]["condition"] is None:
            return ("br", blocks[edges[0]["to"]], self.transfer(edges[0]))
        if len(edges) == 2 and all(e["condition"] for e in edges):
            first, second = sorted(edges, key=lambda e: not e["condition"]["when"])
            reads = [self.atom(e["condition"]["read"], 1) for e in (first, second)]
            if first["condition"]["when"] and not second["condition"]["when"] and reads[0] == reads[1] \
                    and reads[0][0] == "in":
                return ("brcond", reads[0][1], blocks[first["to"]], self.transfer(first),
                        blocks[second["to"]], self.transfer(second))
        raise Unsupported("unmodeled-control")

    def echo(self):
        return dict(schema="LeanProgram/v1", blocks=[
            dict(insts=[echo_inst(i) for i in insts], term=echo_term(term)) for insts, term in self.blocks])


program = Program


def model(graphs):
    """The class of both sides. A pair without a nondeterministic value has the deterministic one."""
    from region_choice import ChoiceProgram, nondeterministic
    from region_float import FPProgram, floating
    if any(floating(graphs[s]) for s in ("old", "new")):
        return FPProgram
    return ChoiceProgram if any(nondeterministic(graphs[s]) for s in ("old", "new")) else Program


def programs(graphs):
    """The two programs that a function claim names. A side that supports no verdict raises `Unsupported`."""
    kind = model(graphs)
    sides = {s: kind(graphs[s]) for s in ("old", "new")}
    if kind.CHOICES:
        for side in sides.values():
            side.require_supported()
    return sides


def is_site(inst):
    return type(inst[0]) is str


def wide_anyext(program):
    """A defined operand would exceed the source choice enumeration budget."""
    return any(i[0] == "anyext" and i[2] - i[1] > SOURCE_BITS for body, _ in program.blocks for i in body)


def site_fields(inst):
    """The family declaration of a choice site and its fields by name."""
    site = families.SITES[inst[0]]
    return site, SimpleNamespace(**dict(zip(site.fields, inst[1:], strict=True)))


def target(inst):
    """The register `(width, number)` that an instruction or a choice site writes."""
    if not is_site(inst):
        return inst[:2]
    fields = site_fields(inst)[1]
    return fields.w, fields.dst


STEPS = ("same", "step", "oldOnly", "newOnly", "region", "congruent", "site", "planned", "float")
CERTIFIED = ("region", "planned")      # These steps name a local certificate.


# Lean elaborates each proof in its own task by default. With many small theorems between definitions, the time and the
# memory for these tasks grow faster than the text. The kernel does the same checks in both modes.
SEQUENTIAL = "set_option Elab.async false"


def table(pairs, size):
    """A permutation of the first `size` numbers that holds `pairs`, as the `Shifts` tree of its shifted intervals."""
    there = dict(pairs)
    require(len(set(there.values())) == len(there) and all(0 <= n < size for x in there.items() for n in x),
            "composition.names must be distinct")
    free, taken = [i for i in range(size) if i not in there], set(there.values())
    there.update(zip(free, (i for i in range(size) if i not in taken), strict=True))
    leaves = [(i, there[i]) for i in range(size) if not i or there[i] != there[i - 1] + 1]

    def tree(rows):
        if len(rows) == 1:
            return "(.leaf {} {})".format(*rows[0])
        half = len(rows) // 2
        return f"(.node {rows[half][0]} {tree(rows[:half])} {tree(rows[half:])})"
    return tree(leaves)


def triples(rows, size, name):
    require(type(rows) is list and all(
        type(r) is list and len(r) == size and all(type(x) is int and x >= 0 for x in r) for r in rows), name)
    return lean_list("(" + ", ".join(map(str, r)) + ")" for r in rows)


def marked(rows):
    """The outputs of a region that also gives the complement of a branch condition."""
    require(type(rows) is list and all(type(r) is list and len(r) == 4 and type(r[0]) is bool and
                                       (not r[0] or r[1] == 1) for r in rows), "composition marked outputs")
    triples([r[1:] for r in rows], 3, "outs")
    return lean_list(f"({str(r[0]).lower()}, {r[1]}, {r[2]}, {r[3]})" for r in rows)


def certificate_source(data, rewrite, guarded=False):
    """The Lean source of one local certificate, rebuilt by the proof checker.

    `guarded` permits an assumption. The step `planned` compares the complete rule, also its guard.
    """
    source, result = proof.reconstruct(data, rewrite)
    require(result["status"] == "PROVED" and (guarded or "assumptions" not in result), "composition local certificate")
    require("import AMDGCN" not in source, "composition local certificate target")
    return source


def admissible(contract):
    """The shared (width, id) pairs required by the reconstructed function contract."""
    require(type(contract) is dict and contract.get("conclusion") in (CONCLUSION, TOTAL), "composition.conclusion")
    rule, inputs = contract["admissible"], contract["entry"]["inputs"]
    require(type(rule) is dict and rule.keys() == {"and"} and type(rule["and"]) is list, "contract.admissible")
    slots = []
    for item in rule["and"]:
        require(type(item) is dict and item.keys() == {"defined"} and type(item["defined"]) is int
                and 0 <= item["defined"] < len(inputs), "contract.admissible")
        slots.append(item["defined"])
    require(slots == sorted(set(slots)), "contract.admissible order")
    return sorted((width(inputs[k]["type"]), location(inputs[k]["location"])) for k in slots)


def check_entry(lines, contract):
    if contract is not None:
        rows = [x["definedInputs"] for x in lines if x.keys() == {"definedInputs"}]
        if len(rows) != 1 or canonical(rows[0]) != canonical(admissible(contract)):
            raise Rejected("Lean read a different entry contract")


def lean_entry(contract, witness=None):
    pairs = lean_list(f"({w}, {i})" for w, i in admissible(contract))
    lines = [f"def inputs : EntryContract := ⟨{pairs}⟩",
             'open Lean in #eval IO.println (Json.mkObj [("definedInputs", toJson inputs.defined)]).compress']
    if witness is not None:
        lines.append(f"theorem legal : EntryContract.Holds inputs (entryRegs {witness}) := "
                     f"EntryContract.of_entryRegs inputs (xs := {witness}) (by decide +kernel)")
    return lines


def lean_facts(row):
    require(type(row) is dict and row.keys() == {"defs", "consts", "nz", "stage", "pos", "ctr"},
            "composition.termination.facts")
    require(all(type(row[k]) is int and row[k] >= 0 for k in ("stage", "pos")), "composition.termination rank")
    ctr = row["ctr"]
    require(ctr is None or type(ctr) is list and len(ctr) == 2 and all(type(x) is int and x >= 0 for x in ctr),
            "composition.termination.ctr")
    return ("{ " + f"defs := {triples(row['defs'], 2, 'termination.defs')}, "
            f"consts := {triples(row['consts'], 3, 'termination.consts')}, "
            f"nz := {triples(row['nz'], 2, 'termination.nz')}, stage := {row['stage']}, pos := {row['pos']}, "
            f"ctr := {'none' if ctr is None else f'some ({ctr[0]}, {ctr[1]})'}" + " }")


def steps_of(doc, graphs, real):
    """The two programs as the steps of the document read them. `real` has the programs of the claim."""
    # The steps read the new side in the block order of the old side and with the register numbers of the
    # document. `Program.relabel` and `Program.rename` go back to the program of the claim.
    order = doc.get("blockOrder")
    require(order is None or order != sorted(order), "composition.blockOrder is the identity")
    sides = dict(old=real["old"], new=type(real["new"])(graphs["new"], doc["names"]["new"], order))
    # The steps can be about the old side with one result for each choice of a flag (`FPProgram.choose`).
    selection = doc.get("selection")
    if selection is not None:
        require(real["old"].FLOATS, "composition.selection without a floating-point site")
        sides["old"] = real["old"].chosen(selection)
    # The steps can also read the instructions of a block in another order (`Program.reorder`,
    # `ChoiceProgram.reorder`).
    schedule = doc.get("schedule")
    if schedule is not None:
        require(not real["old"].FLOATS, "composition.schedule with a floating-point site")
        require(type(schedule) is dict and schedule.keys() == {"old", "new"}, "composition.schedule")
        sides = {s: region_schedule.arranged(sides[s], schedule[s]) for s in ("old", "new")}
    return sides


def render(doc, graphs, certificates, compiled=False, contract=None):
    """Lean source for one composition. `certificates` maps a name to (data, rewrite).

    `compiled` is the development mode: each side condition runs as compiled code
    (`native_decide`). That adds an axiom for each use, so its result is never a proof.
    `contract` supplies function entry premises. Without it only the universal lemma is rendered.
    """
    require(doc["conclusion"] in (CONCLUSION, TOTAL), "composition.conclusion")
    total = doc["conclusion"] == TOTAL
    require(total == ("termination" in doc), "composition.termination")
    require(doc["graphs"] == {s: digest(graphs[s]) for s in ("old", "new")}, "composition.graphs")
    from region_float import is_fp, lean_steps
    real = programs(graphs)
    # With a choice site on one side, both sides are a `ChoiceProgram`. A step without a site has the same
    # theorem as before, and `ChoicesSim.det` carries it over.
    choices, floats = real["old"].CHOICES, real["old"].FLOATS
    prefix = "FP" if floats else "Choice" * choices
    if choices and total:
        from region_unread import only_unread_picks, unread
        if not only_unread_picks(real):
            raise Unsupported("nondeterministic-value: total correctness")
    # Each contextual step has its certificate, and a document without facts has no such step.
    region_context.certificates(doc)
    # A step numbers the new side by an instruction of the old side or by a position after all of them.
    # The rename step writes tables as long as the largest number, so a larger one is rejected here.
    # Only the rounding directions extend the limit: `Composer` numbers them after the results of MIR. The other
    # registers that MIR does not have get no number from the document.
    ups = {s: [n for name, n in real[s].names.items() if name.endswith(UP)] for s in ("old", "new")}
    size = max([real["old"].size, *(n + 1 for n in ups["old"])]) + real["new"].size + len(ups["new"])
    # LLVM gives some operations a result on a range of operands only. Then the claim holds in all readings of a
    # poison operand (GMIR/Reading.lean, GMIR/ChoiceReading.lean, GMIR/FPReading.lean), and both sides stay in the range
    # (GMIR/InRange.lean).
    each = region_partial.needs_check(*real.values())
    if vectors.joint.applies(doc):
        require(not compiled, "composition.jointReturn transport")
        return vectors.joint.render(doc, graphs, real, contract)
    if each and total:
        raise Unsupported("unspecified-result: the total conclusion has no proof that each operand is in its range")
    if each and floats and "facts" in doc:
        # `FPProgram.refines_of_factBlocks` gives `Refines` only, and this claim needs `RefinesInEach`.
        raise Unsupported(region_partial.REASON + "contextual facts in a function with a floating-point site have no theorem "
                          "for each reading of a poison operand")
    if each and "selection" in doc:
        # `FPProgram.Refines.chosen` gives `Refines` only.
        raise Unsupported(region_partial.REASON + "a selected result of a fast-math flag has no theorem for each reading "
                          "of a poison operand")
    ranges = {}
    if each:
        try:
            ranges = {s: region_partial.range_proof(real[s], target) for s in ("old", "new")}
        except LookupError as exc:
            raise Unsupported(region_partial.REASON + str(exc)) from exc
    aligned = doc["names"]["new"]
    require(type(aligned) is dict and all(type(n) is int and 0 <= n < size for n in aligned.values()),
            "composition.names range")
    order, schedule, selection = doc.get("blockOrder"), doc.get("schedule"), doc.get("selection")
    sides = steps_of(doc, graphs, real)
    numbers = {sides["new"].names[k]: n for k, n in real["new"].names.items()}
    renamed = any(a != b for a, b in numbers.items())
    count = len(sides["old"].blocks)
    require(len(sides["new"].blocks) == count and len(doc["blocks"]) == count and len(doc["gamma"]) == count,
            "composition block count")
    region_edges.check(doc, sides)
    relations = doc["relations"]
    out = ["import GMIR", "open GMIR", proof.bitwise.BIT_TACTICS,
           "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", PLACES]
    steps = [s for b in doc["blocks"] for s in b["steps"] if s["kind"] in CERTIFIED]
    used = sorted({s["certificate"] for s in steps} | {x["certificate"] for x in doc.get("contexts", [])})
    planned = {s["certificate"] for s in steps if s["kind"] == "planned"}
    cases = {}
    for k, name in enumerate(used):
        require(name in certificates, "composition certificate " + str(name))
        cases[name] = k
        body = proof.namespaced(k, certificate_source(*certificates[name], guarded=name in planned), "")
        out.append(body.replace(proof.AUDIT, ""))
    # Without this the elaborator reduces a theorem type through `BlockSim` and runs the whole
    # instruction list, with a recursion as deep as the function is long. The kernel is not affected.
    out.append(SEQUENTIAL)
    out.append("attribute [local irreducible] BlockSim InstsSim Program.Refines"
               + " ChoiceBlockSim ChoicesSim ChoiceProgram.Refines" * choices
               + " FPBlockSim FPSim FPProgram.Refines" * floats
               + " EachBlock EachSim Program.RefinesInEach" * each
               + " EachChoiceBlock EachChoices ChoiceProgram.RefinesInEach" * (choices and each)
               + " FPEachBlock FPEach FPProgram.RefinesInEach" * (floats and each)
               + " BlockSimOn InstsSimOn InstsSimUnder FactFlow" * ("facts" in doc)
               + " ChoiceBlockSimOn ChoicesSimOn ChoicesSimUnder ChoiceFlow" * (choices and "facts" in doc)
               + " EachBlockOn EachSimOn EachSimUnder" * (each and "facts" in doc)
               + " EachChoiceBlockOn EachChoicesOn" * (choices and each and "facts" in doc)
               + " FPBlockSimOn FPSimOn FPFlow" * (floats and "facts" in doc))
    out.append("namespace Composition")
    triples(doc["kill"], 2, "composition.kill")
    if any(i >= COMPACT for _, i in doc["kill"]):
        raise Unsupported("kill-set-id")
    # A bit set of register ids. The kernel tests a bit of a number in constant time.
    ids = {i for _, i in doc["kill"]}
    far = "".join(f" ||| 1 <<< {i}" for i in sorted(ids) if i >= LOCATIONS)
    out.append(f"def K : Nat := {hex(sum(1 << i for i in ids if i < LOCATIONS))}{far}")
    for k, rel in enumerate(relations):
        require(type(rel) is dict and rel.keys() - {"flips"} == {"pairs", "oldConst", "newConst"}, "composition.relations")
        out.append(f"def R{k} : Rel := ⟨K, {triples(rel['pairs'], 3, 'pairs')}, "
                   f"{triples(rel['oldConst'], 3, 'oldConst')}, {triples(rel['newConst'], 3, 'newConst')}, "
                   f"{triples(rel.get('flips', []), 2, 'flips')}⟩")

    def rel(i):
        require(type(i) is int and 0 <= i < len(relations), "composition relation index")
        return f"R{i}"
    out.append(f"def G : Nat → Rel := {region_reads.by_block(map(rel, doc['gamma']), rel(doc['gamma'][0]))}")
    # With facts, each step also says which facts hold before and after it (GMIR/Facts.lean, GMIR/ChoiceFacts.lean and
    # GMIR/FPFacts.lean).
    facts = region_context.Facts(doc, sides["old"].blocks, lean_inst, {
        name: (f"Case{k}", certificates[name][1]) for name, k in cases.items()}, each) if "facts" in doc else None
    if facts:
        out.extend(facts.header())

    def mapped(name):
        """A list of ordinary instructions in the program of the claim."""
        return name if not choices else f"({name if name != '[]' else '([] : List Inst)'}.map ChoiceInst.det)"
    bodies, proofs, pieces = dict(old=[], new=[]), [], []
    for b, block in enumerate(doc["blocks"]):
        at, current = dict(old=0, new=0), doc["gamma"][b]
        parts, chain, sites_of = dict(old=[], new=[]), [], []
        known, flows = facts.start[b] if facts else None, []     # `flows` has the facts before and after each step.
        for k, step in enumerate(block["steps"]):
            kind = step["kind"]
            require(kind in STEPS, "composition step kind")
            take = dict(old=step["old"], new=step["new"])
            require(all(type(n) is int and n >= 0 for n in take.values()), "composition step size")
            lists = {}
            for side in ("old", "new"):
                insts = sides[side].blocks[b][0][at[side]:at[side] + take[side]]
                require(len(insts) == take[side], "composition step range")
                at[side] += take[side]
                lists[side] = insts
            sites_of.append((step, rel(current), rel(step["to"]), lists["old"], lists["new"]))
            if floats and (kind == "float" or any(is_fp(i) for insts in lists.values() for i in insts)):
                # `region_float.lean_steps` writes this step.
                for side in ("old", "new"):
                    parts[side].append(None)
                if facts:
                    flows.append((known, step["facts"]))
                    known = step["facts"]
                chain.append(None)
                current = step["to"]
                continue
            require(kind != "float", "composition float step")
            if kind == "planned":
                # A changed region that can have choices. Its certificate is about `planRule`, which has none.
                require(choices and facts is None, "composition planned step without a choice or with facts")
                from region_choice import lean_planned_proof, lean_planned_step
                lines, *texts = lean_planned_step(f"{b}_{k}", step, lists["old"], lists["new"],
                                                  f"Case{cases[step['certificate']]}")
                out.extend(lines)
                for side, text in zip(("old", "new"), texts, strict=True):
                    parts[side].append(text)
                if each and not region_partial.settled(lists):
                    raise Unsupported(region_partial.REASON + "a changed region with a choice and an operation "
                                      "without a result for some operands")
                claim = f"{rel(current)} {texts[0]} {texts[1]} {rel(step['to'])} :="
                out.append(f"theorem {'h' if each else 's'}_{b}_{k} : ChoicesSim {claim} "
                           + lean_planned_proof(f"{b}_{k}", step))
                if each:
                    out.append(f"theorem s_{b}_{k} : EachChoices {claim} .plain h_{b}_{k} (by decide +kernel)")
                chain.append(f"s_{b}_{k}")
                current = step["to"]
                continue
            sites = [i for side in ("old", "new") for i in lists[side] if is_site(i)]
            if sites:
                # Only these steps have a rule for a choice. A region with a site needs a certificate about choices.
                from region_choice import lean_site, lean_site_step
                require(kind == "site" and take == dict(old=1, new=1) and len(sites) == 2 or
                        kind in ("oldOnly", "newOnly") and sum(take.values()) == 1, "composition step with a choice")
                texts = {s: "[" + ", ".join("ChoiceInst" + lean_site(i) for i in lists[s]) + "]" if lists[s]
                         else "([] : List ChoiceInst)" for s in ("old", "new")}
                for side in ("old", "new"):
                    parts[side].append(texts[side])
                a, c = (lists[s][0] if lists[s] else None for s in ("old", "new"))
                claim = f"{rel(current)} {texts['old']} {texts['new']} {rel(step['to'])} :="
                out.append(f"theorem {'h' if each else 's'}_{b}_{k} : ChoicesSim {claim} " + lean_site_step(a, c))
                if each:
                    out.append(f"theorem s_{b}_{k} : EachChoices {claim} .sites h_{b}_{k} (by decide +kernel)")
                if facts:
                    out.append(facts.site(b, k, known, step, (rel(current), rel(step["to"])), texts))
                    flows.append((known, step["facts"]))
                    known = step["facts"]
                chain.append(f"{'f' if facts else 's'}_{b}_{k}")
                current = step["to"]
                continue
            require(kind != "site", "composition site step")
            try:
                needs = region_partial.matches(
                    kind, lists, step, facts.instructions(step) if facts and "context" in step else None) if each else None
            except LookupError as exc:
                raise Unsupported(region_partial.REASON + str(exc)) from exc
            shared = kind in ("same", "step")
            if shared:
                require(lists["old"] == lists["new"] and take["old"] >= 1, "composition shared step")
                require(kind == "same" or take["old"] == 1, "composition step size")
                require(take["old"] <= CHUNK, "composition chunk size")
            lifted = each and not shared
            # The value of an operation can depend on the question of the edge (GMIR/ChoiceReading.lean). Then each
            # answer has its own lists and its own theorem.
            edges = choices and lifted and any(region_partial.on_edge(i[2]) for s in lists.values() for i in s)
            if edges and kind == "region":
                raise Unsupported(region_partial.REASON + "the local certificate has one answer for a result that fits on one side only")
            by_edge = {}
            for edge in (False, True) if edges else (False,):
                tag = f"{'x' * edge}_{b}_{k}"
                given_lists = {s: list(map(region_partial.at_edge, x)) for s, x in lists.items()} if edge else lists
                names = {}
                for side in ("old", "new"):
                    if not given_lists[side]:
                        # Keep the empty list in the body: the block term then equals the step terms as written.
                        names[side] = "[]"
                        continue
                    names[side] = f"c_{b}_{k}" if shared else f"{side[0]}{tag}"
                    if side == "old" or not shared:
                        out.append(f"def {names[side]} : List Inst := {lean_list(map(lean_inst, given_lists[side]))}")
                claim = f"{rel(current)} {names['old']} {names['new']} {rel(step['to'])} :="
                # In each reading, a shared step has its own rule. Each other step starts from the plain reading.
                head = f"theorem {'i' if lifted else 's'}{tag} : {'EachSim' if each and shared else 'InstsSim'} {claim}"
                if choices and each and shared:
                    head = f"theorem s{tag} : EachChoices {rel(current)} {mapped(names['old'])} {mapped(names['new'])} {rel(step['to'])} :="
                if kind == "same":
                    require(step["to"] == current, "composition same step relation")
                    out.append(f"{head} .same (by decide +kernel)")
                elif kind == "step":
                    out.append(f"{head} .step (by decide +kernel)")
                elif kind == "oldOnly":
                    require(take == dict(old=1, new=0), "composition oldOnly size")
                    out.append(f"{head} .oldOnly (by decide +kernel)")
                elif kind == "newOnly":
                    require(take == dict(old=0, new=1), "composition newOnly size")
                    # A division of the new side alone needs a known divisor that never traps.
                    lemma = "safeOnly" if can_trap(given_lists["new"][0]) else "newOnly"
                    out.append(f"{head} .{lemma} (by decide +kernel)")
                else:
                    # `flips` marks the outputs that are the complement of the old value, in the order of `outs`.
                    flips = step.get("flips")
                    require(flips is None or type(flips) is list and len(flips) == len(step["outs"]) and any(flips),
                            "composition step flips")

                    # The first `keep` outputs come from shared producers that joined the region. `slots` gives the output
                    # of the certificate for each other one, if two of them have the same output there.
                    count_outs = len(step["outs"])
                    keep, slots = step.get("keep", 0) if kind == "region" else 0, step.get("slots")
                    require(type(keep) is int and 0 <= keep < count_outs, "composition step keep")
                    require("slots" not in step or kind == "region" and type(slots) is list and len(slots) == count_outs - keep
                            and all(type(n) is int for n in slots) and slots == sorted(slots)
                            and sorted(set(slots)) == list(range(len(set(slots)))) and len(set(slots)) < len(slots),
                            "composition step slots")

                    def outputs(at):
                        rows = [step["outs"][n] for n in at]
                        return triples(rows, 3, "outs") if flips is None else marked(
                            [[flips[n], *r] for n, r in zip(at, rows, strict=True)])
                    proper = range(keep, count_outs)
                    certified = proper if slots is None else [keep + slots.index(n) for n in sorted(set(slots))]
                    ins, outs = triples(step["ins"], 3, "ins"), outputs(range(count_outs))
                    ca, cb = triples(step["oldConst"], 3, "oldConst"), triples(step["newConst"], 3, "newConst")
                    head_rule = f"{'regionRule' if flips is None else 'flipRule'} {names['old']} {names['new']} {ins} {ca} {cb}"
                    rule = f"{head_rule} {outs}"
                    lemma, given = "region" if flips is None else "flipRegion", ""
                    if "context" in step:
                        # The local statement has the facts before the step as premises (`InstsSimUnder.context`).
                        require(kind == "region" and facts is not None, "composition step context")
                        out.extend(facts.region(
                            b, k, known, step, names, (rel(current), rel(step["to"])), ins, cb,
                            marked([[f, *r] for f, r in zip(flips or [False] * count_outs, step["outs"], strict=True)]),
                            f"Case{cases[step['certificate']]}", certificates[step["certificate"]][1]))
                    elif "traps" in step:
                        # The new side can trap, or the local statement is about divisions that can (`InstsSim.traps`).
                        # The numbers name conditions of `oldConds` and `newConds`. Lean computes both lists.
                        names_of = step["traps"]
                        require(type(names_of) is dict and names_of.keys() == {"assume", "show", "shared", "all"} and all(
                            type(x) is list and all(type(n) is int and n >= 0 for n in x) for x in names_of.values()),
                            "composition step traps")
                        assume, show, common, every = (lean_list(map(str, names_of[x]))
                                                       for x in ("assume", "show", "shared", "all"))
                        cs = f"(pick (oldConds {names['old']} {ins} {ca}) {assume})"
                        ct = f"(pick (newConds {names['new']} {ins} {cb}) {show})"
                        lemma, given = "traps" if flips is None else "flipTraps", f" (us := {common}) (ks := {every})"
                        local = f"{head_rule} {outputs(certified)}"
                        if kind == "region":
                            case = f"Case{cases[step['certificate']]}"
                            guarded = certificates[step["certificate"]][1].startswith(traps.HEADER.encode() + b"\n")
                            shown = f"guardRule {cs} {ct} ({local})" if guarded else local
                            out.append(f"theorem b{tag} : {shown} = {case}.rewrite := rfl")
                            proved = f"b{tag} ▸ {case}.verified"
                            proved = f"guardRule_valid.1 ({proved})" if guarded else f".plain ({proved})"
                        else:
                            require(len(step["outs"]) == 1 and flips is None, "composition congruent outputs")
                            proved, guarded = ".plain (regionRule_refl rfl)", False
                        require(guarded or not names_of["assume"] and not names_of["show"], "composition step traps")
                        out.append(f"theorem w{tag} : TrapValid {cs} {ct} ({local}) := {proved}")
                        base = f"w{tag}"
                        if slots is not None:
                            base = f"d{tag}"
                            out.append(f"theorem {base} : TrapValid {cs} {ct} ({head_rule} {outputs(proper)}) := "
                                       f".at {lean_list(map(str, slots))} w{tag} rfl rfl")
                        out.append(f"theorem v{tag} : TrapValid {cs} {ct} ({rule}) := "
                                   + f"TrapValid.{'keep' if flips is None else 'flipKeep'} rfl (" * keep + base + ")" * keep)
                    elif kind == "region":
                        case = f"Case{cases[step['certificate']]}"
                        local = f"{head_rule} {outputs(certified)}"
                        out.append(f"theorem b{tag} : {local} = {case}.rewrite := rfl")
                        out.append(f"theorem w{tag} : ({local}).Valid := b{tag} ▸ {case}.verified")
                        base = f"w{tag}"
                        if slots is not None:
                            base = f"d{tag}"
                            out.append(f"theorem {base} : ({head_rule} {outputs(proper)}).Valid := "
                                       f".at {lean_list(map(str, slots))} w{tag} rfl rfl")
                        out.append(f"theorem v{tag} : ({rule}).Valid := "
                                   + f"{'regionRule' if flips is None else 'flipRule'}_keep rfl (" * keep + base + ")" * keep)
                    else:
                        require(len(step["outs"]) == 1 and flips is None, "composition congruent outputs")
                        out.append(f"theorem v{tag} : ({rule}).Valid := regionRule_refl rfl")
                    if "context" not in step:
                        out.append(f"{head} .{lemma}{given} v{tag} {'rfl ' if given else ''}(by decide +kernel)")
                if lifted:
                    under = "context" in step
                    if under and edges:
                        raise Unsupported(region_partial.REASON + "contextual facts have one answer for a result that fits on one side only")
                    lemma = f".plain i{tag} (by decide +kernel)"
                    if needs is not None:
                        # The kernel compares each condition of the new side with the named condition of the old side.
                        pairs = lean_list(f"({n}, {str(swap).lower()})" for n, swap in needs)
                        rule, of = (f".context (C := X{tag}) (qs := {facts.used(known, step)})", "rfl ") if under else (".region", "")
                        lemma = f"{rule} (ins := {ins}) (ca := {ca}) (cb := {cb}) (ks := {pairs}) {of}i{tag} rfl (by decide +kernel)"
                    sim = f"EachSimUnder {facts.list(known)}" if under else "EachSim"
                    out.append(f"theorem {'r' if choices else 's'}{tag} : {sim} {claim} {lemma}")
                by_edge[edge] = names
            for side in ("old", "new"):
                parts[side].append(mapped(by_edge[False][side]))
            if choices and lifted and "context" not in step:
                claim = f"{rel(current)} {parts['old'][-1]} {parts['new'][-1]} {rel(step['to'])} :="
                rule = f".detEdges r_{b}_{k} rx_{b}_{k} rfl rfl" if edges else f".det r_{b}_{k} (by decide +kernel)"
                out.append(f"theorem s_{b}_{k} : EachChoices {claim} {rule}")
            if facts:
                out.append(facts.step(b, k, at["old"] - take["old"], take["old"], known, step, "context" in step,
                                      (rel(current), rel(step["to"])), by_edge[False],
                                      {s: parts[s][-1] for s in parts} if choices and each else None))
                flows.append((known, step["facts"]))
                known = step["facts"]
            name = f"{'f' if facts else 's'}_{b}_{k}"
            chain.append(f"({'ChoicesSimOn' if facts else 'ChoicesSim'}.det {name})" if choices and not each else name)
            current = step["to"]
        if floats:
            lines, parts, chain = lean_steps(b, [(*row, None if proof is None else texts, proof) for row, *texts, proof in zip(
                sites_of, parts["old"], parts["new"], chain, strict=True)], each, facts, flows)
            out.extend(lines)
        for side in ("old", "new"):
            require(at[side] == len(sides[side].blocks[b][0]), "composition steps do not cover the block")
            # A program is a list of names. One literal with all blocks costs more than linear time.
            bodies[side].append(f"{side}Block_{b}")
            out.append(f"def {side}Block_{b} : {prefix}Block := "
                       f"⟨{region_reads.joined(parts[side])}, {lean_term(sides[side].blocks[b][1])}⟩")
        pieces.append(list(zip(parts["old"], [step["old"] for step in block["steps"]], strict=True)))
        term = f"(.nil _{' _' * (bool(facts) + floats)})"
        for name in reversed(chain):
            term = f"({name}.append {term})"
        claim, jump = (("FPEachBlock" if floats else "EachChoiceBlock" if choices else "EachBlock") if each else prefix + "BlockSim") + " G", ""
        if facts:
            lemmas, jump = facts.joins.block(b, sides["old"].blocks[b][1], known)
            proofs.extend(lemmas)
            on = ("EachChoiceBlockOn" if choices else "EachBlockOn") if each else prefix + "BlockSimOn"
            claim, jump = f"{on} P G (P {b})", jump + " "
        end = region_edges.jump(proofs, doc, sides, b, b, rel(current))
        proofs.append(f"theorem blk_{b} : {claim} {rel(doc['gamma'][b])} {bodies['old'][-1]} "
                      f"{bodies['new'][-1]} := .mk {term} {jump}{end}")
    if facts:
        facts.joins.finish()
    # The type `Program` holds only valid programs. The kernel checks that each jump target exists. `FPProgram` also has the
    # condition that each instruction has a meaning in its denormal mode (`FPInst.direct`).
    kind, valid = prefix + "Program", ", by decide +kernel" * (2 if floats else 1)
    first = "Steps" if schedule is not None else ""
    chosen = "Chosen" if selection is not None else ""
    out.append(f"def old{first or chosen} : {kind} := ⟨{lean_list(bodies['old'])}{valid}⟩")
    # Each stage has a name for its program and for its theorem. The last one is the claim.
    stages = ["Aligned"] * (order is not None or renamed) + ["Placed"] * (order is not None and renamed) + [""]
    out.append(f"def new{first or stages[0]} : {kind} := ⟨{lean_list(bodies['new'])}{valid}⟩")
    if schedule is not None:
        back_to = {s: lean_list(lean_list(map(str, row)) for row in region_schedule.codes(schedule[s]))
                   for s in ("old", "new")}
        out.append(f"def old : {kind} := oldSteps.reorder {back_to['old']}")
        out.append(f"def new{stages[0]} : {kind} := newSteps.reorder {back_to['new']}")
    if order is not None:
        back = [order.index(k) for k in range(count)]
        out.append(f"def new{stages[1]} : {kind} := newAligned.relabel "
                   f"{lean_list(map(str, back))} {lean_list(map(str, order))}")
    if renamed:
        size = max([*numbers, *numbers.values(), *real["old"].names.values()]) + 1
        # `Refines.rename` is about the program of the steps, and this is the selected one if there is a selection.
        reader = real["old"] if selection is None else sides["old"]
        there, base = region_reads.layout(reader, size)
        out.append(f"def written : Layout := {there}")
        out.append(f"def numbers : Shifts := {table(numbers, size)}")
        out.append(f"def new : {kind} := new{stages[-2]}.rename (tableMap {size} numbers)")
    out.extend(proofs)
    spine = "(.nil _)"
    for b in reversed(range(count)):
        spine = f"(.cons blk_{b} {spine})"
    refines = "RefinesInEach" if each else "Refines"
    lift = f"{kind}.{'refinesInEach' if each else 'refines'}_of_" + ("factBlocks P G rfl" if facts else "blocks G")
    out.append(f"theorem top{first or stages[0] or chosen} : old{first or chosen}.{refines} new{first or stages[0]} := "
               f"{lift} (by decide +kernel) {spine}")
    if schedule is not None:
        # The kernel checks that each moved instruction is independent of those that it passes.
        out.append(f"theorem top{stages[0]} : old.{refines} new{stages[0]} := "
                   f"{kind}.{refines}.reorder topSteps (by decide +kernel) (by decide +kernel)")
    if order is not None:
        # The kernel checks that the two lists are inverse and keep the entry block first.
        out.append(f"theorem top{stages[1] or chosen} : old{chosen}.{refines} new{stages[1]} := "
                   f"{kind}.{refines}.relabel topAligned (by decide +kernel)")
    if renamed:
        # The kernel checks that the table is injective, and that the old side reads no unwritten register.
        out.extend(region_reads.theorems(reader, pieces if schedule is None else None, base, "old" + chosen))
        out.append(f"theorem top{chosen} : old{chosen}.{refines} new := {kind}.{refines}.rename top{stages[-2]} "
                   "(by decide +kernel) reads rfl")
    if selection is not None:
        choice = lean_list(lean_list("none" if k is None else f"some {k}" for k in row) for row in selection)
        out.append(f"def old : {kind} := {real['old'].lean()}")
        out.append(f"theorem top : old.Refines new := FPProgram.Refines.chosen {choice} topChosen (Eq.refl _)")
    statement, proved = f"{kind}.Refines Composition.old Composition.new", "top"
    if each:
        # The kernel computes the bounds again from the certificate, for the two programs of the claim.
        for side, (registers, bounds) in ranges.items():
            shown = side if choices else side + ".withChoices"
            out.append(f"theorem range_{side} : {shown}.InRange := {'FP' if floats else 'Choice'}Program.inRange_of_rangesOK "
                       f"(T := {registers}) (Γ := {bounds}) (by decide +kernel)")
        out.append(f"theorem inRange : {kind}.RefinesInRange old new := ⟨top, range_old, range_new⟩")
        statement, proved = f"{kind}.RefinesInRange Composition.old Composition.new", "inRange"
    if total:
        # The old side returns on each admissible input. The kernel decides the rank certificate.
        ins = admissible(contract)
        term = doc["termination"]
        require(type(term) is dict and term.keys() == {"inputs", "facts"} and type(term["facts"]) is list
                and len(term["facts"]) == count, "composition.termination")
        require(term["inputs"] == [list(x) for x in ins], "composition.termination.inputs")
        out.extend(lean_entry(contract))
        given = lean_list(f"({w}, {i})" for w, i in ins)
        out.append(f"def T : Nat → TermFacts := {region_reads.by_block(map(lean_facts, term['facts']), '{}')}")
        args = f"(killSet {unread(real['old'].blocks)}) top (by decide +kernel) rfl" if choices else "top"
        out.append(f"theorem total : old.Total new (DefinedOn {given}) := "
                   f"{kind}.total_of_certificate (Γ := T) {args} (by decide +kernel) (by decide +kernel)")
        statement, proved = f"{kind}.Total Composition.old Composition.new (GMIR.DefinedOn {given})", "total"
    elif contract is not None:
        require(contract["conclusion"] == doc["conclusion"], "composition.conclusion")
        out.extend(lean_entry(contract))
        claim = "RefinesInRange" if each else "Refines"
        statement = f"{kind}.{claim}On Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)"
        out.append(f"theorem restricted : old.{claim}On new (EntryContract.Holds inputs) := "
                   f"{kind}.{claim}.restrict {proved}")
        proved = "restricted"
    out.append("end Composition")
    out.append((COMPILED_TRAILER if compiled else TRAILER).replace(
        "_root_.GMIR.Program.Refines Composition.old Composition.new := Composition.top",
        f"_root_.GMIR.{statement.replace('(GMIR.', '(_root_.GMIR.')} := Composition.{proved}"))
    text = "\n".join(out) + "\n"
    if compiled:
        at = text.index("namespace Composition\n")
        text = text[:at] + text[at:].replace("(by decide +kernel)", "(by native_decide)")
    return text, real, "GMIR." + statement


TRAILER = '''
theorem composed : _root_.GMIR.Program.Refines Composition.old Composition.new := Composition.top
open Lean in
#eval IO.println (Json.mkObj [("old", Composition.old.json), ("new", Composition.new.json)]).compress
open Lean in
run_cmd do
  let axs ← collectAxioms ``composed
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  IO.println (Json.mkObj [("composed", toJson (axs.map Name.toString))]).compress
'''
COMPILED_TRAILER = '''
theorem composed : _root_.GMIR.Program.Refines Composition.old Composition.new := Composition.top
open Lean in
#eval IO.println (Json.mkObj [("old", Composition.old.json), ("new", Composition.new.json)]).compress
open Lean in
run_cmd do
  let axs ← collectAxioms ``composed
  IO.println (Json.mkObj [("compiled", toJson (axs.map Name.toString))]).compress
'''
THEOREM = "GMIR.Program.Refines Composition.old Composition.new"
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


RESTRICTED = "GMIR.Program.RefinesOn Composition.old Composition.new (GMIR.EntryContract.Holds Composition.inputs)"
REFUTATION = "¬ GMIR.Program.RefinesOn Refutation.old Refutation.new (GMIR.EntryContract.Holds Refutation.inputs)"
FUEL = 100000


def stop(kind):
    """The ending of a run that stops: `returns` or `undefined`."""
    return dict(kind=kind, fuel=FUEL)


def lean_ending(end):
    """The Lean evidence `Ending` for one side of a refutation."""
    require(type(end) is dict and end.get("kind") in ("returns", "undefined", "diverges"), "refutation ending kind")

    def count(key, low):
        require(type(end[key]) is int and low <= end[key] <= FUEL, "refutation ending " + key)
        return end[key]
    if end["kind"] != "diverges":
        require(end.keys() == {"kind", "fuel"}, "refutation ending fields")
        return f"(.stop {count('fuel', 1)})"
    require(end.keys() == {"kind", "lead", "period", "keep"}, "refutation ending fields")
    return f"(.cycle {count('lead', 0)} {count('period', 1)} {triples(end['keep'], 2, 'refutation ending keep')})"


def shared_storage(names):
    """A location that shares storage with another one or whose register is unknown, or None.

    The lanes of one vector shape are separate storage. Each other pair of views of one register is rejected.
    """
    views = {}
    for register, form in sorted((view(x) or (x, None) for x in names), key=str):
        if views.setdefault(register, form) != form:
            return register
    return overlapping(views)


def render_refutation(graphs, inputs, ends, contract):
    """Lean text that refutes the claim on one entry state. `inputs` maps a location to a number.

    The contract gives the type of each input. An instruction need not read an
    input: a return or a merge can observe its entry value.
    `ends` says for each side how its run ends and gives the evidence. The
    kernel checks the evidence, the kinds and the difference.
    With the total conclusion in `contract` the theorem refutes that conclusion:
    the kernel also checks that the entry state is an admissible input.
    """
    sides = programs(graphs)
    types = {x["location"]: x["type"] for x in contract["entry"]["inputs"]}
    require(type(inputs) is dict and type(ends) is dict and ends.keys() == {"old", "new"}, "refutation inputs")
    # A family can need the difference for each value of the registers that `inputs` omits.
    placed = any([family.refutation(graphs, inputs, sides) for family in families.FAMILIES if family.refutation])
    # The inputs are independent. A proof can use that, because it covers more states. A refutation cannot: two views
    # of one register, also of two functions, have values that no machine state gives.
    shared = shared_storage([x for x in {*types, *inputs} if not region_pointer.described(x)])
    require(not shared, f"a refutation cannot select registers that share storage: {shared}")
    choices, each = sides["old"].CHOICES, region_partial.needs_check(*sides.values())
    if placed and each:
        # `refutesAbove` runs both sides with poison registers and does not examine the operands in each reading.
        raise Unsupported(region_partial.REASON + "a refutation for each value of a register examines no operand range")
    require(all(type(e) is dict and type(e.get("kind")) is str for e in ends.values()), "refutation ending kind")
    kinds = {e["kind"] for e in ends.values()}
    total = contract["conclusion"] == TOTAL
    if placed and (total or kinds != {"returns"}):
        raise Unsupported("a refutation for each value of a register needs two functions that return")
    plain = None
    if choices:
        from region_unread import deterministic, only_unread_picks, range_reads, unread
        if total and not only_unread_picks(sides):
            raise Unsupported("nondeterministic-value: total correctness")
        if placed or "diverges" in kinds:
            plain = deterministic(sides)
            if plain is None:
                raise Unsupported("cycle or aperture refutation requires deterministic programs after unread choices")
            source = ends["old"].copy()
            require(source.pop("every", None) is True, "refutation source executions")
            ends = dict(ends, old=source)
            choices = False
    if choices:
        # One target execution, and a kernel check of EVERY source execution from the same entry state.
        from families.choices import minimum_proof, wide_minimum
        from region_choice import lean_choice_ends
        fuel, coins = lean_choice_ends(ends)
        floats = sides["old"].FLOATS
    else:
        evidence = {s: lean_ending(ends[s]) for s in ("old", "new")}
    entry, state = [], {}
    for name, value in sorted(inputs.items()):
        require(type(name) is str and type(value) is int and name in types, "refutation input " + str(name))
        w = width(types[name])
        require(0 <= value < 1 << w, "refutation input value")
        entry.append(f"({w}, {location(name)}, {value})")
        state[w, location(name)] = value
    try:
        if not (choices and floats):
            region_partial.require_whole_lanes(sides["new"], graphs["new"], state, ends["new"]["coins"] if choices else None)
        elif types.keys() - inputs.keys() and region_partial.joined_lanes(sides["new"], graphs["new"]):
            raise LookupError("no evaluator follows a poison lane through a floating-point program")
    except LookupError as exc:
        raise Unsupported(f"bitcast-poison: {exc}") from exc
    ranges = {}
    if each:
        try:
            if choices and floats:
                # `FPProgram.refutes` runs the target with symbolic bits. So the claim has the range of each execution.
                ranges = {s: region_partial.range_proof(sides[s], target) for s in ("old", "new")}
            # The kernel decides it again. This gives the reason, and it examines one source execution only.
            for side in ("old", "new") if not ranges else ():
                if not choices or side == "new":
                    region_partial.require_decided(sides[side], state, ends["new"]["coins"] if choices else None)
        except LookupError as exc:
            raise Unsupported(region_partial.REASON + str(exc)) from exc
    start = f"(entryRegs {lean_list(entry)})"
    # Only fixed hardware parameters may be filled here. The universal
    # theorem below proves independence before we instantiate a legal state.
    extra = [f"({width(types[k])}, {location(k)}, 0)"
             for k in sorted(region_pointer.fixed(graphs) & types.keys())] if placed else []
    complete = lean_list(entry + extra)
    out = ["import GMIR", "open GMIR", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", PLACES,
           "namespace Refutation", *lean_entry(contract, complete)]
    domain = "(GMIR.EntryContract.Holds Refutation.inputs)"
    if choices:
        kind = "FPProgram" if floats else "ChoiceProgram"
        out += [f"def {side} : {kind} := {sides[side].lean()}" for side in ("old", "new")]
        if each and floats:
            statement = f"GMIR.FPProgram.RefutedInRangeOn Refutation.old Refutation.new {domain}"
            for side, (registers, bounds) in ranges.items():
                out.append(f"theorem range_{side} : {side}.InRange := FPProgram.inRange_of_rangesOK "
                           f"(T := {registers}) (Γ := {bounds}) (by decide +kernel)")
            out.append(f"theorem top : old.RefutedInRangeOn new (EntryContract.Holds inputs) := FPProgram.refutedInRangeOn (z := {lean_list(entry)}) "
                       f"(fuel := {fuel}) (coins := {coins}) legal (by decide +kernel) range_old range_new")
        elif floats:
            # The pin leaves a part of the NaN results to the target. The refutation holds for each target.
            statement = f"GMIR.FPProgram.RefutedOn Refutation.old Refutation.new {domain}"
            out.append(sides["old"].refutation(sides["new"], entry, fuel, coins))
        elif each:
            # The same execution refutes the claim in each reading, because each operand in it is in its range.
            claim = "TotalRefutedInRange" if total else "RefutedInRangeOn"
            statement = f"GMIR.ChoiceProgram.{claim} Refutation.old Refutation.new {domain} (GMIR.{start[1:]} {coins}"
            if idle := unread(sides["old"].blocks):
                tracked = range_reads(sides["old"].blocks)
                proof = (f"by apply ChoiceProgram.refutedInRangeOn_without (killSet {idle}) {tracked} {fuel} legal "
                         "<;> decide +kernel")
            else:
                proof = (f"⟨legal, ChoiceProgram.not_allowsInSomeAt (fuel := {fuel}) (by decide +kernel), "
                         f"ChoiceProgram.decidedAt_of_decides (fuel := {fuel}) (by decide +kernel), "
                         "by decide +kernel, by decide +kernel⟩")
            if total:
                proof = f"ChoiceProgram.totalRefutedInRange_of_refuted ({proof})"
            out.append(f"theorem top : old.{claim} new (EntryContract.Holds inputs) {start} {coins} := {proof}")
        else:
            claim = "Total" if total else "RefinesOn"
            statement = f"¬ GMIR.ChoiceProgram.{claim} Refutation.old Refutation.new {domain}"
            args = f"(fuel := {fuel}) (coins := {coins}) legal (by decide +kernel)"
            proof = f"ChoiceProgram.not_refinesOn_of_refutes (z := entryRegs {lean_list(entry)}) {args}"
            if wide_minimum(sides["old"], sides["new"]):
                require(fuel == 1, "single-block source fuel")
                proof = minimum_proof(coins)
            else:
                if idle := unread(sides["old"].blocks):
                    proof = f"ChoiceProgram.not_refinesOn_without (killSet {idle}) (by decide +kernel) ({proof})"
                if wide_anyext(sides["old"]):
                    # An inactive extension can leave a small choice product that patterns cannot separate.
                    symbolic = f"ChoiceProgram.not_refinesOn_of_symbolic (p := old) (q := new) (z := {lean_list(entry)}) {args}"
                    proof = f"by\n  first\n  | exact {symbolic}\n  | exact {proof}"
            if total:
                # Give tactic proofs the negated refinement as their expected type.
                proof = f"fun h => absurd h.2 ({proof})"
            out.append(f"theorem top : ¬ old.{claim} new (EntryContract.Holds inputs) := {proof}")
        # The recorded kind of the target end is part of the evidence, so the kernel checks it too.
        ending = ".done _" if ends["new"]["kind"] == "returns" else ".undef"
        run = "(new.at .none)" if floats else "new"
        out.append(f"theorem ends : (match {run}.follow {coins} (Program.init (entryRegs {lean_list(entry)})) with "
                   f"| {ending} => true | _ => false) = true := by decide +kernel")
        out.append("end Refutation")
        out.append(refuted(statement))
        return "\n".join(out) + "\n", sides, statement
    if plain is not None:
        out.append("namespace Plain")
    for side in ("old", "new"):
        body = plain[side] if plain is not None else sides[side].blocks
        blocks = [f"⟨{lean_list(map(lean_inst, insts))}, {lean_term(term)}⟩" for insts, term in body]
        out.append(f"def {side} : Program := ⟨{lean_list(blocks)}, by decide +kernel⟩")
    out.append(f"theorem ends : (old.endsAs (entryRegs {lean_list(entry)}) {evidence['old']} .{ends['old']['kind']} && "
               f"new.endsAs (entryRegs {lean_list(entry)}) {evidence['new']} .{ends['new']['kind']}) = true := "
               "by decide +kernel")
    given_ends = f"(eo := {evidence['old']}) (en := {evidence['new']})"
    statement = f"¬ GMIR.Program.RefinesOn Refutation.old Refutation.new {domain}"
    # A projected cycle must refute refinement first. Only the original
    # programs can supply the refinement conjunct of the requested Total.
    direct_total = total and plain is None
    if each:
        # The kernel runs both sides, and it examines the operands of each operation with a range.
        given_ends = f"(eo := {evidence['old']}) (ends := fun _ => {evidence['new']})"
        decided = ", ".join("ChoiceProgram.decidedAt_of_decides (fuel := {}) (by decide +kernel)".format(
            ends[s].get("fuel", 1)) for s in ("old", "new"))
        kind, given, lemma = "RefutedInRangeOn", domain + " ", f"legal, Program.not_refinesInSomeAt {given_ends}"
        if direct_total:
            given = f"(GMIR.DefinedOn {lean_list(f'({w}, {i})' for w, i in admissible(contract))}) "
            kind = "TotalRefutedInRange"
            lemma = f"legal, Program.not_totalInSomeAt {given_ends}"
        out.append(f"theorem top : old.{kind} new {given.replace('GMIR.', '')}{start} := "
                   f"⟨{lemma} (by decide +kernel), {decided}⟩")
        statement = f"GMIR.Program.{kind} Refutation.old Refutation.new {given}(GMIR.{start[1:]}"
    elif direct_total:
        given = lean_list(f"({w}, {i})" for w, i in admissible(contract))
        statement = f"¬ GMIR.Program.Total Refutation.old Refutation.new (GMIR.DefinedOn {given})"
        out.append(f"theorem top : ¬ old.Total new (DefinedOn {given}) := "
                   f"fun h => Program.not_refinesOn_of_refutes {given_ends} legal (by decide +kernel) h.2")
    elif placed:
        out.append(f"theorem each (t : Regs) (h : (entryRegs {lean_list(entry)}).Above t) : ¬ old.RefinesOn new (· = t) := "
                   f"Program.refutesAbove_sound (n := {ends['old']['fuel']}) (m := {ends['new']['fuel']}) (by decide +kernel) h rfl")
        out.append(f"theorem top : ¬ old.RefinesOn new (EntryContract.Holds inputs) := "
                   f"fun h => each (entryRegs {complete}) (entryRegs_append_above {lean_list(entry)} {lean_list(extra)}) "
                   "(fun _ eq => h _ (eq.symm ▸ legal))")
    else:
        out.append(f"theorem top : ¬ old.RefinesOn new (EntryContract.Holds inputs) := "
                   f"Program.not_refinesOn_of_refutes {given_ends} legal (by decide +kernel)")
    if plain is not None:
        # Bind both deterministic programs to the original blocks minus the
        # checked sites. The two simulations go in opposite directions.
        out.append("end Plain")
        out += [f"def {side} : ChoiceProgram := {sides[side].lean()}" for side in ("old", "new")]
        masks = " ".join(f"(killSet {unread(sides[s].blocks)})" for s in ("old", "new"))
        if each:
            tracked = " ".join(str(range_reads(sides[s].blocks)) for s in ("old", "new"))
            claim = "TotalRefutedInRangeAt" if total else "RefutedInRangeAt"
            statement = f"GMIR.ChoiceProgram.{claim} Refutation.old Refutation.new {domain} (GMIR.{start[1:]}"
            out.append(f"theorem top : old.{claim} new (EntryContract.Holds inputs) {start} := by")
            if total:
                out.append("  apply ChoiceProgram.totalRefutedInRangeAt_of_refuted")
            out.append(f"  apply ChoiceProgram.refutedInRangeAt_without {masks} {tracked} Plain.top\n"
                       "  · decide +kernel\n  · decide +kernel\n"
                       "  · rintro (_|_) ⟨(_|_), (_|_)⟩ <;> decide +kernel\n"
                       "  · rintro (_|_) ⟨(_|_), (_|_)⟩ <;> exact ⟨rfl, rfl⟩")
        else:
            claim = "Total" if total else "RefinesOn"
            statement = f"¬ GMIR.ChoiceProgram.{claim} Refutation.old Refutation.new {domain}"
            proof = (f"ChoiceProgram.not_refinesOn_without_both (p := old) (q := new) {masks} "
                     "(by decide +kernel) (by decide +kernel) "
                     "(fun h => Plain.top (Program.withChoices_refinesOn.mp h))")
            if total:
                proof = f"fun h => ({proof}) h.2"
            out.append(f"theorem top : ¬ old.{claim} new (EntryContract.Holds inputs) := {proof}")
    out.append("end Refutation")
    out.append(refuted(statement))
    return "\n".join(out) + "\n", sides, statement


def refuted(statement):
    """The last lines of a refutation: the claim with complete names, and the report."""
    return TRAILER.replace("_root_.GMIR.Program.Refines Composition.old Composition.new := Composition.top",
                           re.sub(r"(?<![\w.])GMIR\.", "_root_.GMIR.", statement) + " := Refutation.top").replace(
                               "Composition.", "Refutation.")


def check_refutation(graphs, inputs, ends, contract, *, timeout=None):
    """Let the kernel confirm that one entry state separates the two functions."""
    source, sides, theorem = render_refutation(graphs, inputs, ends, contract)
    return audited(source, sides, timeout, theorem, "Lean did not confirm the counterexample: ", contract)


class Rejected(Exception):
    """Lean or the echo comparison rejected the composition."""


def run_lean(source, timeout):
    if timeout is None:
        timeout = LEAN_GUARD
    # GMIR_LEAN_SECONDS lowers the budget. It never raises it.
    if "GMIR_LEAN_SECONDS" in os.environ:
        guard = int(os.environ["GMIR_LEAN_SECONDS"])
        timeout = min(timeout, guard)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Composition.lean"
        path.write_text(source)
        start = time.monotonic()
        try:
            run = run_tree(["lake", "env", "lean", str(path)], cwd=ROOT, text=True, timeout=timeout,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           env={"LEAN_NUM_THREADS": "4", **os.environ})
        except subprocess.TimeoutExpired as exc:
            raise Rejected("verifier-timeout: Lean exceeded the time limit") from exc
        return run, round(1000 * (time.monotonic() - start))


def check(doc, graphs, certificates, *, timeout=600, contract=None):
    """Render, run Lean and compare the echo. Return the checked facts."""
    source, sides, theorem = render(doc, graphs, certificates, contract=contract)
    return audited(source, sides, timeout, theorem, "Lean rejected the composition: ", contract)


def check_compiled(doc, graphs, certificates, *, timeout=600, contract=None):
    """Development mode. The answer is a screening result with compiled code in its trusted base."""
    source, sides, _ = render(doc, graphs, certificates, compiled=True, contract=contract)
    run, elapsed = run_lean(source, timeout)
    if run.returncode:
        raise Rejected("the compiled checker rejected the composition: " + brief(run.stdout))
    lines = [json.loads(x) for x in run.stdout.splitlines() if x.startswith("{")]
    check_entry(lines, contract)
    echo = [x for x in lines if x.keys() == {"old", "new"}]
    axioms = [x for x in lines if x.keys() == {"compiled"}]
    if len(echo) != 1 or len(axioms) != 1 or any(
            canonical(echo[0][s]) != canonical(sides[s].echo()) for s in ("old", "new")):
        raise Rejected("missing or different program report")
    return dict(leanMs=elapsed, nativeAxioms=sum(a not in AXIOMS for a in axioms[0]["compiled"]))


def brief(output):
    """The error lines of a Lean run first, then the start of its output."""
    errors = [x for x in output.splitlines() if "error" in x and not x.startswith("{")]
    return "\n".join(errors)[:800] + "\n" + output[:800]


def audited(source, sides, timeout, theorem, message, contract=None):
    run, elapsed = run_lean(source, timeout)
    if run.returncode:
        raise Rejected(message + brief(run.stdout))
    return accepted(run.stdout, source, sides, theorem, elapsed, contract)


def accepted(output, source, sides, theorem, elapsed, contract=None):
    """Compare the program echo and the axiom report of a Lean run. Return the checked facts."""
    lines = [json.loads(x) for x in output.splitlines() if x.startswith("{")]
    check_entry(lines, contract)
    echo = [x for x in lines if x.keys() == {"old", "new"}]
    audit = [x for x in lines if x.keys() == {"composed"}]
    if len(echo) != 1 or len(audit) != 1:
        raise Rejected("missing kernel report")
    for side in ("old", "new"):
        if canonical(echo[0][side]) != canonical(sides[side].echo()):
            raise Rejected(f"Lean read a different {side} program")
    if not set(audit[0]["composed"]) <= set(AXIOMS):
        raise Rejected("unexpected axiom")
    return dict(theorem=theorem, axioms=sorted(audit[0]["composed"]), lean=digest(source), leanMs=elapsed,
                programs={s: digest(sides[s].echo()) for s in ("old", "new")})
