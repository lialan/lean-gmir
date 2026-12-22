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

import fixed_point
import float_ops
import proof
import region_asserts
import region_context
import region_convert
import region_pointer
import region_partial
import region_schedule
import region_vector
import traps
from mir import FLAGS
from region_core.canon import RegionError, canonical, digest, require
from region_core.contract import REFINES as CONCLUSION, TOTAL
from region_core.storage import overlapping
from worker import run_tree

ROOT = Path(__file__).resolve().parents[1]
# Definitions have the numbers below LOCATIONS and physical registers the others. A register of these classes has a number
# below COMPACT, so the kill set of a composition, which is a bit set, can hold it.
LOCATIONS, COMPACT, NAMED = 1 << 20, 1 << 21, 1 << 40
# The observer of the theorem sees a location from this number on. The kernel compares the number in each proof.
PLACES = f"example : firstLocation = {LOCATIONS} := rfl"
CLASSES = {k: n for n, k in enumerate(("vgpr", "sgpr", "agpr", "ttmp", "w", "x", "b", "h", "s", "d", "q", "r"))}
SPECIAL = {k: n for n, k in enumerate(("scc", "vcc", "vcc_lo", "vcc_hi", "exec", "exec_lo", "exec_hi", "m0", "mode"))}
CHUNK = 1000

BINARY = {
    "G_AND": "«and»", "G_OR": "«or»", "G_XOR": "xor", "G_ADD": "add", "G_SUB": "sub", "G_MUL": "mul",
    "G_SMAX": "smax", "G_SMIN": "smin", "G_UMAX": "umax", "G_UMIN": "umin", "G_UADDSAT": "uaddsat",
    "G_SADDSAT": "saddsat", "G_USUBSAT": "usubsat", "G_SSUBSAT": "ssubsat", "G_UMULH": "umulh",
    "G_SMULH": "smulh", "G_UAVGFLOOR": "uavgfloor", "G_UAVGCEIL": "uavgceil", "G_SAVGFLOOR": "savgfloor",
    "G_SAVGCEIL": "savgceil", "G_ABDS": "abds", "G_ABDU": "abdu", "G_CLMUL": "clmul", "G_CLMULH": "clmulh",
    "G_CLMULR": "clmulr"}
COUNT = {"G_CTLZ": "leading", "G_CTTZ": "trailing", "G_CTLZ_ZERO_POISON": "leadingNZ",
         "G_CTTZ_ZERO_POISON": "trailingNZ", "G_CTLS": "sign", "G_CTPOP": "population"}
SATURATE = {"G_TRUNC_SSAT_S": "signed", "G_TRUNC_SSAT_U": "signedToUnsigned", "G_TRUNC_USAT_U": "unsigned"}
SHAPES = {
    "G_SHL": (2, ".shl {0} {1}"), "G_LSHR": (2, ".lshr {0} {1}"), "G_ASHR": (2, ".ashr {0} {1}"),
    "G_ROTL": (2, ".rotateBy true {0} {1}"), "G_ROTR": (2, ".rotateBy false {0} {1}"),
    "G_SSHLSAT": (2, ".shlSat true {0} {1}"), "G_USHLSAT": (2, ".shlSat false {0} {1}"),
    "G_SCMP": (2, ".cmp3 true {0} {1}"), "G_UCMP": (2, ".cmp3 false {0} {1}"),
    "G_SELECT": (3, ".select {0} {1} {2}"), "G_ABS": (1, ".abs {0}"), "G_ORC_B": (1, ".orc {0}"),
    "G_ZEXT": (1, ".resize false {0}"), "G_SEXT": (1, ".resize true {0}"), "G_TRUNC": (1, ".resize false {0}"),
    "G_BSWAP": (1, ".reverse true {0}"), "G_BITREVERSE": (1, ".reverse false {0}"),
    "G_FSHL": (3, ".funnelShift true {0} {1} {2}"), "G_FSHR": (3, ".funnelShift false {0} {1} {2}"),
    "G_SDIV": (2, ".division true false false {0} {1}"), "G_UDIV": (2, ".division false false false {0} {1}"),
    "G_SREM": (2, ".division true false true {0} {1}"), "G_UREM": (2, ".division false false true {0} {1}"),
    **{k: (2, f".bin .{v} {{0}} {{1}}") for k, v in BINARY.items()},
    **{k: (1, f".count .{v} {{0}}") for k, v in COUNT.items()},
    **{k: (1, f".truncSat .{v} {{0}}") for k, v in SATURATE.items()}, **region_convert.SHAPES}
# The operations with a flag that this model states. A flag makes the value poison when its condition
# fails: `requireBit condition value`. `flagged` in `integration/fixed.py` states the same condition for a
# local statement, node for node, and Lean compares the two expressions. GMIR/Flags.lean proves what each
# condition means. The legal flags of an operation are in `mir.FLAGS`. The key of a flagged instruction is
# the opcode, then `+flag` for each flag in that order: the first flag is the inner condition.
FLAGGED = frozenset(("G_ADD", "G_SUB", "G_MUL", "G_SHL", "G_LSHR", "G_ASHR", "G_UDIV", "G_SDIV", "G_TRUNC",
                     "G_ZEXT", "G_OR"))
# An operation with two results is two instructions of the Lean program, one for each result (M01). Both read the
# same operands and stand next to each other, so both values come from one evaluation: `Overflow.eval`, `Carry.eval`
# or `divRem`. This is correct because these operations are deterministic: an operation with a choice (Package C)
# must not be split in this way, because the two instructions would choose independently. The key of a result is the
# opcode, then `#` and the slot. No flag is legal on these operations, so a key has `+` or `#` and never both.
RESULTS = {
    **{f"G_{s}{k}O": (2, tuple(f".{f} .{s.lower()}{k.lower()} {{0}} {{1}}" for f in ("wrapped", "overflow")))
       for s in "US" for k in ("ADD", "SUB", "MUL")},
    **{f"G_{s}{k}E": (3, tuple(f".{f} .{s.lower()}{k.lower()} {{0}} {{1}} {{2}}" for f in ("carryLow", "carryOut")))
       for s in "US" for k in ("ADD", "SUB")},
    **{f"G_{s}DIVREM": (2, tuple(f".division {str(s == 'S').lower()} true {rem} {{0}} {{1}}"
                                 for rem in ("false", "true"))) for s in "US"}}
# G_UNMERGE_VALUES (M02) has N equal parts: N instructions `.part a k` of the Lean program, next to each other and
# with the same operand (`GMIR/Region.lean`: `extractBits (k * w)`). The operation is deterministic, so the parts
# come from one value as above. Its key is `G_UNMERGE_VALUES#k`.
UNMERGE = "G_UNMERGE_VALUES"
# G_UNMERGE_VALUES and G_MERGE_VALUES have at most this many parts (the limit of `Decode.instruction` for local
# statements). LLVM has no such limit: MachineVerifier compares the sizes only.
PARTS = 64
# G_BITCAST between scalars of one width keeps each bit (LangRef: "no bits change"): the Lean instruction is the copy
# of its operand, as for COPY. So is G_CONSTANT_FOLD_BARRIER: "no other semantics" (GenericOpcode.md). The rule that
# a combine must not look through it is a contract of the compiler passes, and no theorem here is about it.
COPIES = ("COPY", "const", "G_BITCAST", "G_CONSTANT_FOLD_BARRIER")
# The operations with immediate undefined behavior.
DIVISIONS = traps.DIVISIONS
PREDICATES = ("eq", "ne", "slt", "sgt", "ugt", "ult", "sge", "sle", "uge", "ule")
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


def inexact(key):
    """The operation has a rounding direction, so its value is a choice."""
    return fixed_point.parse(key) is not None and not fixed_point.exact(key)


def can_trap(inst):
    op = None if is_site(inst) else opcode(inst[2])
    return op is not None and (op in DIVISIONS or fixed_point.divides(op))


def signature(key, w, first):
    """The operation of an instruction with result width `w` and first operand width `first`, for the executor.

    Return (opcode, flags, result types, slot).
    """
    name, _, slot = key.partition("#")
    op, *flags = name.split("+")
    if not slot:
        return op, tuple(flags), (f"i{w}",), 0
    if op == UNMERGE:
        return op, tuple(flags), (f"i{w}",) * (first // w), int(slot)
    return op, tuple(flags), (f"i{first}", f"i{first if op in DIVISIONS else 1}"), int(slot)


def is_result(key):
    """The key names one result of an operation with several results."""
    return key.partition("#")[0] in RESULTS or key.partition("#")[0] == UNMERGE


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
    return [flag for flag, keys in FLAGS.items() if key in FLAGGED and key in keys]


def flag_tree(key, w, args):
    """A flagged instruction as nested nodes `(op, widths, slot, operands)` over its operand atoms."""
    op, *flags = key.split("+")
    a, b = args[0], args[-1]
    iw = a[2] if a[0] == "in" else a[1]
    zero = ("lit", iw, "0" * ((iw + 3) // 4))

    def node(name, width, *operands):
        return ("node", name, [width], 0, list(operands))

    def condition(flag):
        if op in ("G_ADD", "G_SUB", "G_MUL"):
            name = f"G_{'U' if flag == 'nuw' else 'S'}{op[2:]}O"
            return node("G_ICMP:eq", 1, ("node", name, [w, 1], 1, args), ("lit", 1, "0"))
        if op == "G_SHL":
            return node("G_ICMP:eq", 1, a, node("G_LSHR" if flag == "nuw" else "G_ASHR", w, value, b))
        if op in ("G_LSHR", "G_ASHR"):
            return node("G_ICMP:eq", 1, a, node("G_SHL", w, value, b))
        if op == "G_TRUNC":
            return node("G_ICMP:eq", 1, a, node("G_ZEXT" if flag == "nuw" else "G_SEXT", iw, value))
        if op in ("G_UDIV", "G_SDIV"):
            return node("G_ICMP:eq", 1, node(op[:3] + "REM", w, a, b), zero)
        if op == "G_ZEXT":
            return node("G_ICMP:sge", 1, a, zero)
        return node("G_ICMP:eq", 1, node("G_AND", w, a, b), zero)
    value = result = node(op, w, *args)
    for flag in flags:
        require(flag in legal_flags(op), "instruction flag " + key)
        result = node("require", w, condition(flag), result)
    return result


def result_tree(key, w, args):
    """One result of an operation with two results. The node has both, and the slot selects one."""
    name, slot = key.split("#")
    first = args[0][2] if args[0][0] == "in" else args[0][1]
    if name == UNMERGE:
        count = first // w if w else 0
        require(len(args) == 1 and 2 <= count <= PARTS and count * w == first and slot.isdecimal()
                and str(int(slot)) == slot and int(slot) < count, "instruction result " + key)
        return ("node", name, [w] * count, int(slot), args)
    widths = [first, first if name in DIVISIONS else 1]
    require(name in RESULTS and slot in ("0", "1") and widths[int(slot)] == w, "instruction result " + key)
    return ("node", name, widths, int(slot), args)


def lean_tree(tree):
    if tree[0] != "node":
        return lean_atom(tree)
    _, op, widths, slot, operands = tree
    texts = [lean_tree(x) for x in operands]
    if op == "require":
        text = ".requireBit {0} {1}"
    elif op == UNMERGE:
        text = f".part {{0}} {slot}"
    elif op.startswith("G_ICMP:"):
        text = f".cmp .{op[7:]} {{0}} {{1}}"
    elif op.startswith("G_SEXT_INREG:"):
        text = f".sextInReg {int(op[13:])} {{0}}"
    else:
        text = RESULTS[op][1][slot] if op in RESULTS else SHAPES[op][1]
    return f"({text.format(*texts)} : Expr {widths[slot]})"


def lean_expr(expr):
    if expr[0] != "op":
        return lean_atom(expr)
    _, key, w, args = expr
    if "+" in key:
        return lean_tree(flag_tree(key, w, args))
    if "#" in key:
        return lean_tree(result_tree(key, w, args))
    if region_asserts.size(key):
        return lean_tree(region_asserts.tree(key, w, args))
    texts = [lean_atom(a) for a in args]
    if key.startswith("G_ICMP:"):
        return f".cmp .{key[7:]} {texts[0]} {texts[1]}"
    if key.startswith("G_SEXT_INREG:"):
        return f".sextInReg {int(key[13:])} {texts[0]}"
    if key.startswith("G_EXTRACT:"):
        return f".extract {int(key[10:])} {texts[0]}"
    if key.startswith("G_INSERT:"):
        return f".insert {int(key[9:])} {texts[0]} {texts[1]}"
    if fixed_point.parse(key):
        return fixed_point.lean(key, texts)
    if region_partial.is_field(expr):
        # `false`: operands outside the range give poison. GMIR/Reading.lean makes the other reading.
        return f".field {str(key == 'G_SBFX').lower()} false {' '.join(texts)}"
    if key in ("G_UBFX", "G_SBFX"):
        offset, size = (f"0x{a[2]}#{a[1]}" for a in args[1:])
        return f".bfx {str(key == 'G_SBFX').lower()} {texts[0]} {offset} {size}"
    if key == "G_MERGE_VALUES":
        pieces = f".last {texts[-1]}"
        for text in reversed(texts[:-1]):
            pieces = f".more {text} ({pieces})"
        return f".merge ({pieces})"
    if float_ops.known(key):
        return float_ops.lean(key, texts)
    return SHAPES[key][1].format(*texts)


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
    tree = (flag_tree if "+" in expr[1] else result_tree if "#" in expr[1] else
            region_asserts.tree if region_asserts.size(expr[1]) else
            lambda key, w, args: ("node", key, [w], 0, args))(expr[1], w, expr[3])
    # `Expr.emit` names these nodes with the offset (GMIR/Region.lean).
    if tree[1].startswith(("G_EXTRACT:", "G_INSERT:")):
        name, _, at = tree[1].partition(":")
        tree = ("node", f"{name}:{int(at)}", *tree[2:])
    return [w, dst, emit(tree), nodes]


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

    def __init__(self, graph, names=None, order=None):
        """`order` lists the blocks of the graph in another order. The entry block stays first."""
        instrs = graph["instrs"]
        # A literal operand of a bit-field instruction is the constant that defines the register.
        self.literals = {f"{ins['id']}#0": ins["reads"][0] for ins in instrs
                         if ins["opKey"] == "const" and len(ins["defs"]) == 1 and len(ins["reads"]) == 1
                         and "imm" in ins["reads"][0]}
        self._keys = {ins["id"]: ins["opKey"] for ins in instrs}
        self.index = {ins["id"]: k for k, ins in enumerate(instrs)}
        if any(len(ins["defs"]) > 1 and ins["opKey"].split(" ")[0] not in (*RESULTS, UNMERGE) for ins in instrs):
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
        if key == UNMERGE:
            return self.parts(ins)
        if key not in RESULTS:
            return [self.instruction(ins)]
        if ins["flags"]:
            raise Unsupported("instruction-flags")
        if ins["writes"] or any(v for k, v in (ins["effects"] or {}).items() if k != "mayTrap"):
            raise Unsupported("unmodeled-effect")
        args, results = [self.atom(r) for r in ins["reads"]], [width(t) for t in ins["defs"]]
        widths = [a[2] if a[0] == "in" else a[1] for a in args]
        w = results[0] if results else 0
        if ins["valueIdentity"] != "structural" or results != [w, w if key in DIVISIONS else 1] or \
                widths != [w, w, 1][:RESULTS[key][0]]:
            raise Unsupported("unmodeled-opcode")
        # The second instruction runs after the first one, and both must read the same values.
        targets = [self.names[f"{ins['id']}#{slot}"] for slot in (0, 1)]
        if any(a[0] == "in" and a[1] in targets for a in args):
            raise Unsupported("operand-type")
        return [(r, targets[slot], ("op", f"{key}#{slot}", r, args)) for slot, r in enumerate(results)]

    def parts(self, ins):
        """The equal parts of G_UNMERGE_VALUES, one Lean instruction for each, least significant first."""
        if ins["flags"]:
            raise Unsupported("instruction-flags")
        if ins["writes"] or any(v for k, v in (ins["effects"] or {}).items()):
            raise Unsupported("unmodeled-effect")
        if len(ins["reads"]) != 1:
            raise Unsupported("unmodeled-opcode")
        source, results = self.atom(ins["reads"][0]), [width(t) for t in ins["defs"]]
        whole, w = source[2] if source[0] == "in" else source[1], results[0]
        if ins["valueIdentity"] != "structural" or not 2 <= len(results) <= PARTS or set(results) != {w} or \
                w * len(results) != whole:
            raise Unsupported("unmodeled-opcode")
        # Each part reads the source after the earlier parts are written, so none of them may write it.
        targets = [self.names[f"{ins['id']}#{slot}"] for slot in range(len(results))]
        if source[0] == "in" and source[1] in targets:
            raise Unsupported("operand-type")
        return [(w, targets[slot], ("op", f"{UNMERGE}#{slot}", w, [source])) for slot in range(len(results))]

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
        if key in COPIES:
            if len(reads) != 1 or (key == "const") != ("imm" in reads[0]):
                raise Unsupported("unmodeled-opcode")
            return (w, dst, self.atom(reads[0], w))
        if key in ("G_UBFX", "G_SBFX"):
            # `bfx` takes two constants of the function as literals. `field` reads registers.
            if len(reads) != 3:
                raise Unsupported("unmodeled-opcode")
            if all(r.get("def") in self.literals for r in reads[1:]):
                reads = [reads[0], *(self.literals[r["def"]] for r in reads[1:])]
        args = [self.atom(r) for r in reads]
        if fixed_point.exact(key):
            # The result is exact, so the rounding direction does not count (`FixOp.value_scale_zero`).
            args.append(("lit", 1, "0"))
        widths = [a[2] if a[0] == "in" else a[1] for a in args]
        if key.startswith("G_ICMP:"):
            ok = key[7:] in PREDICATES and w == 1 and len(args) == 2 and widths[0] == widths[1]
        elif key.startswith("G_SEXT_INREG:"):
            ok = re.fullmatch(r"[1-9][0-9]{0,2}", key[13:]) and len(args) == 1 and widths == [w] and int(key[13:]) < w
        elif region_asserts.size(key):
            ok = widths == [w] and region_asserts.legal(key, w) and args[0][0] == "in"
        elif key == "G_MERGE_VALUES":
            ok = 2 <= len(args) <= PARTS and len(set(widths)) == 1 and w == widths[0] * len(args)
        elif key.startswith(("G_EXTRACT:", "G_INSERT:")):
            # The same limits as `check_operands` and `Decode.instruction`: a smaller part inside the whole.
            at = key.partition(":")[2]
            ok = re.fullmatch("0|[1-9][0-9]{0,3}", at) and len(args) == (1 if key[2] == "E" else 2)
            if ok:
                whole, part = (widths[0], w) if key[2] == "E" else (w, widths[-1])
                ok = part < whole and int(at) + part <= whole and (key[2] == "E" or widths[0] == w)
        elif key in ("G_UBFX", "G_SBFX"):
            ok = args[0][0] == "in" and widths[0] == w and widths[1] == widths[2]
            offset, size = (int(a[2], 16) if a[0] == "lit" else None for a in args[1:])
            if None not in (offset, size) and not 0 < size <= w - offset:
                # LLVM gives the range of the operands and no result outside it. `bitField` would give one.
                raise Unsupported("bitfield-range")
        elif fixed_point.parse(key):
            ok = len(args) == 3 and widths == [w, w, 1] and fixed_point.legal(key, w)
        elif key in SHAPES:
            ok = len(args) == SHAPES[key][0]
            if key in BINARY or key in ("G_SDIV", "G_UDIV", "G_SREM", "G_UREM", "G_ABS", "G_ORC_B", "G_BSWAP",
                                        "G_BITREVERSE"):
                ok = ok and all(x == w for x in widths)
            elif key in ("G_ZEXT", "G_SEXT"):
                ok = ok and widths[0] < w
            elif key == "G_TRUNC" or key in SATURATE:
                ok = ok and widths[0] > w
            elif key == "G_SELECT":
                ok = ok and widths == [1, w, w]
            elif key in ("G_FSHL", "G_FSHR"):
                ok = ok and widths[:2] == [w, w]
            elif key in ("G_SCMP", "G_UCMP"):
                ok = ok and widths[0] == widths[1] and w >= 2
            elif key in region_convert.KEYS:
                ok = ok and region_convert.legal(key, w, widths[0])
            elif key not in COUNT:
                ok = ok and widths[0] == w
        else:
            ok = float_ops.shape(key, w, widths)
        if not ok:
            raise Unsupported("unmodeled-opcode")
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


def target(inst):
    """The register `(width, number)` that an instruction or a choice site writes."""
    return inst[:2] if not is_site(inst) else inst[2:4] if inst[0] == "anyext" else inst[1:3]


STEPS = ("same", "step", "oldOnly", "newOnly", "region", "congruent", "site", "planned")
CERTIFIED = ("region", "planned")      # These steps name a local certificate.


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


def written(prog):
    """Virtual registers as bit sets: for each width, and at the entry of each block on every path."""
    def mask(insts):
        return sum(1 << d for d in {target(i)[1] for i in insts if target(i)[1] < LOCATIONS})
    widths, arrive = {}, {}
    for b, (insts, term) in enumerate(prog.blocks):
        edges = [(term[1], term[2])] if term[0] == "br" else [(term[2], term[3]), (term[4], term[5])] \
            if term[0] == "brcond" else []
        for w, d in map(target, [*insts, *(i for _, phis in edges for i in phis)]):
            if d < LOCATIONS:
                widths[w] = widths.get(w, 0) | 1 << d
        for to, phis in edges:
            arrive.setdefault(to, []).append((b, mask(insts) | mask(phis)))
    full = 0
    for m in widths.values():
        full |= m
    entry, changed = [0] + [full] * (len(prog.blocks) - 1), True
    while changed:
        changed = False
        for b in range(1, len(entry)):
            now = full
            for a, m in arrive.get(b, ()):
                now &= entry[a] | m
            if now != entry[b]:
                entry[b], changed = now, True
    return sorted(widths.items()), entry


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
    """The (width, id) pairs that `total_on_admissible_inputs` assumes to be defined."""
    require(type(contract) is dict and contract.get("conclusion") == TOTAL, "composition.conclusion")
    rule, inputs = contract["admissible"], contract["entry"]["inputs"]
    require(type(rule) is dict and rule.keys() == {"and"} and type(rule["and"]) is list, "contract.admissible")
    slots = []
    for item in rule["and"]:
        require(type(item) is dict and item.keys() == {"defined"} and type(item["defined"]) is int
                and 0 <= item["defined"] < len(inputs), "contract.admissible")
        slots.append(item["defined"])
    require(slots == sorted(set(slots)), "contract.admissible order")
    return sorted((width(inputs[k]["type"]), location(inputs[k]["location"])) for k in slots)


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


def render(doc, graphs, certificates, compiled=False, contract=None):
    """Lean source for one composition. `certificates` maps a name to (data, rewrite).

    `compiled` is the development mode: each side condition runs as compiled code
    (`native_decide`). That adds an axiom for each use, so its result is never a proof.
    `contract` gives the admissible inputs of `total_on_admissible_inputs`.
    """
    require(doc["conclusion"] in (CONCLUSION, TOTAL), "composition.conclusion")
    total = doc["conclusion"] == TOTAL
    require(total == ("termination" in doc), "composition.termination")
    require(doc["graphs"] == {s: digest(graphs[s]) for s in ("old", "new")}, "composition.graphs")
    real = programs(graphs)
    # With a choice site on one side, both sides are a `ChoiceProgram`. A step without a site has the same
    # theorem as before, and `ChoicesSim.det` carries it over.
    choices = real["old"].CHOICES
    if choices and total:
        raise Unsupported("nondeterministic-value: total correctness")
    # A step numbers the new side by an instruction of the old side or by a position after all of them.
    # The rename step writes tables as long as the largest number, so a larger one is rejected here.
    # Only the rounding directions extend the limit: `Composer` numbers them after the results of MIR. The other
    # registers that MIR does not have get no number from the document.
    ups = {s: [n for name, n in real[s].names.items() if name.endswith(UP)] for s in ("old", "new")}
    size = max([real["old"].size, *(n + 1 for n in ups["old"])]) + real["new"].size + len(ups["new"])
    # An operation can have operands for which the pin does not decide the behavior. Then the claim and each
    # step hold in all readings (GMIR/Reading.lean, GMIR/ChoiceReading.lean). Without one, all readings are the
    # same program.
    each = region_partial.needs_check(*real.values())
    if each and total:
        raise Unsupported("unspecified-result: no proof that each operand is in the range, so the old side can be undefined")
    if each and choices and "facts" in doc:
        # The theorems of GMIR/ChoiceFacts.lean are about one reading of the program.
        raise Unsupported("nondeterministic-value: contextual facts in each reading")
    if each and choices and "schedule" in doc:
        # The theorem of GMIR/ChoiceReorder.lean is about one reading of the program.
        raise Unsupported("nondeterministic-value: another order of the instructions in each reading")
    aligned = doc["names"]["new"]
    require(type(aligned) is dict and all(type(n) is int and 0 <= n < size for n in aligned.values()),
            "composition.names range")
    # The steps read the new side in the block order of the old side and with the register numbers of the
    # document. `Program.relabel` and `Program.rename` go back to the program of the claim.
    order = doc.get("blockOrder")
    require(order is None or order != sorted(order), "composition.blockOrder is the identity")
    sides = dict(old=real["old"], new=type(real["new"])(graphs["new"], aligned, order))
    # The steps can also read the instructions of a block in another order (`Program.reorder`,
    # `ChoiceProgram.reorder`).
    schedule = doc.get("schedule")
    if schedule is not None:
        require(type(schedule) is dict and schedule.keys() == {"old", "new"}, "composition.schedule")
        sides = {s: region_schedule.arranged(sides[s], schedule[s]) for s in ("old", "new")}
    numbers = {sides["new"].names[k]: n for k, n in real["new"].names.items()}
    renamed = any(a != b for a, b in numbers.items())
    count = len(sides["old"].blocks)
    require(len(sides["new"].blocks) == count and len(doc["blocks"]) == count and len(doc["gamma"]) == count,
            "composition block count")
    relations = doc["relations"]
    out = ["import GMIR", "open GMIR", proof.bitwise.BIT_TACTICS,
           "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", PLACES]
    region_context.certificates(doc)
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
    out.append("attribute [local irreducible] BlockSim InstsSim Program.Refines"
               + " ChoiceBlockSim ChoicesSim ChoiceProgram.Refines" * choices
               + " EachChoiceBlock EachChoices ChoiceProgram.RefinesInEach" * (choices and each)
               + " EachBlock EachSim Program.RefinesInEach" * each
               + (" BlockSimOn InstsSimOn InstsSimUnder FactFlow" if "facts" in doc else "")
               + " ChoiceBlockSimOn ChoicesSimOn ChoicesSimUnder ChoiceFlow" * (choices and "facts" in doc)
               + " EachBlockOn EachSimOn EachSimUnder" * (each and "facts" in doc))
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
    arms = " ".join(f"| {b} => {rel(i)}" for b, i in enumerate(doc["gamma"]))
    out.append(f"def G : Nat → Rel := fun pc => match pc with {arms} | _ => {rel(doc['gamma'][0])}")
    # With facts, each step also says which facts hold before and after it (GMIR/Facts.lean, GMIR/ChoiceFacts.lean).
    facts = region_context.Facts(doc, sides["old"].blocks, lean_inst, {
        name: (f"Case{k}", certificates[name][1]) for name, k in cases.items()}) if "facts" in doc else None
    if facts:
        out.extend(facts.header())

    def mapped(name):
        """A list of ordinary instructions in the program of the claim."""
        return name if not choices else f"({name if name != '[]' else '([] : List Inst)'}.map ChoiceInst.det)"
    bodies, proofs = dict(old=[], new=[]), []
    for b, block in enumerate(doc["blocks"]):
        at, current = dict(old=0, new=0), doc["gamma"][b]
        parts, chain = dict(old=[], new=[]), []
        known = facts.start[b] if facts else None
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
            if kind == "planned":
                # A changed region that can have choices. Its certificate is about `planRule`, which has none.
                require(choices and facts is None, "composition planned step without a choice or with facts")
                from region_choice import lean_planned_step
                lines, *texts = lean_planned_step(f"{b}_{k}", step, lists["old"], lists["new"],
                                                  f"Case{cases[step['certificate']]}")
                out.extend(lines)
                for side, text in zip(("old", "new"), texts, strict=True):
                    parts[side].append(text)
                if each and not region_partial.settled(lists):
                    raise Unsupported("unspecified-result: a changed region with a choice and an operation "
                                      "without a result for some operands")
                claim = f"{rel(current)} {texts[0]} {texts[1]} {rel(step['to'])} :="
                out.append(f"theorem {'h' if each else 's'}_{b}_{k} : ChoicesSim {claim} "
                           f".planned v_{b}_{k} (by decide +kernel)")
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
                    known = step["facts"]
                chain.append(f"{'f' if facts else 's'}_{b}_{k}")
                current = step["to"]
                continue
            require(kind != "site", "composition site step")
            try:
                needs = region_partial.matches(kind, lists, step)
            except LookupError as exc:
                raise Unsupported(f"unspecified-result: {exc}") from exc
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
                raise Unsupported("unspecified-result: the local certificate has one answer for a result "
                                  "that fits on one side only")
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
                    if "context" in step:
                        require(kind == "region" and facts is not None, "composition step context")
                        out.extend(facts.region(
                            b, k, known, step, names, (rel(current), rel(step["to"])), ins, cb,
                            marked([[f, *r] for f, r in zip(flips or [False] * len(step["outs"]), step["outs"], strict=True)]),
                            f"Case{cases[step['certificate']]}", certificates[step["certificate"]][1], lifted))
                    lemma, given = "region" if flips is None else "flipRegion", ""
                    # `facts.region` states each output of its certificate on its own.
                    require("slots" not in step or "context" not in step, "composition step slots")
                    if "context" in step:
                        pass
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
                    each_name = f"{'r' if choices else 's'}{tag}"
                    under = f"EachSimUnder {facts.list(known)}" if "context" in step else "EachSim"
                    if needs is None:
                        out.append(f"theorem {each_name} : {under} {claim} .plain i{tag} (by decide +kernel)")
                    else:
                        # The kernel compares each condition of the new side with the named condition of the old side.
                        pairs = lean_list(f"({n}, {str(swap).lower()})" for n, swap in needs)
                        out.append(f"theorem {each_name} : {under} {claim} .region (ins := {ins}) (ca := {ca}) (cb := {cb}) "
                                   f"(ks := {pairs}) i{tag} rfl (by decide +kernel)")
                by_edge[edge] = names
            for side in ("old", "new"):
                parts[side].append(mapped(by_edge[False][side]))
            if choices and lifted:
                claim = f"{rel(current)} {parts['old'][-1]} {parts['new'][-1]} {rel(step['to'])} :="
                rule = f".detEdges r_{b}_{k} rx_{b}_{k} rfl rfl" if edges else f".det r_{b}_{k} (by decide +kernel)"
                out.append(f"theorem s_{b}_{k} : EachChoices {claim} {rule}")
            if facts:
                out.append(facts.step(b, k, at["old"] - take["old"], take["old"], known, step, "context" in step,
                                      (rel(current), rel(step["to"])), by_edge[False], each))
                known = step["facts"]
            name = f"{'f' if facts else 's'}_{b}_{k}"
            chain.append(f"({'ChoicesSimOn' if facts else 'ChoicesSim'}.det {name})" if choices and not each else name)
            current = step["to"]
        for side in ("old", "new"):
            require(at[side] == len(sides[side].blocks[b][0]), "composition steps do not cover the block")
            body = "[]"
            for name in reversed(parts[side]):
                body = f"({name} ++ {body})"
            bodies[side].append(f"⟨{body}, {lean_term(sides[side].blocks[b][1])}⟩")
        term = "(.nil _ _)" if facts else "(.nil _)"
        for name in reversed(chain):
            term = f"({name}.append {term})"
        claim, jump = (("EachChoiceBlock" if each else "ChoiceBlockSim") if choices else "EachBlock" if each else "BlockSim") + " G", ""
        if facts:
            lemmas, jump = facts.joins.block(b, sides["old"].blocks[b][1], known)
            proofs.extend(lemmas)
            claim = f"{'EachBlockOn' if each else 'Choice' * choices + 'BlockSimOn'} P G (P {b})"
            jump += " "
        proofs.append(f"theorem blk_{b} : {claim} {rel(doc['gamma'][b])} {bodies['old'][-1]} "
                      f"{bodies['new'][-1]} := .mk {term} {jump}(by decide +kernel)")
    if facts:
        facts.joins.finish()
    # The type `Program` holds only valid programs. The kernel checks that each jump target exists.
    kind = "ChoiceProgram" if choices else "Program"
    first = "Steps" if schedule is not None else ""
    out.append(f"def old{first} : {kind} := ⟨{lean_list(bodies['old'])}, by decide +kernel⟩")
    # Each stage has a name for its program and for its theorem. The last one is the claim.
    stages = ["Aligned"] * (order is not None or renamed) + ["Placed"] * (order is not None and renamed) + [""]
    out.append(f"def new{first or stages[0]} : {kind} := ⟨{lean_list(bodies['new'])}, by decide +kernel⟩")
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
        widths, entry = written(real["old"])
        out.append(f"def numbers : Shifts := {table(numbers, size)}")
        out.append(f"def new : {kind} := new{stages[-2]}.rename (tableMap {size} numbers)")
    out.extend(proofs)
    spine = "(.nil _)"
    for b in reversed(range(count)):
        spine = f"(.cons blk_{b} {spine})"
    refines = "RefinesInEach" if each else "Refines"
    lift = f"{kind}.refines_of_factBlocks P G rfl" if facts else f"{kind}.refines_of_blocks G"
    if each:
        lift = f"{kind}.refinesInEach_of_factBlocks P G rfl" if facts else f"{kind}.refinesInEach_of_blocks G"
    out.append(f"theorem top{first or stages[0]} : old{first}.{refines} new{first or stages[0]} := "
               f"{lift} (by decide +kernel) {spine}")
    if schedule is not None:
        # The kernel checks that each moved instruction is independent of those that it passes.
        out.append(f"theorem top{stages[0]} : old.{refines} new{stages[0]} := "
                   f"{kind}.{refines}.reorder topSteps (by decide +kernel) (by decide +kernel)")
    if order is not None:
        # The kernel checks that the two lists are inverse and keep the entry block first.
        out.append(f"theorem top{stages[1]} : old.{refines} new{stages[1]} := "
                   f"{kind}.{refines}.relabel topAligned (by decide +kernel)")
    if renamed:
        # The kernel checks that the table is injective, and that the old side reads no unwritten register.
        out.append(f"theorem top : old.{refines} new := {kind}.{refines}.rename top{stages[-2]} "
                   f"(W := {lean_list(f'({w}, {hex(m)})' for w, m in widths)}) "
                   f"(G := {lean_list(map(hex, entry))}) (by decide +kernel) (by decide +kernel)")
    statement, proved = f"{kind}.{refines} Composition.old Composition.new", "top"
    if total:
        # The old side returns on each admissible input. The kernel decides the rank certificate.
        ins = admissible(contract)
        term = doc["termination"]
        require(type(term) is dict and term.keys() == {"inputs", "facts"} and type(term["facts"]) is list
                and len(term["facts"]) == count, "composition.termination")
        require(term["inputs"] == [list(x) for x in ins], "composition.termination.inputs")
        given = lean_list(f"({w}, {i})" for w, i in ins)
        arms = " ".join(f"| {b} => {lean_facts(row)}" for b, row in enumerate(term["facts"]))
        out.append(f"def T : Nat → TermFacts := fun pc => match pc with {arms} | _ => {{}}")
        out.append(f"theorem total : old.Total new (DefinedOn {given}) := "
                   "Program.total_of_certificate (Γ := T) top (by decide +kernel) (by decide +kernel)")
        statement, proved = f"Program.Total Composition.old Composition.new (GMIR.DefinedOn {given})", "total"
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


REFUTATION = "¬ GMIR.Program.Refines Refutation.old Refutation.new"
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


def decisive(graphs, contract):
    """Return a test of the inputs of a counterexample: do the readings of region_partial.py agree there?

    It only helps the search. `render_refutation` decides. The programs are built at the first use.
    """
    found = []

    def test(inputs):
        if not found:
            try:
                sides = {s: Program(graphs[s]) for s in ("old", "new")}
                found.append(sides if region_partial.needs_check(*sides.values()) else None)
            except (Unsupported, RegionError):
                found.append(None)
        if found[0] is None:
            return True
        types = {x["location"]: x["type"] for x in contract["entry"]["inputs"]}
        try:
            region_partial.new_ends_by_product(
                found[0], {(width(types[n]), location(n)): v for n, v in inputs.items()})
        except (LookupError, Unsupported):
            return False
        return True
    return test


def shared_storage(names):
    """A location that shares storage with another one or whose register is unknown, or None.

    The lanes of one vector shape are separate storage. Each other pair of views of one register is rejected.
    """
    views = {}
    for register, form in sorted(map(region_vector.location_view, names), key=str):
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
    objects = region_pointer.require_layout(graphs, inputs)
    region_pointer.require_each_place(sides["old"].blocks, sides["new"].blocks, {location(x): x for x in objects})
    # The inputs are independent. A proof can use that, because it covers more states. A refutation cannot: two views
    # of one register, also of two functions, have values that no machine state gives.
    shared = shared_storage([x for x in {*types, *inputs} if not region_pointer.described(x)])
    require(not shared, f"a refutation cannot select registers that share storage: {shared}")
    choices = sides["old"].CHOICES
    if choices:
        # One target execution, and a kernel check of EVERY source execution from the same entry state.
        from region_choice import lean_choice_ends
        if contract["conclusion"] == TOTAL:
            raise Unsupported("nondeterministic-value: total correctness")
        fuel, coins = lean_choice_ends(ends)
    else:
        evidence = {s: lean_ending(ends[s]) for s in ("old", "new")}
    entry, state = [], {}
    for name, value in sorted(inputs.items()):
        require(type(name) is str and type(value) is int and name in types, "refutation input " + str(name))
        w = width(types[name])
        require(0 <= value < 1 << w, "refutation input value")
        entry.append(f"({w}, {location(name)}, {value})")
        state[w, location(name)] = value
    each = region_partial.needs_check(*sides.values())
    if each and choices:
        try:
            region_partial.require_fields(sides["new"], state, ends["new"]["coins"])
        except LookupError as exc:
            raise Unsupported(f"unspecified-result: {exc}") from exc
    elif each:
        try:
            by_product = region_partial.new_ends_by_product(sides, state)
        except LookupError as exc:
            raise Unsupported(f"unspecified-result: {exc}") from exc
    out = ["import GMIR", "open GMIR", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", PLACES,
           "namespace Refutation"]
    if choices:
        out += [f"def {side} : ChoiceProgram := {sides[side].lean()}" for side in ("old", "new")]
        # The same execution refutes the claim for each answer to an open question of the pin.
        given, claim, lemma = ("fun _ _ => ", "RefinesInSome", "not_refinesInSome") if each else (
            "", "Refines", "not_refines_of_refutes")
        out.append(f"theorem top : ¬ old.{claim} new := ChoiceProgram.{lemma} (z := entryRegs {lean_list(entry)}) "
                   f"(fuel := {given}{fuel}) (coins := {given}{coins}) (by decide +kernel)")
        # The recorded kind of the target end is part of the evidence, so the kernel checks it too.
        ending = ".done _" if ends["new"]["kind"] == "returns" else ".undef"
        out.append(f"theorem ends : (match new.follow {coins} (Program.init (entryRegs {lean_list(entry)})) with "
                   f"| {ending} => true | _ => false) = true := by decide +kernel")
        out.append("end Refutation")
        statement = f"ChoiceProgram.{claim} Refutation.old Refutation.new"
        out.append(TRAILER.replace("_root_.GMIR.Program.Refines Composition.old Composition.new := Composition.top",
                                   f"¬ _root_.GMIR.{statement} := Refutation.top").replace("Composition.", "Refutation."))
        return "\n".join(out) + "\n", sides, "¬ GMIR." + statement
    for side in ("old", "new"):
        blocks = [f"⟨{lean_list(map(lean_inst, insts))}, {lean_term(term)}⟩" for insts, term in sides[side].blocks]
        out.append(f"def {side} : Program := ⟨{lean_list(blocks)}, by decide +kernel⟩")
    out.append(f"theorem ends : (old.endsAs (entryRegs {lean_list(entry)}) {evidence['old']} .{ends['old']['kind']} && "
               f"new.endsAs (entryRegs {lean_list(entry)}) {evidence['new']} .{ends['new']['kind']}) = true := "
               "by decide +kernel")
    given_ends = f"(eo := {evidence['old']}) (en := {evidence['new']})"
    statement = "Program.Refines Refutation.old Refutation.new"
    total = contract["conclusion"] == TOTAL
    if each:
        # The kernel runs both sides in each reading. No reading of the operations gives a refinement.
        end = f"if r.product then {lean_ending(stop('undefined'))} else {evidence['new']}" if by_product else evidence["new"]
        given_ends = f"(eo := {evidence['old']}) (ends := fun {'r' if by_product else '_'} => {end})"
        given = lean_list(f"({w}, {i})" for w, i in admissible(contract)) if total else None
        statement = "Program.RefinesInSome Refutation.old Refutation.new" if not total else \
            f"Program.TotalInSome Refutation.old Refutation.new (GMIR.DefinedOn {given})"
        out.append(f"theorem top : ¬ old.TotalInSome new (DefinedOn {given}) := Program.not_totalInSome "
                   f"(xs := {lean_list(entry)}) {given_ends} (by decide +kernel) (by decide +kernel)" if total else
                   f"theorem top : ¬ old.RefinesInSome new := Program.not_refinesInSome (z := entryRegs "
                   f"{lean_list(entry)}) {given_ends} (by decide +kernel)")
    elif total:
        given = lean_list(f"({w}, {i})" for w, i in admissible(contract))
        statement = f"Program.Total Refutation.old Refutation.new (GMIR.DefinedOn {given})"
        out.append(f"theorem top : ¬ old.Total new (DefinedOn {given}) := Program.not_total_of_refutes "
                   f"(xs := {lean_list(entry)}) {given_ends} (by decide +kernel) (by decide +kernel)")
    else:
        out.append(f"theorem top : ¬ old.Refines new := Program.not_refines_of_refutes (z := entryRegs "
                   f"{lean_list(entry)}) {given_ends} (by decide +kernel)")
    out.append("end Refutation")
    out.append(TRAILER.replace("_root_.GMIR.Program.Refines Composition.old Composition.new := Composition.top",
                               f"¬ _root_.GMIR.{statement.replace('(GMIR.', '(_root_.GMIR.')} := Refutation.top")
               .replace("Composition.", "Refutation."))
    return "\n".join(out) + "\n", sides, "¬ GMIR." + statement


def check_refutation(graphs, inputs, ends, contract, *, timeout=300):
    """Let the kernel confirm that one entry state separates the two functions."""
    source, sides, theorem = render_refutation(graphs, inputs, ends, contract)
    return audited(source, sides, timeout, theorem, "Lean did not confirm the counterexample: ")


class Rejected(Exception):
    """Lean or the echo comparison rejected the composition."""


def run_lean(source, timeout):
    # GMIR_LEAN_SECONDS lowers the budget. It never raises it.
    timeout = min(timeout, int(os.environ.get("GMIR_LEAN_SECONDS", timeout)))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Composition.lean"
        path.write_text(source)
        start = time.monotonic()
        try:
            run = run_tree(["lake", "env", "lean", str(path)], cwd=ROOT, text=True, timeout=timeout,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           env={"LEAN_NUM_THREADS": "4", **os.environ})
        except subprocess.TimeoutExpired as exc:
            raise Rejected("verifier-limit: Lean exceeded the time limit") from exc
        return run, round(1000 * (time.monotonic() - start))


def check(doc, graphs, certificates, *, timeout=600, contract=None):
    """Render, run Lean and compare the echo. Return the checked facts."""
    source, sides, theorem = render(doc, graphs, certificates, contract=contract)
    return audited(source, sides, timeout, theorem, "Lean rejected the composition: ")


def check_compiled(doc, graphs, certificates, *, timeout=600, contract=None):
    """Development mode. The answer is a screening result with compiled code in its trusted base."""
    source, sides, _ = render(doc, graphs, certificates, compiled=True, contract=contract)
    run, elapsed = run_lean(source, timeout)
    if run.returncode:
        raise Rejected("the compiled checker rejected the composition: " + brief(run.stdout))
    lines = [json.loads(x) for x in run.stdout.splitlines() if x.startswith("{")]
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


def audited(source, sides, timeout, theorem, message):
    run, elapsed = run_lean(source, timeout)
    if run.returncode:
        raise Rejected(message + brief(run.stdout))
    return accepted(run.stdout, source, sides, theorem, elapsed)


def accepted(output, source, sides, theorem, elapsed):
    """Compare the program echo and the axiom report of a Lean run. Return the checked facts."""
    lines = [json.loads(x) for x in output.splitlines() if x.startswith("{")]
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
