"""Project one machine function to FlowGraph/v1. Both search and replay use it.

Every token of every instruction is either interpreted or kept verbatim in an
operation key that no profile accepts. Register names never enter the graph.
"""
from functools import cache, lru_cache
import hashlib
import itertools
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "region-core/python") not in sys.path:
    sys.path.insert(0, str(ROOT / "region-core/python"))

import analysis  # noqa: E402
import families  # noqa: E402
import region_asserts  # noqa: E402
import region_pointer  # noqa: E402
import region_vector  # noqa: E402
import region_vector_ops  # noqa: E402
import traps  # noqa: E402
from dependencies import digests  # noqa: E402
from families import fields  # noqa: E402
from family import Source  # noqa: E402
from pairs import CARRY, DIVREM, OVERFLOW, PAIRS  # noqa: E402,F401  Tests read these names here.
from mir import FLAGS, Invalid, PARTIAL, Unsupported, is_partial, vector_index_width  # noqa: E402
from region_core import profiles, schema  # noqa: E402
from region_core.canon import RegionError
from region_core.graph.model import Graph, full_write  # noqa: E402
from region_core.storage import ALIAS, overlapping, units, view  # noqa: E402
from target import COPY_ABI, Unknown, byte_order, describe  # noqa: E402
from worker import HEADER, digest  # noqa: E402

RETURNS = ("S_ENDPGM", "SI_RETURN", "SI_RETURN_TO_EPILOG", "RET_ReallyLR", "PseudoRET", "RetRA")
TYPE = r"(?:<[^<>]+>|[\w]+)"
# Scalar floating-point types of the model pin (LLT::getFloatingPoint). A register of such a type holds a bit
# pattern of that width. Only operations that do not read the format can use it here: COPY, phis, returns and the
# operations with `formats` in their family. Each other operation with such a register is `unmodeled-type`.
FLOATS = {"f16": 16, "bf16": 16, "f32": 32, "f64": 64, "f80": 80, "f128": 128, "ppcf128": 128}
VREG = re.compile(rf"(?:(?:killed|dead|renamable) )*(%[\w]+)(?::([\w]+))?(?:\(({TYPE})\))?")
PREG = re.compile(r"(?:(?:killed|dead|renamable) )*(\$\w+)")
CHOICES = frozenset(families.CHOICES)
# Architectures whose triple this reader recognizes. Being on this list gives
# no operation a machine meaning. Every modeled operation is generic.
ARCHITECTURES = ("amdgcn", "amdgpu", "r600", "aarch64", "arm", "riscv", "x86_64", "i386", "i686", "mips", "powerpc", "ppc",
                 "spirv", "wasm")
SAFE = re.compile(r"[-\w.$]+")
# The orders of an atomic access (`toIRString`), and the numbers of `AtomicOrdering` that G_FENCE prints.
ORDERS = {1: "unordered", 2: "monotonic", 4: "acquire", 5: "release", 6: "acq_rel", 7: "seq_cst"}
ORDER = re.compile(rf"\b(?:{'|'.join(ORDERS.values())}|syncscope)\b")


@cache
def opcode_table():
    """The names of all modeled operations, and of those whose meaning does not depend on the LLVM revision."""
    return dict(operations=families.listed(), stable=families.listed(lambda op: op.stable))


@cache
def declarations():
    """The identity of the declarations of all operations."""
    return digest(digests(("integration/family.py", "integration/families/*.py")))


def scalar(ty):
    """Integer types compare by width. Other types keep their spelling."""
    return "i" + ty[1:] if ty and re.fullmatch(r"[si][1-9][0-9]*", ty) else ty


def integer(ty, op=None):
    limit = fields.PACKED_WIDTH if op in fields.PACKING else 256
    return ty is not None and re.fullmatch(r"i[1-9][0-9]*", ty) is not None and int(ty[1:]) <= limit


def payload(ty):
    """The integer type of the same width for a scalar floating-point type, else None."""
    return f"i{FLOATS[ty]}" if ty in FLOATS else None


def results(key, defs=None):
    """The number of results of a modeled operation. The parts of a value are as many as the definitions."""
    op, _ = families.split(key)
    if op is None or op.outs is None:
        return 1
    return len(op.lean) if type(op.lean) is tuple else max(2, len(defs or ()))


class Syntax:
    """Print canonical nodes in the standalone rewrite syntax."""

    @staticmethod
    def literal(ty, bits):
        w, value = int(ty[1:]), int(bits, 16)
        if w == 1:
            return "i1 true" if value else "i1 false"
        return f"i{w} {value - (1 << w) if value >> (w - 1) else value}"

    @staticmethod
    def render(op, flags, args):
        name, _, extra = op.partition(":")
        if name == "not":
            # The complement of a branch condition. It is part of a statement and never an instruction.
            return "G_XOR " + ", ".join([*args, "i1 true"])
        decl = families.OPERATIONS.get(name)
        if decl and callable(decl.statement):
            return " ".join([*flags, decl.statement(args, extra)])
        if decl and decl.immediate:
            shown = decl.immediate.text.format(extra)
            args = [shown, *args] if decl.immediate.place == "first" else [*args, shown]
        return " ".join([*flags, decl and decl.statement or name, ", ".join(args)])

    @staticmethod
    def header(dag):
        """The first lines of a statement: how it treats a division that can trap and an operation without a result."""
        return [traps.HEADER] * traps.needs_header(dag) + Syntax.partial(dag)

    @staticmethod
    def partial(dag):
        return [PARTIAL] * any(is_partial(op, args) for op, _, _, args in dag["nodes"])


def check_operands(key, defs, reads):
    """Reject a modeled integer operation with a wrong operand list.

    `defs` and `reads` hold integer types. Every later step, the interpreter
    and the proof statement rely on this shape. The family has the rule for the types.
    """
    op, extra = families.split(key)
    name = key.partition(":")[0]
    if op is None:
        raise Unsupported(key)
    if len(defs) != results(name, defs):
        raise Invalid(f"{name} needs {results(name, defs)} results, found {len(defs)}")
    if len(reads) < op.operands or len(reads) > op.operands and not op.variadic:
        raise Invalid(f"{name} needs {op.operands} operands, found {len(reads)}")
    if not op.types([int(t[1:]) for t in defs], [int(t[1:]) for t in reads], extra):
        raise Invalid(f"{key} operand types {', '.join([*defs, *reads])}")


def hexbits(value, ty):
    w = int(ty[1:])
    if not -(1 << (w - 1)) <= value < 1 << w:
        raise Invalid("integer out of range for " + ty)
    return f"{value % (1 << w):0{(w + 3) // 4}x}"


def separate(instrs, edges, exits, clash):
    """True if no value of a location depends on a write to another view of the same storage.

    `clash(names)` says that two of the names are different views of one storage. The function reads $vgpr0_vgpr1 at
    its start and returns $vgpr0, for example. Each read of a shared view sees
    the entry state, because it is in the entry block before the first write, and the entry block runs once. The
    written names are disjoint, and each path to an exit writes each of them that the exit observes. Only a COPY and
    an exit read a location. Two entry registers that share storage are not independent: `contract.register_overlap`
    refuses each claim about such a pair, for a proof and for a refutation.
    """
    written = {w["location"] for i in instrs for w in i["writes"]}
    if clash(written):
        return False
    seen = [(x["block"], o["read"]["loc"]) for x in exits for o in x["observes"] if "loc" in o["read"]]
    names = {r["loc"] for i in instrs for r in i["reads"] if "loc" in r} | {loc for _, loc in seen}
    shared = {r for r in names - written if clash({r, *written})}
    dirty = any(e["to"] == "bb.0" for e in edges)
    wrote = {}
    for i in instrs:
        block = i["id"].partition("/")[0]
        if any(r.get("loc") in shared for r in i["reads"]) and (dirty or block != "bb.0"):
            return False
        for w in i["writes"]:
            dirty = True
            wrote.setdefault(block, set()).add(w["location"])
    if any(loc in shared for _, loc in seen):
        return False
    # The names that each path from the entry to the end of a block writes: the largest solution.
    before, ends = {}, {b: set(written) for e in edges for b in (e["from"], e["to"])}
    for e in edges:
        before.setdefault(e["to"], []).append(e["from"])
    changed = True
    while changed:
        changed = False
        for b in ends:
            start = set() if b == "bb.0" or b not in before else set.intersection(*(ends[p] for p in before[b]))
            new = start | wrote.get(b, set())
            changed |= new != ends[b]
            ends[b] = new
    return all(loc not in written or loc in ends.get(block, wrote.get(block, ())) for block, loc in seen)


class Builder:
    def __init__(self, function, side, raw_digest, profile_ref, arch=None):
        self.f, self.side, self.arch = function, side, arch
        self.raw, self.profile = raw_digest, profile_ref
        self.unknowns, self.regs, self.types = [], {}, {}
        # `spelled` has the declared type of each register. `floats` has the registers of a scalar
        # floating-point type; `types` has the integer type of their width.
        self.floats, self.spelled = {}, {}
        self.banks = {}     # The register bank or class of each register, as in the text.
        self.locations = {}
        self.written = set()
        self.lacking, self.first = {}, 0

    def unknown(self, kind, at, detail=""):
        self.unknowns.append(dict(kind=kind, at=at, detail=detail))

    def use(self, text, at):
        """Read one register operand as (kind, name, type) or None."""
        if m := VREG.fullmatch(text):
            return "v", m[1], self.annotation(m)
        if m := PREG.fullmatch(text):
            return "p", m[1], None
        return None

    def annotation(self, m):
        """The payload type of the annotation on a register use, or None. An undef use has the same rule."""
        if m[3] and m[1] in self.regs and (m[3] in FLOATS or m[1] in self.floats) and self.floats.get(m[1]) != m[3]:
            raise Unsupported("inconsistent type for " + m[1])
        return payload(m[3]) or scalar(m[3])

    def read(self, text, at):
        x = self.use(text, at)
        if not x or x[0] != "v":
            raise Unsupported("expected a virtual register in " + text)
        if x[1] not in self.regs:
            raise Unsupported("undefined register " + x[1])
        ty = self.types.get(x[1])
        if x[2] and ty and x[2] != ty:
            raise Unsupported("inconsistent type for " + x[1])
        return dict({"def": self.regs[x[1]]}, type=ty or x[2] or "untyped")

    def value(self, text, ident, line):
        """Read an operand of a PHI, a branch or a return. It can be an undef use.

        These places have no operation key that can name the undef use. ProcessImplicitDefs.cpp makes a use of an
        IMPLICIT_DEF register an undef use, so the graph gets an IMPLICIT_DEF for it. That definition
        is in the entry block, which dominates each use. It has no value and thus no place in the execution.
        One instruction has one definition for each register.
        """
        m = VREG.fullmatch(text.removeprefix("undef ")) if text.startswith("undef ") else None
        if not m:
            return self.read(text, ident)
        ty = self.annotation(m) or self.types.get(m[1], "untyped")
        if self.types.get(m[1], ty) != ty:
            raise Unsupported("inconsistent type for " + m[1])
        if (ident, m[1]) not in self.lacking:
            self.lacking[ident, m[1]] = dict(
                id=f"bb.0/{self.first + len(self.lacking)}", origin=dict(line=line, types=[]), opKey="IMPLICIT_DEF",
                flags=[], valueIdentity="unique", defs=[ty], reads=[], writes=[],
                effects=effects(unknowns=["nondeterministic-value"]))
        return dict({"def": self.lacking[ident, m[1]]["id"] + "#0"}, type=ty)

    def build(self):
        f = self.f
        blocks = f["blocks"]
        if not blocks:
            raise Unsupported("machine function without blocks")
        spans = [b["start"] for b in blocks] + [len(f["body"])]
        ids = {"%" + b["name"]: k for k, b in enumerate(blocks)}
        if len(ids) != len(blocks):
            raise Invalid("duplicate block")
        table, rows = [], []
        # Register names resolve in a first pass, since phis read forward.
        for k, b in enumerate(blocks):
            here = []
            for n in range(spans[k], spans[k + 1]):
                item = f["body"][n]
                if "opcode" not in item:
                    if not re.match(r"(bb\.\d+|liveins:|successors:|predecessors:|;|#|$)", item["text"]):
                        raise Unsupported("unknown line " + item["text"][:80])
                    continue
                ident = f"bb.{k}/{len(here)}"
                left, flags, op, args, memory = split(item)
                original = families.original_opcode(item)
                if original != op:
                    if not args or args[0] != item["arguments"][0]:
                        raise Unsupported("inconsistent intrinsic operand")
                    op, args = original, args[1:]
                for j, d in enumerate(left):
                    m = re.fullmatch(rf"(?:dead )?(%\w+):(\w+)(?:\(({TYPE})\))?", d)
                    if m:
                        if m[1] in self.regs:
                            raise Unsupported("multiple definitions of " + m[1])
                        self.regs[m[1]] = f"{ident}#{j}"
                        self.types[m[1]] = scalar(m[3]) if m[3] else "class:" + m[2]
                        self.spelled[m[1]], self.banks[m[1]] = m[3], m[2]
                        if m[3] in FLOATS:
                            self.floats[m[1]] = m[3]
                            self.types[m[1]] = payload(m[3])
                here.append((ident, n, left, flags, op, args, memory))
            rows.append(here)
        self.first = len(rows[0])
        edges, exits = [], []
        instrs = []
        for k, here in enumerate(rows):
            start = len(instrs)
            self.phi_rows = []
            for row in here:
                instrs.append(self.instruction(k, *row))
            table.append(dict(id=f"bb.{k}", ordinal=k, instrs=[i["id"] for i in instrs[start:]]))
        # A division by a constant that is never exceptional has no effect. The constant can be in a later block.
        consts = {f"{i['id']}#0": int(i["reads"][0]["imm"], 16) for i in instrs
                  if i["opKey"] == "const" and len(i["reads"]) == 1 and "imm" in i["reads"][0]}
        for i in instrs:
            if i["effects"] and i["effects"].get("mayTrap") and traps.safe(
                    i["opKey"], int(i["defs"][0][1:]), consts.get(i["reads"][1].get("def"))):
                i["effects"] = None
        for k, here in enumerate(rows):
            self.control(k, here, ids, blocks, edges, exits)
        self.transfers(rows, ids, edges)
        # The new definitions go before the terminators of the entry block, which can read them.
        at = next((n for n, row in enumerate(rows[0]) if row[4] in ("G_BR", "G_BRCOND", *RETURNS)), self.first)
        instrs[at:at] = self.lacking.values()
        table[0]["instrs"][at:at] = [i["id"] for i in self.lacking.values()]
        bad = overlapping(self.locations, self.arch)
        if bad and self.written and not separate(instrs, edges, exits, lambda names: overlapping(names, self.arch)):
            self.unknown(ALIAS, None, bad)
        last = {(i["id"].partition("/")[0], w["location"]): w["value"]["type"] for i in instrs for w in i["writes"]}
        for x in exits:
            for o in x["observes"]:
                if "loc" in o["read"]:
                    loc = o["read"]["loc"]
                    ty = self.locations.get(loc, "untyped")
                    left = last.get((x["block"], loc), ty)
                    # A function can read a register as a vector and return an integer in it. The exit has the last type.
                    o["type"] = o["read"]["type"] = left if any(map(region_vector.shape, (ty, left))) else ty
        return dict(schema="FlowGraph/v1", revision=schema.load("FlowGraph/v1")[0], side=self.side,
                    rawDigest=self.raw, profileRef=self.profile, entry="bb.0", blocks=table, instrs=instrs,
                    edges=edges, exits=exits, unknowns=self.unknowns)

    def location(self, reg, ty, at):
        if self.locations.setdefault(reg, ty) != ty:
            self.unknown("register-view", at, reg)

    def instruction(self, block, ident, n, left, flags, op, args, memory):
        item = self.f["body"][n]
        # A hint has no effect on the value or on poison, so two functions that differ in it only are equal here.
        hints = families.OPERATIONS[op].hints if op in families.OPERATIONS else ()
        flags = [f for f in flags if f not in hints]
        record = dict(id=ident, origin=dict(line=n, types=re.findall(rf"\(({TYPE})\)", item["text"])),
                      opKey=op, flags=sorted(flags), valueIdentity="structural", defs=[], reads=[], writes=[],
                      effects=None)
        # Special cases bypass operation(). Consume the entire operand list
        # before projecting any of them to a pure value or a control edge.
        if op in ("G_PHI", "PHI", "G_CONSTANT", "G_BR", "G_BRCOND", "COPY", *RETURNS):
            if any("implicit-def" in a.split() or a.startswith("def ") for a in args):
                raise Unsupported(f"unknown-implicit-write at {ident} ({op})")
            arity = {"G_CONSTANT": (1, 1), "G_BR": (0, 1), "G_BRCOND": (0, 2), "COPY": (1, 1)}
            if flags or memory or (op in arity and arity[op] != (len(left), len(args))):
                raise Unsupported(f"unmodeled {op} form at {ident}")
            if op in RETURNS:
                explicit = [a for a in args if not a.startswith("implicit ")]
                if left or len(explicit) > 1 or (op == "S_ENDPGM" and len(explicit) != 1):
                    raise Unsupported(f"unmodeled return at {ident}")
        if op in ("G_PHI", "PHI"):
            if len(left) != 1 or not args or not (m := VREG.fullmatch(left[0])) or m[1] not in self.types:
                raise Unsupported("unmodeled phi form")
            record.update(opKey="phi", valueIdentity="unique", defs=[self.types[m[1]]])
            return record
        if op in ("G_BR", "G_BRCOND", *RETURNS):
            if op == "G_BR":
                record["opKey"] = "br"
            elif op == "G_BRCOND":
                record.update(opKey="brcond", reads=[self.value(args[0], ident, n)])
            else:
                record["opKey"] = ":".join([op, *(a for a in args if not a.startswith("implicit "))])
            return record
        if op == "COPY":
            if done := self.copy(record, left[0], args[0], ident):
                return done
        if op == "G_CONSTANT" and (
                m := re.fullmatch(r"([is][1-9][0-9]*) (-?\d+|true|false)", args[0])):
            dest = VREG.fullmatch(left[0])
            ty = self.types.get(dest[1]) if dest else None
            if integer(ty) and scalar(m[1]) == ty and dest[1] not in self.floats:
                value = dict(true=1, false=0).get(m[2])
                bits = hexbits(int(m[2]) if value is None else value, ty)
                record.update(opKey="const", defs=[ty], reads=[dict(imm=bits, type=ty)])
                return record
        return self.operation(record, left, flags, op, args, memory, ident)

    def copy(self, record, left, arg, ident):
        a, b = self.use(left, ident), self.use(arg, ident)
        if not a or not b or a[0] == "v" and a[1] not in self.types:
            return None
        if a[0] == b[0] == "v":
            r = self.read(arg, ident)
            # MachineVerifier: a generic COPY keeps the type. A floating-point type is not the integer type.
            if not integer(r["type"]) or r["type"] != self.types[a[1]] or self.floats.get(a[1]) != self.floats.get(b[1]):
                return None
            record.update(defs=[r["type"]], reads=[r])
            return record
        if a[0] == "v" and b[0] == "p":
            ty = self.types[a[1]]
            self.location(b[1], ty, ident)
            record.update(defs=[ty], reads=[dict(loc=b[1], type=ty)])
            if not integer(ty):
                self.unknown("unmodeled-type", ident, ty)
            return record
        if a[0] == "p" and b[0] == "v":
            r = self.read(arg, ident)
            self.location(a[1], r["type"], ident)
            self.written.add(a[1])
            record["writes"] = [dict(location=a[1], bitRange=None, laneSet=None, guard=None, value=r,
                                     otherwise="preserve")]
            if not integer(r["type"]):
                self.unknown("unmodeled-type", ident, r["type"])
            return record
        return None

    def undef(self, text, slots, op):
        """Name an undef use of a virtual register as `undef:SLOT:TYPE:SHARE`, or return None.

        SLOT is the position among the value operands. The use does not read its register, so it is
        not a read of the graph. SHARE is the slot of the first ordinary use of the same register, or else of the
        first undef use: MachineOperand.h permits an instruction to rely on one value for all its undef uses
        of one register, and a use of an IMPLICIT_DEF register is the same as an undef use.
        `slots` has the register of each value operand so far, and if its use is an undef use. The caller adds
        SHARE when it knows all operands.
        """
        m = VREG.fullmatch(text.removeprefix("undef ")) if text.startswith("undef ") else None
        if not m:
            return None
        slot, ty = len(slots), self.annotation(m) or self.types.get(m[1], "untyped")
        if self.types.get(m[1], ty) != ty:
            raise Unsupported("inconsistent type for " + m[1])
        if op not in {"G_BITCAST", *CHOICES}:
            # The key keeps a floating-point type, so `region_float.imported` can reject an operation that does not accept it.
            ty = self.floats.get(m[1]) or (m[3] if m[3] in FLOATS else ty)
        slots.append((m[1], True))
        return f"undef:{slot}:{ty}:"

    def operation(self, record, left, flags, op, args, memory, ident):
        """Model a pure integer operation or mark exactly why it is not one."""
        reads, extra, problems, slots = [], [], [], []
        # The declared types of the registers, as LLVM spells them. G_BITCAST must change the type.
        spelled = []
        for d in left:
            m = re.fullmatch(rf"(?:dead )?(%\w+):(\w+)(?:\(({TYPE})\))?", d)
            if m:
                record["defs"].append(self.types[m[1]])
                spelled.append(self.spelled.get(m[1]))
            else:
                problems.append("unknown-implicit-write")
                extra.append(d)
        for a in args:
            x = self.use(a, ident)
            if a.startswith(("implicit-def ", "dead implicit-def ", "def ")):
                problems.append("unknown-implicit-write")
                extra.append(a)
            elif "undef " in a:
                problems.append("nondeterministic-value")
                name = self.undef(a, slots, op)
                if name:
                    spelled.append(self.spelled.get(slots[-1][0]))
                extra.append(name or re.sub(r"%\w+", "%", a))
            elif x and x[0] == "v":
                reads.append(self.read(a, ident))
                slots.append((x[1], False))
                spelled.append(self.spelled.get(x[1]))
            elif a.startswith("implicit %"):
                reads.append(self.read(a.removeprefix("implicit "), ident))
                slots.append((self.use(a.removeprefix("implicit "), ident)[1], False))
                extra.append("implicit")
            elif x or a.startswith("implicit $"):
                problems.append("physical-register-read")
                extra.append(a)
            else:
                extra.append(a)
        for k, x in enumerate(extra):
            if x.startswith("undef:"):
                name = slots[int(x.split(":")[1])][0]
                extra[k] += str(slots.index((name, False) if (name, False) in slots else (name, True)))
        record["reads"] = reads
        key = op
        # An immediate operand has a fixed place. In another place it stays in `extra`, and no rule reads it.
        first, last = (args[0], args[-1]) if args else (None, None)
        decl = families.OPERATIONS.get(op)
        # An immediate of a `derived` operation stays in the text for the hook of its family.
        if decl and decl.immediate and decl.derived and extra:
            place = first if decl.immediate.place == "first" else last
            if any(re.fullmatch(decl.immediate.pattern, x) for x in extra) and not re.fullmatch(decl.immediate.pattern, place):
                raise Invalid(f"{op} needs its immediate {decl.immediate.place} at {ident}")
        if decl and decl.immediate and not decl.derived and extra:
            place, pattern = decl.immediate.place, decl.immediate.pattern
            if place == "first" and extra[0] == first and (m := re.fullmatch(pattern, extra[0])):
                key, extra = f"{op}:{m[1]}", extra[1:]
            elif place == "last" and extra[-1] == last and (m := re.fullmatch(pattern, extra[-1])) and all(
                    x.startswith("undef:") for x in extra[:-1]):
                key, extra = f"{op}:{m[1]}", extra[:-1]
        # A register of a floating-point type holds bits whose meaning only COPY, phis and `formats` operations keep.
        formatted = any(s in FLOATS for s in spelled)
        if target := families.target_operation(op):
            if memory or problems or extra:
                raise Unsupported(f"{op}: unmodeled operand or effect at {ident}")
            if flags:
                raise Unsupported(f"{op}: unmodeled flag at {ident}")
            inputs = [r["type"] for r in reads]
            matches = (target.accepts(spelled[:len(left)], spelled[len(left):]) if formatted or target.fp_site else
                       target.accepts(record["defs"], inputs))
            if target.lean is None:
                # Preserve opaque values and the original gap even on identical snapshots.
                reason = target.gap if matches or target.intrinsic else "unsupported operand shape"
                record["effects"] = effects(unknowns=[f"target-model: {op}: {reason}", "unmodeled-target-opcode"])
            elif not matches:
                raise Unsupported(f"{op}: unsupported operand shape at {ident}")
            else:
                # Only the checked expansion can remove this effect.
                record["effects"] = effects(unknowns=["missing-semantic-justification"])
        elif memory or re.search(r"_(?:SEXT|ZEXT|INDEXED)?_?(LOAD|STORE|ATOMIC|FENCE|MEM)", op) or op in (
                "G_LOAD", "G_STORE", "G_SEXTLOAD", "G_ZEXTLOAD", "G_FENCE"):
            record["effects"] = effects(events=[memory_event(op, args, memory)])
        elif problems:
            if decl and decl.declared and len(spelled) == 1 + decl.operands and (wrong := decl.declared(spelled)):
                raise Invalid(f"{wrong} at {ident}")
            # `region_float.TRANSPARENT`: these operations have the same meaning for a floating-point register.
            if formatted and op not in CHOICES and not (decl and (decl.formats or decl.transparent)):
                problems.append("unmodeled-type")
            record["effects"] = effects(unknowns=list(dict.fromkeys(problems)))
        elif op in CHOICES:
            record["effects"] = effects(unknowns=["nondeterministic-value"])
        elif not decl and families.target_family(op):
            record["effects"] = effects(unknowns=["unmodeled-target-opcode"])
        elif len(left) > 1 and not (decl and decl.outs):
            record["effects"] = effects(unknowns=["unmodeled-multi-result"])
        elif decl and decl.rounding and not formatted and self.rounded(decl, record, left, flags, key, extra, ident):
            pass
        elif op in region_vector.STRUCTURE and any(a in extra for a in args[:-1]):
            raise Invalid(f"{op} needs its immediate as the last operand at {ident}")
        elif formatted and op in region_vector.STRUCTURE and any(
                map(region_vector.shape, [*record["defs"], *(r["type"] for r in reads)])):
            # `types` has the integer type of a floating-point register, so `region_vector` cannot see the difference.
            record["effects"] = effects(unknowns=["unmodeled-type"])
        elif formatted and op in region_vector_ops.INTEGER and any(
                map(region_vector.shape, [*record["defs"], *(r["type"] for r in reads)])):
            # The same for region_vector_ops.py, which accepts an instruction with one of these gaps alone.
            record["effects"] = effects(unknowns=["unmodeled-type", "unmodeled-opcode"])
        elif not families.modeled(key) or extra or not left:
            record["effects"] = effects(unknowns=["unmodeled-opcode"])
        elif any(f not in FLAGS or op not in FLAGS[f] for f in flags):
            record["effects"] = effects(unknowns=["unmodeled-flag"])
        elif not all(integer(t, op) for t in [*record["defs"], *(r["type"] for r in reads)]) or \
                formatted and not decl.formats:
            record["effects"] = effects(unknowns=["unmodeled-type"])
        elif decl.gap and (reason := decl.gap(*([int(t[1:]) for t in ts] for ts in (
                record["defs"], [r["type"] for r in reads])))):
            # Valid MIR that this model gives no value.
            record["effects"] = effects(unknowns=[reason])
        else:
            try:
                check_operands(key, record["defs"], [r["type"] for r in reads])
                if decl.declared and (wrong := decl.declared(spelled)):
                    raise Invalid(wrong)
                if op in region_asserts.EXTENSIONS:
                    banks = [self.banks[re.search(r"%\w+", x)[0]] for x in (left[0], args[0])]
                    if (kept := region_asserts.keeps_bank(*banks)) is None:
                        raise Unsupported(f"register bank of {op} at {ident}")
                    if not kept:
                        raise Invalid(f"{op} cannot change the register bank or class")
            except Invalid as exc:
                raise Invalid(f"{exc} at {ident}") from exc
            if decl.traps:
                record["effects"] = dict(effects(), mayTrap=True)
        if record["effects"] and not record["effects"].get("mayTrap"):
            record["valueIdentity"] = "unique"
            key = " ".join([key, *extra, *(["::", memory] if memory else [])])
        record["opKey"] = key
        return record

    @staticmethod
    def rounded(decl, record, left, flags, key, extra, ident):
        """Mark an operation whose rounding direction the deterministic model does not have. Say if it is one."""
        types, scale = [*record["defs"], *(r["type"] for r in record["reads"])], key.partition(":")[2]
        if not scale or extra or flags or len(left) != 1 or not all(map(integer, types)):
            return False
        reason = decl.rounding(scale, int(types[0][1:]))
        if reason is None:
            return False
        try:
            check_operands(key, types[:1], types[1:])
        except Invalid as exc:
            raise Invalid(f"{exc} at {ident}") from exc
        record["effects"] = effects(unknowns=[reason])
        return True

    @staticmethod
    def target(text, ids, message, pattern=analysis.BLOCK_REF):
        """The index of a block that the function has. A missing block is invalid MIR, not undefined behavior."""
        m = re.fullmatch(pattern, text)
        if not m:
            raise Unsupported(message)
        if m[1] not in ids:
            raise Invalid(f"missing block {m[1][1:]}: {message}")
        return ids[m[1]]

    def control(self, k, here, ids, blocks, edges, exits):
        """Build identified edges. Unknown control stays an explicit gap."""
        block = blocks[k]
        name = f"bb.{k}"
        tail = []
        for row in here:
            if row[4] in ("G_BR", "G_BRCOND", *RETURNS):
                tail.append(row)
            elif tail:
                raise Unsupported("instruction after terminator " + row[4])
        listed = []
        for s in block.get("successors", []):
            listed.append(self.target(s, ids, "unknown CFG destination",
                                      analysis.BLOCK_REF + r"(?:\((?:0x[\da-fA-F]+|\d+)\))?"))
        if len(set(listed)) != len(listed):
            raise Unsupported("duplicate successor of " + name)
        if block.get("successorSource") == "partial" and not (tail and tail[-1][4] in RETURNS):
            # Nothing falls through a return. Only other blocks stay open.
            self.unknown("unknown-control", name, "successors")
        if tail and tail[-1][4] in RETURNS:
            row, args = tail[-1], tail[-1][5]
            if len(tail) > 1 or listed:
                raise Unsupported("return with successors")
            observes, uses = [], [set(), set()]
            for a in args:
                if not a.startswith("implicit "):
                    if not re.fullmatch(r"-?\d+", a):
                        raise Unsupported("unmodeled return operand " + a)
                    continue
                text = a.removeprefix("implicit ")
                x = self.use(text.removeprefix("undef "), row[0])
                if not x or x[0] == "p" and text.startswith("undef "):
                    raise Unsupported("unmodeled return operand " + a)
                if x[0] == "v":
                    r = self.value(text, row[0], row[1])
                    uses[text.startswith("undef ")].add(x[1])
                    if uses[0] & uses[1]:
                        raise Unsupported("a return with an ordinary and an undef use of " + x[1])
                else:
                    r = dict(loc=x[1], type="untyped")
                observes.append(dict(slot=len(observes), read=r, type=r["type"]))
            exits.append(dict(id=f"exit{len(exits)}", block=name, instr=row[0], kind=row[4], observes=observes))
            return
        outcomes = []
        conds = [t for t in tail if t[4] == "G_BRCOND"]
        jumps = [t for t in tail if t[4] == "G_BR"]
        if len(conds) > 1 or len(jumps) > 1 or (jumps and tail[-1][4] != "G_BR"):
            self.unknown("unknown-control", name, "terminators")
            conds = []
        condition = None
        if conds:
            condition = self.value(conds[0][5][0], conds[0][0], conds[0][1])
            if condition["type"] != "i1":
                self.unknown("branch-condition-type", name, condition["type"])
            outcomes.append((self.target(conds[0][5][1], ids, "unknown conditional destination"), True))
        last = None
        if jumps:
            last = self.target(jumps[0][5][0], ids, "unknown branch destination")
        elif listed and k + 1 < len(blocks) and (conds or len(listed) == 1):
            last = k + 1
        if last is not None:
            outcomes.append((last, False if conds else None))
        # The successor list names each block once. The edges follow the
        # outcomes of the branch, and two of them can reach one block.
        if listed and ({t for t, _ in outcomes} != set(listed) or conds and last is None):
            opaque = here and here[-1][4]
            self.unknown("indirect-branch-guard" if opaque in ("G_BRJT", "G_BRINDIRECT") else "unknown-control",
                         name, str(opaque))
            outcomes = [(t, None) for t in listed]
        outcomes.sort(key=lambda x: listed.index(x[0]) if listed else 0)
        for slot, (t, when) in enumerate(outcomes if listed else ()):
            edges.append(dict({"from": name}, id=f"{name}@{slot}", slot=slot, to=f"bb.{t}",
                              condition=None if when is None else dict(read=condition, when=when), transfer=[]))
        if listed:
            return
        if tail:
            raise Unsupported("unknown CFG destination")
        # A pass fixture may end with output copies and no return at all.
        outputs = {}
        for row in reversed(here):
            m = re.fullmatch(r"(\$\w+)", row[2][0]) if row[4] == "COPY" and row[2] else None
            if not m:
                break
            outputs.setdefault(m[1], row[0])
        exits.append(dict(id=f"exit{len(exits)}", block=name, instr=None, kind="fixture-end", observes=[
            dict(slot=s, read=dict(loc=loc, type="untyped"), type="untyped") for s, loc in enumerate(sorted(outputs))]))

    def transfers(self, rows, ids, edges):
        into = {}
        for e in edges:
            into.setdefault(int(e["to"][3:]), {}).setdefault(int(e["from"][3:]), []).append(e)
        for k, here in enumerate(rows):
            for ident, n, left, flags, op, args, memory in here:
                if op not in ("G_PHI", "PHI"):
                    continue
                if len(args) % 2:
                    raise Unsupported("malformed phi")
                seen = set()
                for value, block in zip(args[::2], args[1::2]):
                    p = self.target(block, ids, "phi with a repeated or foreign predecessor")
                    if p in seen or p not in into.get(k, {}):
                        raise Unsupported("phi with a repeated or foreign predecessor")
                    seen.add(p)
                    # A phi names each predecessor once, for all of its edges.
                    for e in into[k][p]:
                        e["transfer"].append(dict({"def": ident + "#0"}, value=self.value(value, ident, n)))
                if seen != set(into.get(k, {})):
                    raise Unsupported("phi without a value for each incoming edge")


def effects(events=(), unknowns=()):
    return dict(mayRead=[], mayWrite=[], mustWrite=[], guardedWrites=[], events=list(events), unknowns=list(unknowns))


def memory_event(op, args, memory):
    """The event of one instruction that can access or order memory: its kind, the volatile flag, the orders and the fence.

    The kind is the name of the gap, so an atomic access and a fence never count as a plain access. An order can be
    in the memory operand or, for G_FENCE, in the first operand. The names of IR values and the quoted words are no order and no flag.
    """
    text = re.sub(r'"[^"]*"|[%@$][-\w$.]+', "", memory or "")
    orders = list(dict.fromkeys(ORDER.findall(text)))
    fence = "FENCE" in op
    if fence:
        orders += [ORDERS.get(int(a), "unknown") for a in args[:1] if a.isdecimal()]
    kind = "fence-effect" if fence else "atomic-effect" if orders or "ATOMIC" in op else "memory-effect"
    return dict(kind=kind, volatile=bool(re.search(r"\bvolatile\b", text)), orders=orders, fence=fence)


def split(item):
    """Split one line to definitions, flags, opcode, operands and memory text."""
    text = item["text"]
    if ";" in text or "/*" in text:
        masked = analysis.mask_strings(text)
        text = re.sub(r"/\*.*?\*/", "", text) if "/*" in masked else text
        cut = analysis.mask_strings(text).find(";")
        text = (text[:cut] if cut >= 0 else text).strip()
    code, _, memory = text.partition(" :: ")
    left, right = [], code
    if m := re.match(r"((?:[^=(]|\([^()]*\))*?)\s*= ?", code):
        if re.match(r"(?:[a-z-]+ )*[%$]", code):
            left, right = list(analysis.arguments(m[1])), code[m.end():]
    words = right.strip().split(None, 1)
    flags = []
    while words and words[0] in analysis.MI_FLAGS:
        flags.append(words[0])
        words = words[1].split(None, 1) if len(words) > 1 else []
    if not words or words[0] != item["opcode"] or flags != item["flags"]:
        raise Unsupported("unknown instruction form " + text[:80])
    args = list(analysis.arguments(words[1])) if len(words) > 1 else []
    defined = [re.match(r"(?:[a-z-]+ )*([%$]\w+)", d) for d in left]
    if None in defined or [d[1] for d in defined] != item["defs"][:len(left)]:
        raise Unsupported("unknown definition form " + text[:80])
    return left, flags, words[0], args, memory or None


@lru_cache(maxsize=8)
def read_functions(text):
    """Parse every machine function of one snapshot, YAML or debug dump.

    Callers share the result and do not change it.
    """
    names = analysis.snapshot_frames(text)
    found = {}
    analysis.read_dump(text, found, snapshot=names)
    if names and list(found) != names:
        raise Invalid("inconsistent machine dump")
    for f in found.values():
        # Analysis logs may retain several passes. A snapshot must identify one body.
        if "later" in f:
            raise Invalid("ambiguous machine dump")
        if "properties" in f:
            analysis.index_cfg(f)
    return found


def flags_of(function):
    """Read the stage flags of both printed forms."""
    p = function.get("properties")
    if isinstance(p, dict):
        def flag(k):
            v = p.get(k)
            return v == "true" if v in ("true", "false") else v
        return {key: flag(key) for key in profiles.STAGE_FLAGS}
    names = set(p or ())
    return dict(isSSA="IsSSA" in names, legalized="Legalized" in names, regBankSelected="RegBankSelected" in names,
                selected="Selected" in names, failedISel="FailedISel" in names)


def verification_flags(function):
    """Read the selected adapter's rejection flags separately from the five stage fields."""
    props = function.get("properties", ())
    if isinstance(props, dict):
        # LLVM yaml::parseBool accepts these exact false spellings. An
        # unrecognized value must never clear a rejection flag.
        false = ("n", "N", "no", "No", "NO", "off", "Off", "OFF", "false", "False", "FALSE")
        return props.get("failsVerification", "false") not in false, props.get("noVRegs", "false") not in false
    return "FailsVerification" in props, "NoVRegs" in props


def representation(function, *, selected=False):
    try:
        return profiles.representation(flags_of(function), selected=selected)
    except RegionError as exc:
        raise Unsupported(str(exc)) from exc


def resolve_extensions(function, profile, *, blocked=None):
    """Requirements of the original machine function, before any family rewrites its graph.

    Unregistered operations have no model to require. The importer retains their unknown
    effects. A successful resolution gives no instruction a generic interpretation.
    With `blocked`, keep target mismatches on opaque instructions so identical
    snapshots remain comparable. An executable model always requires a match.
    """
    stage = representation(function)
    required = {}
    for item in function["body"]:
        op = families.original_opcode(item)
        if not families.target_operation(op):
            continue
        ext = families.target_family(op).extension
        required.setdefault(ext.name, set()).add(op)
    result = []
    for name, operations in sorted(required.items()):
        ext = families.extension(name).extension
        if profile.get("representation") != stage or stage["kind"] not in ext.stages or any(verification_flags(function)):
            raise Unsupported(f"{name}: unsupported representation")
        triple, _, cpu = profile.get("targetId", "").partition("/")
        if triple.partition("-")[0] not in ext.architectures:
            reason = "architecture mismatch"
        elif profile.get("gaps") != [] or not cpu or cpu == "unspecified" or profile.get("modelPin") != HEADER["llvm"]:
            reason = "no applicable target: " + ", ".join(profile.get("gaps", []))
        elif (cpu not in ext.cpus or (ext.wave is not None and profile.get("waveSize") != ext.wave) or
              not set(ext.features).issubset(profile.get("features", ())) or
              not set(ext.capabilities).issubset(profile.get("capabilities", ()))):
            reason = "required target capability unavailable"
        else:
            result.append(families.dependency(name, operations))
            continue
        if blocked is None or any(families.target_operation(op).lean for op in operations):
            raise Unsupported(f"{name}: {reason}")
        blocked.update(dict.fromkeys(operations, reason))
    return result


def alias_reads(doc):
    """Keep dependencies of blocked reads through another physical view.

    A full write in the entry block precedes reads in all successor blocks.
    The one-location-per-view graph would otherwise invent a live-in for the
    other view. Keep the alias gap and give the read no executable semantics.
    """
    if not any(u["kind"] == ALIAS for u in doc["unknowns"]):
        return doc

    def storage(loc, ty):
        register = view(loc)
        if not register or not re.fullmatch(r"\$[vs]gpr\d+(?:_[vs]gpr\d+)*", register[0]):
            return None
        reg, shape = register
        parts = units(reg)
        # Vector lowering emits all lanes of a physical COPY consecutively.
        lanes = int(shape.partition("x")[0]) if shape else 1
        return parts if parts and lanes * (region_vector.scalar(ty) or 0) == 32 * len(parts) else None

    written, covered, instrs = {}, set(), []
    for ins in doc["instrs"]:
        if ins["opKey"] == "COPY" and not ins["effects"] and len(ins["reads"]) == 1 and "loc" in ins["reads"][0]:
            read, = ins["reads"]
            loc = read["loc"]
            needed = storage(loc, read["type"])
            if needed and needed <= covered and loc not in written:
                sources = [dict(loc=name, type=ty) for name, (parts, ty) in written.items() if parts & needed]
                ins = dict(ins, opKey=f"{ALIAS} {loc}", reads=sources, valueIdentity="unique",
                           effects=effects(unknowns=[ALIAS]))
        instrs.append(ins)
        if ins["id"].partition("/")[0] == doc["entry"]:
            for w in ins["writes"]:
                if full_write(w) and (parts := storage(w["location"], w["value"]["type"])):
                    written[w["location"]] = parts, w["value"]["type"]
                    covered.update(parts)
    return dict(doc, instrs=instrs)


def build_graph(function, side, raw_digest=None, profile_ref=None, arch=None, source=None):
    """`source` is a `family.Source`. Without it no pointer and no operation that depends on the byte order has a meaning."""
    representation(function)
    graph = Builder(function, side, raw_digest, profile_ref, arch).build()
    keys = {ins["id"]: ins["opKey"].split(" ")[0] for ins in graph["instrs"]}       # A hook can change the graph in place.
    for family in families.FAMILIES:
        if family.lower:
            graph = family.lower(graph, source)
    return alias_reads(derived(graph, keys))


def opcodes(graph):
    """The argument `keys` of `derived` for the hooks `project`: MIR instruction -> an opcode of its parts after the hooks `lower`.

    Retain the original target opcode even when every part now uses a generic opcode.
    Otherwise it is COPY or phi only if each part is one.
    """
    keys = {}
    for ins in graph["instrs"]:
        name, key = region_vector.owner(ins["id"]), ins["opKey"].split(" ")[0]
        if keys.get(name, "COPY") in ("COPY", "phi"):
            keys[name] = ins.get("semanticOrigin", {}).get("opcode", key)
    return keys


def derived(graph, keys):
    """The graph after the hooks `lower` or `project`, if each instruction still belongs to one MIR instruction. `keys` has the
    opcodes before the hooks.

    One MIR instruction selects one value for each register without a value that it reads. `ChoiceProgram.uses` keeps this for
    the instructions that a family made from it. It needs their names, and that they stand next to each other in the block of
    the MIR instruction. A COPY passes on that a register has no value, so it is no use. If a family writes another operation as a
    COPY, the graph has lost that use, and the instruction gets a gap.
    """
    from region_choice import source, undefined_values     # It imports this file.
    for block in graph["blocks"]:
        runs = [name for name, _ in itertools.groupby(map(region_vector.owner, block["instrs"]))]
        if len(set(runs)) != len(runs) or any(x not in keys or x.partition("/")[0] != block["id"] for x in runs):
            raise Unsupported("a family instruction without its MIR instruction in " + block["id"])
    # Reattach from the pre-hook owner map. Hooks can replace nodes, drop their
    # printed origins or emit multiple nodes for one original instruction.
    targets = {name: op for name, op in keys.items() if families.target_family(op)}
    if targets:
        seen = set()
        for ins in graph["instrs"]:
            name = region_vector.owner(ins["id"])
            if name not in targets:
                continue
            seen.add(name)
            op = targets[name]
            if (target := families.target_operation(op)) and target.lean:
                model = families.dependency(families.target_family(op).extension.name, [op])
                ins["semanticOrigin"] = dict(instruction=name, opcode=op, model=model)
            else:
                effect = ins["effects"] or {}
                if ins["opKey"].split(" ")[0] != op or not (effect.get("unknowns") or effect.get("events")):
                    raise Unsupported("unmodeled-target-opcode: " + op)
        if targets.keys() != seen:
            raise Unsupported("missing semantic dependency: lost target instruction")
    copies = [ins for ins in graph["instrs"] if ins["opKey"] == "COPY" and ins["reads"]
              and keys[region_vector.owner(ins["id"])] not in ("COPY", "phi")]
    if not copies:
        return graph
    lacking = frozenset().union(*undefined_values(graph))
    lost = {ins["id"] for ins in copies if any(source(r) in lacking for r in ins["reads"])}
    return dict(graph, instrs=[dict(ins, valueIdentity="unique", effects=effects(unknowns=["ambiguous-undefined-value"]))
                               if ins["id"] in lost else ins for ins in graph["instrs"]]) if lost else graph


@lru_cache(maxsize=8)
def embedded_target(text):
    """The machine description of the snapshot (target.describe), or None and the reason."""
    try:
        return describe(text), None
    except Unknown as exc:
        return None, str(exc)


def little_endian(text):
    """True or False for the byte order of the embedded data layout, or None if it is not known."""
    machine = embedded_target(text)[0]
    return byte_order(machine["layout"]) if machine else None


def architecture(text):
    machine = embedded_target(text)[0]
    return (machine["triple"] if machine else "").partition("-")[0]


def index_width(text):
    """The width of VectorIdxTy of the target (`region_vector.lower`), or None if it is not known."""
    return vector_index_width(architecture(text))


# The first part of the triple. A true lane is 1 there (SIISelLowering.cpp). It is all ones for AArch64 and R600.
LANE_ZERO_OR_ONE = ("amdgcn", "amdgpu")


def lane_rules(source):
    """The options of `region_vector.lower` for a `family.Source`. The families `loads` and `vectors` both give a lane its value."""
    if source is None:
        return dict(index=None, little=None)
    return dict(index=index_width(source.text), little=little_endian(source.text),
                pinned=source.revision in (None, HEADER["llvm"]), truth=architecture(source.text).startswith(LANE_ZERO_OR_ONE))


def pointers(text, name, other=None):
    """What the module says about the pointers of the function `name`.

    `other` is the text of the other capture of the pair. Without it no object has an address.
    """
    def read(text):
        machine, function = embedded_target(text)[0], read_functions(text).get(name)
        return machine and function and region_pointer.Machine(architecture(text), machine["layout"], text, name, function)
    machine, partner = read(text), other is not None and read(other)
    if machine and partner:
        machine.pair = region_pointer.correspond(machine, partner)
    return machine or None


def build_profile(function, snapshot_text, name, compiler, *, selected=False):
    """Describe one side. Missing required fields are errors, never defaults.

    The machine is the description that target.describe reads from the module
    text of the pinned LLVM tools. A dump without its IR function, or a module
    that the tools do not accept, has no machine: `target-unknown`, and no
    profile. An IR function without target attributes states that no CPU was
    selected.
    """
    stage = representation(function, selected=selected)
    target, problem = embedded_target(snapshot_text)
    if target is None:
        raise Unsupported("target-unknown: " + problem)
    if name not in target["functions"]:
        raise Unsupported("target-unknown: no IR definition of the function")
    attributes = target["functions"][name]["attributes"]
    for k, ok in (("triple", target["triple"]), ("datalayout", byte_order(target["layout"]) is not None)):
        if not ok:
            raise Unsupported("missing field " + k)
    # LLVM applies the features in order: a later entry can clear an earlier one and each feature
    # that implies it (MCSubtargetInfo ApplyFeatureFlag). The identity is the ordered list, so two
    # orders compare as different machines even when their effective sets could agree.
    features = [x for x in attributes.get("target-features", "").split(",") if x]
    waves = [n for n in (16, 32, 64) if f"+wavefrontsize{n}" in features]
    wave = waves[0] if len(waves) == 1 else "contradictory" if waves else "unspecified"
    both = sorted({x[1:] for x in features if x[0] == "+"} & {x[1:] for x in features if x[0] == "-"})
    problems = ["contradictory " + x for x in (*both, *(["wavefrontsize"] if len(waves) > 1 else []))]
    arch = target["triple"].partition("-")[0]
    if not arch.startswith(ARCHITECTURES):
        problems.append("unknown architecture " + arch)
    elif arch.startswith(("amdgcn", "amdgpu")) and not waves:
        problems.append("wavefrontsize not set")
    na = "not_applicable"
    return schema.check(dict(
        schema="TargetProfile/v1", revision=schema.load("TargetProfile/v1")[0],
        targetId=f"{target['triple']}/{attributes.get('target-cpu', 'unspecified')}", isaRevision=na, waveSize=wave, features=features,
        representation=stage, abi=COPY_ABI[byte_order(target["layout"])],
        entry="physical copies at entry", observations="observationRule",
        semantics=dict(profile=HEADER["profile"], llvm=HEADER["llvm"], protocol=HEADER["protocol"]), decoder=na,
        effects="pure", model=na, capabilities=["parse", "execute", "prove-local"],
        gaps=[k + " not set" for k in ("target-cpu", "target-features") if k not in attributes] + problems,
        # The complete machine: the contract compares it, and each difference blocks each function claim.
        provenance=dict(layout=target["layout"], opcodeTable=declarations(),
                        machine=dict(triple=target["triple"], datalayout=target["layout"],
                                     moduleFlags=target["moduleFlags"], function=target["functions"][name]["header"])),
        observationRule=dict(version=1, inputs="entry physical copies",
                             outputs="reaching definitions of the registers used by a return, or trailing output copies",
                             terminators=sorted(RETURNS)),
        captureCompiler=compiler, modelPin=HEADER["llvm"]), "TargetProfile/v1")


def graph_of(text, name, side, profile=None, other=None):
    """Rebuild one side from raw snapshot text. Strict replay starts here."""
    from region_core.canon import digest
    functions = read_functions(text)
    if name not in functions:
        raise Unsupported("function missing from snapshot: " + name)
    return Graph(build_graph(functions[name], side, hashlib.sha256(text.encode()).hexdigest(),
                             None if profile is None else digest(profile),
                             architecture(text), Source(text, name, side, other)))
