"""Project one machine function to FlowGraph/v1. Both search and replay use it.

Every token of every instruction is either interpreted or kept verbatim in an
operation key that no profile accepts. Register names never enter the graph.
"""
from functools import cache, lru_cache
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "region-core/python") not in sys.path:
    sys.path.insert(0, str(ROOT / "region-core/python"))

import analysis  # noqa: E402
import fixed_point  # noqa: E402
import region_asserts  # noqa: E402
import region_convert  # noqa: E402
import region_pointer  # noqa: E402
import region_vector  # noqa: E402
import region_vector_ops  # noqa: E402
import traps  # noqa: E402
from pairs import CARRY, DIVREM, OVERFLOW, PAIRS  # noqa: E402
from mir import FLAGS, Invalid, PARTIAL, Unsupported, is_partial  # noqa: E402
from region_core import schema  # noqa: E402
from region_core.graph.model import Graph  # noqa: E402
from target import Unknown, byte_order, describe  # noqa: E402
from worker import HEADER  # noqa: E402

TABLE = Path(__file__).with_name("region_opcodes.json")
RETURNS = ("S_ENDPGM", "SI_RETURN", "SI_RETURN_TO_EPILOG", "RET_ReallyLR", "PseudoRET", "RetRA")
TYPE = r"(?:<[^<>]+>|[\w]+)"
# Scalar floating-point types of the model pin (LLT::getFloatingPoint). A register of such a type holds a bit
# pattern of that width. Only operations that do not read the format can use it here: COPY, phis, returns and
# G_BITCAST. Each other operation with such a register is `unmodeled-type`.
FLOATS = {"f16": 16, "bf16": 16, "f32": 32, "f64": 64, "f80": 80, "f128": 128, "ppcf128": 128}
VREG = re.compile(rf"(?:(?:killed|dead|renamable) )*(%[\w]+)(?::([\w]+))?(?:\(({TYPE})\))?")
PREG = re.compile(r"(?:(?:killed|dead|renamable) )*(\$\w+)")
TRAPS = frozenset(traps.DIVISIONS)
CHOICES = {"G_IMPLICIT_DEF", "G_FREEZE", "G_ANYEXT", "IMPLICIT_DEF"}
# Architectures whose triple this reader recognizes. Being on this list gives
# no operation a machine meaning. Every modeled operation is generic.
ARCHITECTURES = ("amdgcn", "amdgpu", "r600", "aarch64", "arm", "riscv", "x86_64", "i386", "i686", "mips", "powerpc", "ppc",
                 "spirv", "wasm")
SAFE = re.compile(r"[-\w.$]+")
# An operation with an immediate has the key `OPCODE:IMMEDIATE`. The table lists the opcode only.
# The immediate of G_SEXT_INREG is a width below the width of the value: `G_SEXT_INREG:8`. `region_asserts.size` has the
# rule for an assertion.
IMMEDIATE = {"G_SEXT_INREG": "[1-9][0-9]{0,2}", "G_EXTRACT": "0|[1-9][0-9]{0,3}", "G_INSERT": "0|[1-9][0-9]{0,3}",
             **dict.fromkeys(region_asserts.OPERATIONS)}


@cache
def opcode_table():
    return json.loads(TABLE.read_text())


def table_name(key):
    """The name of an operation key in the opcode table."""
    op, colon, extra = key.partition(":")
    return op if colon and immediate(op, extra) else key


def scalar(ty):
    """Integer types compare by width. Other types keep their spelling."""
    return "i" + ty[1:] if ty and re.fullmatch(r"[si][1-9][0-9]*", ty) else ty


def integer(ty):
    return ty is not None and re.fullmatch(r"i[1-9][0-9]*", ty) is not None and int(ty[1:]) <= 256


def payload(ty):
    """The integer type of the same width for a scalar floating-point type, else None."""
    return f"i{FLOATS[ty]}" if ty in FLOATS else None


def results(key, defs=None):
    """The number of results of a modeled operation. `G_UNMERGE_VALUES` has as many as its definitions."""
    op = key.partition(":")[0]
    if op == "G_UNMERGE_VALUES":
        return max(2, len(defs or ()))
    return 2 if op in PAIRS else 1


def immediate(op, text):
    """Whether `text` is an immediate that the key of `op` can hold. `check_operands` compares it with the width."""
    if op in region_asserts.OPERATIONS:
        return region_asserts.size(f"{op}:{text}") is not None
    return op in IMMEDIATE and re.fullmatch(IMMEDIATE[op], text) is not None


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
        if name == "G_ICMP":
            args = [f"intpred({extra})", *args]
        elif name == "G_FCMP":
            args = [f"floatpred({extra})", *args]
        elif name in IMMEDIATE or name in fixed_point.NAMES or name == "G_IS_FPCLASS":
            args = [*args, extra]
        elif name == "G_BITCAST":
            # A legal scalar G_BITCAST changes the type and keeps each bit. Both types of the statement have the
            # width of the payload, so the checker reads it as the copy that it is (`mir.COPIES`).
            name = "COPY"
        return " ".join([*flags, name, ", ".join(args)])

    @staticmethod
    def header(dag):
        """The first lines of a statement: how it treats a division that can trap and an operation without a result."""
        partial = any(is_partial(op, args) for op, _, _, args in dag["nodes"])
        return [traps.HEADER] * traps.needs_header(dag) + [PARTIAL] * partial


UNARY = {"COPY", "G_ABS", "G_BITCAST", "G_BITREVERSE", "G_BSWAP", "G_CONSTANT_FOLD_BARRIER", "G_CTLS", "G_CTLZ",
         "G_CTLZ_ZERO_POISON", "G_CTPOP", "G_CTTZ", "G_CTTZ_ZERO_POISON", "G_EXTRACT", "G_ORC_B", "G_SEXT", "G_SEXT_INREG", "G_TRUNC",
         "G_TRUNC_SSAT_S", "G_TRUNC_SSAT_U", "G_TRUNC_USAT_U", "G_UNMERGE_VALUES", "G_ZEXT",
         *region_asserts.OPERATIONS}
TERNARY = {"G_FSHL", "G_FSHR", "G_SBFX", "G_SELECT", "G_UBFX"}
COUNTS = {"G_CTLS", "G_CTLZ", "G_CTLZ_ZERO_POISON", "G_CTPOP", "G_CTTZ", "G_CTTZ_ZERO_POISON"}
# The last operands of these operations are amounts of any width.
AMOUNTS = {"G_SHL": 1, "G_LSHR": 1, "G_ASHR": 1, "G_USHLSAT": 1, "G_SSHLSAT": 1, "G_ROTL": 1, "G_ROTR": 1,
           "G_FSHL": 1, "G_FSHR": 1, "G_UBFX": 2, "G_SBFX": 2}


def check_operands(key, defs, reads):
    """Reject a modeled integer operation with a wrong operand list.

    `defs` and `reads` hold integer types. Every later step, the interpreter
    and the proof statement rely on this shape.
    """
    op, _, extra = key.partition(":")
    if len(defs) != results(op, defs):
        raise Invalid(f"{op} needs {results(op, defs)} results, found {len(defs)}")
    want = 1 if op in UNARY or op in region_convert.KEYS else 3 if op in TERNARY or op in CARRY else 2
    if len(reads) < want or len(reads) > want and op != "G_MERGE_VALUES":
        raise Invalid(f"{op} needs {want} operands, found {len(reads)}")
    out, ins = int(defs[0][1:]), [int(t[1:]) for t in reads]
    if op in PAIRS:
        second = out if op in DIVREM else 1
        good = ins[:2] == [out, out] and int(defs[1][1:]) == second and ins[2:] == [1] * (op in CARRY)
    elif op in ("G_SEXT", "G_ZEXT"):
        good = ins[0] < out
    elif op.startswith("G_TRUNC"):
        good = ins[0] > out
    elif op in COUNTS:
        good = True
    elif op in region_convert.KEYS:
        good = region_convert.legal(op, out, ins[0])
    elif op in region_asserts.OPERATIONS:
        good = ins[0] == out and region_asserts.legal(key, out)
    elif op == "G_SEXT_INREG":
        good = ins[0] == out and extra.isdecimal() and 0 < int(extra) < out
    elif op in ("G_ICMP", "G_UCMP", "G_SCMP"):
        good = ins[0] == ins[1]
    elif op == "G_SELECT":
        good = ins[1] == ins[2] == out
    elif op == "G_MERGE_VALUES":
        good = len(set(ins)) == 1 and sum(ins) == out
    elif op == "G_UNMERGE_VALUES":
        # MachineVerifier: equal destination types whose sizes add up to the source.
        good = len(set(defs)) == 1 and out * len(defs) == ins[0]
    elif op in ("G_EXTRACT", "G_INSERT"):
        # MachineVerifier: the part is smaller than the whole and lies inside it. The offset counts bits from the
        # least significant one.
        whole, part = (ins[0], out) if op == "G_EXTRACT" else (out, ins[1])
        good = (extra.isdecimal() and str(int(extra)) == extra and part < whole and int(extra) + part <= whole
                and (op == "G_EXTRACT" or ins[0] == out))
    elif op == "G_BITCAST":
        # The sizes match. `Builder.operation` checks that the declared types differ.
        good = ins[0] == out
    elif op in ("G_UBFX", "G_SBFX"):
        # GenericOpcodes.td gives one type to the offset and the size.
        good = ins[0] == out and ins[1] == ins[2]
    elif op == "G_BSWAP":
        good = ins[0] == out and out % 16 == 0
    else:
        good = all(w == out for w in ins[:len(ins) - AMOUNTS.get(op, 0)])
    if not good:
        raise Invalid(f"{key} operand types {', '.join([*defs, *reads])}")


def hexbits(value, ty):
    w = int(ty[1:])
    if not -(1 << (w - 1)) <= value < 1 << w:
        raise Invalid("integer out of range for " + ty)
    return f"{value % (1 << w):0{(w + 3) // 4}x}"


def units(reg, fp=True):
    """Split a physical register name into storage units, or return None.

    `fp` says that one number names one FP register, as on AArch64. On Arm,
    $d0 holds $s0 and $s1 instead.
    """
    name = reg[1:].removesuffix("_lo16").removesuffix("_hi16")
    if re.fullmatch(r"([vsat]gpr|ttmp)\d+(_\1\d+)*", name):
        return frozenset(name.split("_"))
    if m := re.fullmatch(r"[wx](\d+)", name):
        return frozenset(["x" + m[1]])
    if m := re.fullmatch(r"[bhsdqz](\d+)", name):
        return frozenset(["z" + m[1]]) if fp else None
    if re.fullmatch(r"(scc|vcc|vcc_lo|vcc_hi|exec|exec_lo|exec_hi|m0|mode)", name):
        return frozenset(["m0"] if name == "m0" else [name.partition("_")[0]])
    if m := re.fullmatch(r"(src_(?:shared|private)_base)(_lo|_hi)?", name):
        # AMDGPU aperture registers (SIRegisterInfo.td). They are read-only.
        return frozenset([m[1]])
    return None


def overlapping(locations, arch=None):
    """Two names may alias unless both families are known and disjoint."""
    names = sorted(locations)
    sizes = {x[1] for x in names if re.fullmatch(r"\$[bhsdqz]\d+", x)}
    fp = len(sizes) < 2 or (arch or "").startswith("aarch64")
    table = {x: units(x, fp) for x in names}
    owner = {}
    for x in names:
        if table[x] is None:
            return x if len(names) > 1 else None
        for u in table[x]:
            if owner.setdefault(u, x) != x:
                return x
    return None


class Builder:
    def __init__(self, function, side, raw_digest, profile_ref, arch=None):
        self.f, self.side, self.arch = function, side, arch
        self.raw, self.profile = raw_digest, profile_ref
        self.unknowns, self.regs, self.types = [], {}, {}
        # `spelled` has the declared type of each register. `floats` has the registers of a scalar
        # floating-point type; `types` has the integer type of their width.
        self.floats, self.spelled = {}, {}
        self.locations = {}
        self.written = set()
        self.lacking, self.first = {}, 0

    def unknown(self, kind, at, detail=""):
        self.unknowns.append(dict(kind=kind, at=at, detail=detail))

    def use(self, text, at):
        """Read one register operand as (kind, name, type) or None."""
        if m := VREG.fullmatch(text):
            if m[3] and m[1] in self.regs and (m[3] in FLOATS or m[1] in self.floats) and self.floats.get(m[1]) != m[3]:
                raise Unsupported("inconsistent type for " + m[1])
            return "v", m[1], payload(m[3]) or scalar(m[3])
        if m := PREG.fullmatch(text):
            return "p", m[1], None
        return None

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
        ty = scalar(m[3]) or self.types.get(m[1], "untyped")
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
                for j, d in enumerate(left):
                    m = re.fullmatch(rf"(?:dead )?(%\w+):(\w+)(?:\(({TYPE})\))?", d)
                    if m:
                        if m[1] in self.regs:
                            raise Unsupported("multiple definitions of " + m[1])
                        self.regs[m[1]] = f"{ident}#{j}"
                        self.types[m[1]] = scalar(m[3]) if m[3] else "class:" + m[2]
                        self.spelled[m[1]] = m[3]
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
        if bad and self.written:
            self.unknown("register-alias", None, bad)
        for x in exits:
            for o in x["observes"]:
                if "loc" in o["read"]:
                    o["type"] = o["read"]["type"] = self.locations.get(o["read"]["loc"], "untyped")
        return dict(schema="FlowGraph/v1", revision=schema.load("FlowGraph/v1")[0], side=self.side,
                    rawDigest=self.raw, profileRef=self.profile, entry="bb.0", blocks=table, instrs=instrs,
                    edges=edges, exits=exits, unknowns=self.unknowns)

    def location(self, reg, ty, at):
        if self.locations.setdefault(reg, ty) != ty:
            self.unknown("register-view", at, reg)

    def instruction(self, block, ident, n, left, flags, op, args, memory):
        item = self.f["body"][n]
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
        # The key keeps a floating-point type, so `region_float.imported` can reject an operation that does not accept it.
        slot, ty = len(slots), scalar(m[3]) or self.floats.get(m[1]) or self.types.get(m[1], "untyped")
        # An operation without an integer meaning gives no program here. `region_float` names its gap.
        named = op not in opcode_table()["operations"] and op not in CHOICES and self.floats.get(m[1]) == ty
        if m[3] and self.types.get(m[1], ty) != ty and not named:
            raise Unsupported("inconsistent type for " + m[1])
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
                extra.append(self.undef(a, slots, op) or re.sub(r"%\w+", "%", a))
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
        if op == "G_ICMP" and extra and (m := re.fullmatch(r"intpred\((\w+)\)", extra[0])):
            key, extra = "G_ICMP:" + m[1], extra[1:]
        elif extra and immediate(op, extra[-1]) and all(
                x.startswith("undef:") for x in extra[:-1]):
            # The offset of G_EXTRACT and G_INSERT is an immediate (MachineVerifier: "offset must be a constant").
            key, extra = op + ":" + extra[-1], extra[:-1]
        elif op in fixed_point.NAMES and extra and re.fullmatch(fixed_point.SCALE, extra[-1]) and all(
                x.startswith("undef:") for x in extra[:-1]):
            key, extra = op + ":" + extra[-1], extra[:-1]
        modeled = opcode_table()["operations"]
        name = table_name(key)
        # A register of a floating-point type holds bits whose meaning only G_BITCAST, COPY and phis keep.
        formatted = any(s in FLOATS for s in spelled)
        if memory or re.search(r"_(?:SEXT|ZEXT|INDEXED)?_?(LOAD|STORE|ATOMIC|FENCE|MEM)", op) or op in (
                "G_LOAD", "G_STORE", "G_SEXTLOAD", "G_ZEXTLOAD", "G_FENCE"):
            record["effects"] = effects(events=[dict(kind="memory-effect", volatile="volatile" in (memory or ""))])
        elif problems:
            record["effects"] = effects(unknowns=list(dict.fromkeys(problems)))
        elif op in CHOICES:
            record["effects"] = effects(unknowns=["nondeterministic-value"])
        elif op.startswith("G_AMDGPU_"):
            record["effects"] = effects(unknowns=["unmodeled-target-opcode"])
        elif len(left) > 1 and op not in PAIRS and op != "G_UNMERGE_VALUES":
            record["effects"] = effects(unknowns=["unmodeled-multi-result"])
        elif not formatted and self.rounded(record, left, flags, key, extra, ident):
            pass
        elif formatted and op in region_vector.STRUCTURE and any(
                map(region_vector.shape, [*record["defs"], *(r["type"] for r in reads)])):
            # `types` has the integer type of a floating-point register, so `region_vector` cannot see the difference.
            record["effects"] = effects(unknowns=["unmodeled-type"])
        elif formatted and op in region_vector_ops.INTEGER and any(
                map(region_vector.shape, [*record["defs"], *(r["type"] for r in reads)])):
            # The same for region_vector_ops.py, which accepts an instruction with one of these gaps alone.
            record["effects"] = effects(unknowns=["unmodeled-type", "unmodeled-opcode"])
        elif name not in modeled or extra or not left:
            record["effects"] = effects(unknowns=["unmodeled-opcode"])
        elif any(f not in FLAGS or op not in FLAGS[f] for f in flags):
            record["effects"] = effects(unknowns=["unmodeled-flag"])
        elif not all(integer(t) for t in [*record["defs"], *(r["type"] for r in reads)]) or \
                formatted and op != "G_BITCAST":
            record["effects"] = effects(unknowns=["unmodeled-type"])
        elif op in OVERFLOW | CARRY and any(t != "i1" for t in [*record["defs"][1:], *(r["type"] for r in reads[2:])]):
            # AMDGPU register banks can hold a carry in 32 bits. That MIR is valid, but the generic opcode does not
            # say what the high bits are, so this model has no value for it.
            record["effects"] = effects(unknowns=["unmodeled-type"])
        else:
            try:
                check_operands(key, record["defs"], [r["type"] for r in reads])
                if op == "G_BITCAST" and len(set(spelled)) != 2:
                    raise Invalid("bitcast must change the type")
            except Invalid as exc:
                raise Invalid(f"{exc} at {ident}") from exc
            if op in TRAPS:
                record["effects"] = dict(effects(), mayTrap=True)
        if record["effects"] and not record["effects"].get("mayTrap"):
            record["valueIdentity"] = "unique"
            key = " ".join([key, *extra, *(["::", memory] if memory else [])])
        record["opKey"] = key
        return record

    @staticmethod
    def rounded(record, left, flags, key, extra, ident):
        """Mark a fixed-point operation that the deterministic model does not have. Say if it is one."""
        types = [*record["defs"], *(r["type"] for r in record["reads"])]
        if not fixed_point.parse(key) or extra or flags or len(left) != 1 or not all(map(integer, types)):
            return False
        legal = fixed_point.legal(key, int(types[0][1:]))
        if legal and fixed_point.exact(key):
            return False
        try:
            check_operands(key, types[:1], types[1:])
        except Invalid as exc:
            raise Invalid(f"{exc} at {ident}") from exc
        # The rounding direction is a choice of each execution.
        record["effects"] = effects(unknowns=["nondeterministic-value" if legal else "fixed-point-scale"])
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
    found = {}
    analysis.read_dump(text, found)
    for f in found.values():
        for x in (f, *f.get("later", [])):
            if "properties" in x:
                analysis.index_cfg(x)
    return found


def flags_of(function):
    """Read the stage flags of both printed forms."""
    p = function.get("properties")
    if isinstance(p, dict):
        def flag(k):
            v = p.get(k)
            return v if isinstance(v, bool) or v is None else str(v) == "true"
        return dict(isSSA=flag("isSSA"), legalized=flag("legalized"), regBankSelected=flag("regBankSelected"),
                    selected=flag("selected"), failedISel=flag("failedISel"))
    names = set(p or ())
    return dict(isSSA="IsSSA" in names, legalized="Legalized" in names, regBankSelected="RegBankSelected" in names,
                selected="Selected" in names, failedISel="FailedISel" in names)


def build_graph(function, side, raw_digest=None, profile_ref=None, arch=None, machine=None, little=None):
    """`machine` is the result of `pointers`. Without it no pointer has a meaning.

    `little` is the result of `little_endian`. Without it no operation that depends on the byte order has a meaning.
    """
    stage = flags_of(function)
    for k in ("isSSA", "failedISel"):
        if stage[k] is None:
            raise Unsupported("missing field " + k)
    if not stage["isSSA"]:
        raise Unsupported("expected SSA machine code")
    if stage["failedISel"] or stage["selected"]:
        raise Unsupported("unmodeled selection stage")
    doc = region_pointer.lower(Builder(function, side, raw_digest, profile_ref, arch).build(), function, machine)
    return region_vector.lower(doc, little)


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


def pointers(text, name):
    """What the module says about the pointers of the function `name`."""
    machine = embedded_target(text)[0]
    return region_pointer.Machine(architecture(text), machine["layout"], text, name) if machine else None


def build_profile(function, snapshot_text, name, compiler, semantic_profile="gmir-pure-int-v1"):
    """Describe one side. Missing required fields are errors, never defaults.

    The machine is the description that target.describe reads from the module
    text of the pinned LLVM tools. A dump without its IR function, or a module
    that the tools do not accept, has no machine: `target-unknown`, and no
    profile. An IR function without target attributes states that no CPU was
    selected.
    """
    stage = flags_of(function)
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
        representation=dict(kind="gmir", registerBanks="ignored", stage=stage), abi="abstract-physical-copies",
        entry="physical copies at entry", observations="observationRule",
        semantics=dict(profile=HEADER["profile"], llvm=HEADER["llvm"], protocol=HEADER["protocol"]), decoder=na,
        effects="pure", model=na, capabilities=["parse", "execute", "prove-local"],
        gaps=[k + " not set" for k in ("target-cpu", "target-features") if k not in attributes] + problems,
        # The complete machine: the contract compares it, and each difference blocks each function claim.
        provenance=dict(layout=target["layout"], opcodeTable=hashlib.sha256(TABLE.read_bytes()).hexdigest(),
                        machine=dict(triple=target["triple"], datalayout=target["layout"],
                                     moduleFlags=target["moduleFlags"], function=target["functions"][name]["header"])),
        observationRule=dict(version=1, inputs="entry physical copies",
                             outputs="reaching definitions of the registers used by a return, or trailing output copies",
                             terminators=sorted(RETURNS)),
        captureCompiler=compiler, modelPin=HEADER["llvm"]), "TargetProfile/v1")


def graph_of(text, name, side, profile=None):
    """Rebuild one side from raw snapshot text. Strict replay starts here."""
    from region_core.canon import digest
    functions = read_functions(text)
    if name not in functions:
        raise Unsupported("function missing from snapshot: " + name)
    return Graph(build_graph(functions[name], side, hashlib.sha256(text.encode()).hexdigest(),
                             None if profile is None else digest(profile),
                             architecture(text), pointers(text, name), little_endian(text)))
