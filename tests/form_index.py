"""The form of the inventory (docs/phase26/coverage.json) that an instruction has. It reads MIR text and no verdict.

docs/phase27/workloads.py uses it for the scope of real functions, and tests/form_evidence.py for the evidence of each form.
`test_form_evidence.Index` compares it with each probe of tests/form_probes.py, whose form a person wrote down.
"""
import json
from pathlib import Path
import re

INVENTORY = Path(__file__).resolve().parents[1] / "docs/phase26/coverage.json"
FLAGS = "nuw nsw exact disjoint nneg samesign inbounds nusw unpredictable nnan ninf nsz arcp contract afn reassoc nofpexcept frame-setup " \
        "frame-destroy nomerge noconvergent".split()
DEF = re.compile(r"(%[\w.$-]+):([\w.]+)(?:\(((?:[^()]|\([^()]*\))*)\))?")
USE = re.compile(r"(%(?!bb\.|stack\.|fixed-stack\.|const\.|jump-table\.|subreg\.|ir\.)[\w.$-]+)")
CODE = re.compile(rf"(?:(?:{'|'.join(FLAGS)}) )*([A-Z][A-Za-z0-9_]*)")
BRIDGES = {"COPY", "PHI", "IMPLICIT_DEF"}
ENDS = {"S_ENDPGM", "SI_RETURN", "SI_RETURN_TO_EPILOG", "S_SETPC_B64_return", "RET_ReallyLR", "S_BRANCH", "PseudoRET"}


def plain(ty):
    """The type with `i` for an integer of a file that writes `s`."""
    return re.sub(r"\bs(\d+)\b", r"i\1", ty or "")


def instructions(text):
    """Yield (opcode, types of the results, types of the register operands, line) for each instruction of a body."""
    env, lines = {}, []
    for raw in text.splitlines():
        line = raw.split(";")[0].strip() if not raw.strip().startswith(";") else ""
        if not line or re.match(r"(bb\.\d+|successors|liveins)\b.*:|\{\{|\.\.\.$|---$|\w+:( |$)|- ", line):
            continue
        left, equal, right = line.partition(" = ")
        if not equal:
            left, right = "", line
        found = CODE.match(right)
        if not found:
            continue
        for name, _, ty in DEF.findall(left):
            env[name] = plain(ty)
        lines.append((found[1], [plain(t) for _, _, t in DEF.findall(left)], right.split(" :: ")[0][found.end():], line))
    # A PHI reads a register that a later line defines, so the types of the operands come last.
    for op, defs, args, line in lines:
        yield op, defs, [env.get(x, "") for x in USE.findall(args)], line


def size(ty):
    """The bits of an integer or of a vector of integers, or None."""
    found = re.fullmatch(r"(?:<(\d+) x )?i(\d+)>?", ty)
    return found and int(found[1] or 1) * int(found[2])


def register_size(name):
    """The bits of a physical register of AMDGPU or AArch64 without the $, or None if this file does not know it."""
    known = dict(scc=1, vcc=64, exec=64, vcc_lo=32, vcc_hi=32, exec_lo=32, exec_hi=32, m0=32)
    if name in known:
        return known[name]
    if re.fullmatch(r"([vsa]gpr\d+|ttmp\d+)(_([vsa]gpr\d+|ttmp\d+))*", name):
        return 32 * len(name.split("_"))
    found = re.fullmatch(r"([wxbhsdq])\d+", name)
    return found and dict(w=32, x=64, b=8, h=16, s=32, d=64, q=128)[found[1]]


def copy_form(defs, uses, line):
    """The form of a COPY, or None if an operand is no integer, a part of a register or an unknown register."""
    left, _, right = line.partition(" = ")
    # A physical destination has no type, and the operand can write its type instead of a definition.
    types = [t for t in [*defs, *uses, *map(plain, re.findall(r"\(([^()]+)\)", right))] if t]
    if not types or len({*types}) > 1 or size(types[0]) is None or re.search(r"%[\w-]+\.\w", right):
        return None
    physical = [register_size(x) for x in re.findall(r"\$(\w+)", line)]
    if None in physical or len(physical) == 2 or len(physical) == 0 and not (defs and defs[0] and uses and uses[0]):
        return None
    return "BRIDGE.COPY" if not physical or physical[0] == size(types[0]) else "BRIDGE.COPY.class"


def is_vector(ty):
    return ty.startswith("<")


def lane(ty):
    return re.sub(r"<\d+ x (.*)>", r"\1", ty)


def sections(text):
    """The text of each key of the inventory. Such a key has one space before it."""
    starts = [m.start() for m in re.finditer(r'^ "', text, re.M)] + [text.rindex("\n}") + 1]
    return {json.loads(text[a:b].partition(":")[0]): text[a:b].rstrip().removesuffix(",") for a, b in zip(starts, starts[1:])}


def write(doc, path=INVENTORY, like=None):
    """Write the inventory. A section with the same content keeps its text, because more than one stage changes this file."""
    old = sections((like or path).read_text())
    out = []
    for key, value in doc.items():
        kept = old.get(key)
        same = kept is not None and json.loads(f"{{{kept}}}")[key] == value
        out.append(kept if same else json.dumps({key: value}, indent=1, ensure_ascii=False)[2:-2])
    text = "{\n" + ",\n".join(out) + "\n}\n"
    assert json.loads(text) == doc
    path.write_text(text)


class Index:
    def __init__(self, doc=None):
        self.doc = doc or json.loads(INVENTORY.read_text())
        self.forms = {f["id"]: f for f in self.doc["forms"]}
        self.by_opcode = {}
        for f in self.doc["forms"]:
            if f["classification"] in ("mandatory", "preserved", "deferred"):
                for op in f["opcodes"]:
                    self.by_opcode.setdefault(op, []).append(f["id"])

    def form(self, op, defs, uses, line=""):
        """The id of the form, or None if the opcode is neither generic nor a COPY of integers."""
        if op == "COPY":
            return copy_form(defs, uses, line)
        if not op.startswith("G_"):
            return None
        names, types = self.by_opcode.get(op, []), [*defs, *uses]
        scalars = [lane(t) for t in types]
        if any("vscale" in t for t in types):
            return "DEF.SCALABLE"
        if any(re.fullmatch(r"p\d+", t) for t in scalars) and not {"PRES.POINTER", "DEF.MEMORY", "DEF.ATOMIC", "DEF.ADDRESS"} & {*names}:
            return "DEF.ASSERT_ALIGN.ptr" if op == "G_ASSERT_ALIGN" else "DEF.POINTER_TYPED"
        if len(names) == 1:
            return names[0]
        if "DEF.MEMORY" in names:
            return "DEF.MEMORY.ordered" if re.search(r":: \((volatile |.*\b(unordered|monotonic|acquire|release|acq_rel|seq_cst)\b)", line) \
                else "DEF.MEMORY"
        pick = [n for n in names if n.startswith(("V.", "PRES.VECTOR", "PRES.ASSERT_ALIGN.vector", "PRES.IMPLICIT_DEF.vector"))
                == any(map(is_vector, types)) and not n.startswith("DEF.")]
        if op == "G_IMPLICIT_DEF" and any(map(is_vector, types)):    # PRES.IMPLICIT_DEF.vector is the same instruction below a freeze.
            return "DEF.IMPLICIT_DEF.vector"
        if "FIX" in op and any(map(is_vector, types)):
            return "DEF.FIX.vector"
        return self.shape(op, defs, uses, pick)

    @staticmethod
    def shape(op, defs, uses, names):
        def one(suffix):
            found = [n for n in names if n.endswith(suffix)]
            return found[0] if len(found) == 1 else None
        if len(names) <= 1:
            return names[0] if names else None
        if op == "G_BRCOND":
            return "PRES.BRANCH.s1" if uses[:1] == ["i1"] else "S.BRCOND.wide"
        if op == "G_ICMP":
            return "S.ICMP.s1" if defs == ["i1"] else "S.ICMP.wide"
        if op == "G_SELECT":
            condition = uses[0] if uses else ""
            if not any(map(is_vector, defs)):
                return "S.SELECT.s1" if condition == "i1" else "S.SELECT.wide"
            return ("V.SELECT.lane" if is_vector(condition) else "V.SELECT.whole") + ("" if lane(condition) == "i1" else ".wide")
        if op.startswith("G_VECREDUCE"):
            return "V.REDUCE.same" if defs == [lane(uses[0])] else "V.REDUCE.wide"
        if op == "G_UNMERGE_VALUES":
            return "V.UNMERGE" if lane(defs[0]) == lane(uses[0]) else "V.UNMERGE.regroup"
        if any(n.endswith(".wide") for n in names):     # The overflow and the carry operations.
            return one(".wide") if defs[1:] != ["i1"] else next(n for n in names if not n.endswith(".wide"))
        return None

    def scope(self, *texts):
        """The class of the sides of a function: (`in-scope`, the forms) or (the class, the first instructions that decide it).

        Each side has its own registers, so `texts` has one body for each side.

        `in-scope`: each generic instruction has a mandatory or a preserved integer form, and the rest is copies and the end.
        """
        found, outside, unknown = {}, [], []
        for op, defs, uses, line in (x for text in texts for x in instructions(text)):
            if op == "COPY" and (name := self.form(op, defs, uses, line)):
                found[name] = found.get(name, 0) + 1
            if op in BRIDGES or op in ENDS:
                if op == "IMPLICIT_DEF" or any(re.search(r"\bp\d+\b|\bf(16|32|64)\b|bfloat", t) for t in [*defs, *uses]):
                    outside.append("DEF.POINTER_TYPED" if any(re.search(r"\bp\d+\b", t) for t in [*defs, *uses]) else "target")
                continue
            name = self.form(op, defs, uses, line)
            if name is None:
                if op in self.by_opcode:
                    unknown.append(op)
                else:       # A target instruction, or a generic opcode of a target, such as G_AMDGPU_SMED3.
                    outside.append("target:" + op)
                continue
            found[name] = found.get(name, 0) + 1
            kind = self.forms[name]["classification"]
            if kind == "deferred" or name.startswith(("PRES.FP", "PRES.POINTER", "PRES.INTRINSIC", "PRES.VECTOR_COMPRESS")):
                outside.append(name + ":" + op)
        if unknown:
            return "unclassified", sorted(set(unknown)), found
        return ("out-of-scope", sorted(set(outside)), found) if outside else ("in-scope", [], found)


def functions(text):
    """{name: the body} of a MIR file."""
    found = {}
    for part in re.split(r"(?m)^---.*$", text):
        if name := re.search(r"(?m)^name: +['\"]?([^\s'\"]+)", part):
            body = re.search(r"(?ms)^body: +\|\n(.*)", part)
            found[name[1]] = body[1] if body else ""
    return found
