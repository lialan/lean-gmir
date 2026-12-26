"""Checked single-block AMDGPU register bank transitions.

The banks statement carries both original bodies. Replay rematches every
instruction, including all physical copies, stores and the terminator.
The only Lean terms selected here are closed library theorems.
"""
import re

from mir import REGISTER, TYPE
from target import byte_order
from worker import require

HEADER = "banks amdgpu legalize"


class Block:
    """Consume an ordered SSA block. A use must name an earlier definition."""
    def __init__(self, lines):
        require(3 <= len(lines) <= 128 and re.fullmatch(r"bb\.\d+(?: \(%ir-block\.[\w.]+\))?:", lines[0]),
                "expected one basic block")
        self.lines = iter(lines[1:])
        self.seen = set()

    def pop(self):
        line = next(self.lines, None)
        require(line, "missing instruction")
        return line

    def take(self, expected):
        require(self.pop() == expected, "expected " + expected)

    def finish(self, terminator):
        self.take(terminator)
        require(next(self.lines, None) is None, "unexpected instruction after return")

    def defs(self, bank, types, rhs):
        lhs, sep, operation = self.pop().partition(" = ")
        require(sep and operation == rhs, "expected " + rhs)
        names = []
        for item in lhs.split(", "):
            m = re.fullmatch(rf"({REGISTER}):{bank}\({TYPE}\)", item)
            require(m and m[1] not in self.seen, "invalid register bank or duplicate definition")
            self.seen.add(m[1])
            names.append((m[1], m[2]))
        require([ty for _, ty in names] == types, "unexpected result types")
        return [name for name, _ in names]

    def one(self, bank, ty, rhs):
        return self.defs(bank, [ty], rhs)[0]


def ir_name(lines, marker):
    names = {m[1] for line in lines if (m := re.search(marker + r" (%ir\.[a-zA-Z_0-9.]+)(?:,| \+ )", line))}
    require(len(names) == 1, "expected one memory object for " + marker)
    return names.pop()


def kernel(lines, promoted, fp):
    """The common invariant load yields the operand and store address in that order."""
    block = Block(lines)
    live = re.fullmatch(r"liveins: (\$sgpr(\d+)_sgpr(\d+))", block.pop())
    require(live and int(live[3]) == int(live[2]) + 1, "expected a scalar pointer pair")

    def scalar(ty, rhs):
        return block.one("sgpr", ty, rhs)

    base = scalar("p4", "COPY " + live[1])
    off = re.fullmatch(rf"{REGISTER}:sgpr\(i64\) = (G_CONSTANT i64 [0-9]{{1,9}})", lines[3])
    require(off, "invalid argument offset")
    offset = scalar("i64", off[1])
    origin, target = ir_name(lines, "from"), ir_name(lines, "into")
    ptr = scalar("p4", f"nuw nusw inbounds G_PTR_ADD {base}, {offset}(i64)")
    pair = scalar("<2 x i64>", f"G_LOAD {ptr}(p4) :: (dereferenceable invariant load "
                  f"(<2 x i64>) from {origin}, align 4, addrspace 4)")
    value, addr = block.defs("sgpr", ["i64", "i64"], f"G_UNMERGE_VALUES {pair}(<2 x i64>)")
    ty = "f16" if fp else "i16"
    x = scalar(ty, f"G_TRUNC {value}(i64)")
    constant = lines[8].partition(" = ")[2]
    require(re.fullmatch(r"G_FCONSTANT half -?[0-9]\.[0-9]{6}e[+-][0-9]{2}" if fp else
                         r"G_CONSTANT i16 -?[0-9]{1,5}", constant), "invalid narrow constant")
    if not fp:
        require(-32768 <= int(constant.split()[-1]) <= 65535, "invalid i16 value")
    y = scalar(ty, constant)
    if not promoted:
        opcode = "G_FMUL" if fp else "G_ADD"
        result = scalar(ty, f"{opcode} {x}, {y}")
    elif fp:
        a, b = [block.one("vgpr", ty, f"COPY {r}(f16)") for r in (x, y)]
        result = block.one("vgpr", ty, f"G_FMUL {a}, {b}")
        carrier = block.one("vgpr", "i32", f"G_ANYEXT {result}(f16)")
    else:
        a, b = [scalar("i32", f"G_ANYEXT {r}(i16)") for r in (x, y)]
        wide = scalar("i32", f"G_ADD {a}, {b}")
        result = scalar(ty, f"G_TRUNC {wide}(i32)")
    dst = scalar("p1", f"G_INTTOPTR {addr}(i64)")
    if not (promoted and fp):
        carrier = scalar("i32", f"G_ANYEXT {result}({ty})")
        if promoted:
            carrier = block.one("vgpr", "i32", f"COPY {carrier}(i32)")
    block.take(f"G_STORE {carrier}(i32), {dst}(p1) :: (store ({ty}) into {target}, addrspace 1)")
    block.finish("S_ENDPGM 0")
    return live[1], off[1], origin, target, constant


def mask(lines, copied, words):
    block = Block(lines)
    live = block.pop()
    args = live.removeprefix("liveins: ").split(", ")
    require(live.startswith("liveins: ") and len(args) == 2 * words and
            all(re.fullmatch(r"\$sgpr(?:0|[1-9]\d*)", r) for r in args) and len(set(args)) == len(args),
            "expected scalar argument words")

    def scalar(ty, rhs):
        return block.one("sgpr", ty, rhs)

    def argument(ty, regs):
        if words == 1:
            return scalar(ty, "COPY " + regs[0])
        lo, hi = [scalar("i32", "COPY " + r) for r in regs]
        return scalar(ty, f"G_MERGE_VALUES {lo}(i32), {hi}(i32)")

    ty, width = ("p3", "i32") if words == 1 else ("p1", "i64")
    p, bits = argument(ty, args[:words]), argument(width, args[words:])
    masked = scalar(ty, f"G_PTRMASK {p}, {bits}({width})")
    parts = (block.defs("sgpr", ["i32", "i32"], f"G_UNMERGE_VALUES {masked}(p1)")
             if words == 2 else [scalar("i32", f"G_PTRTOINT {masked}(p3)")])
    for j, part in enumerate(parts):
        if copied:
            part = block.one("vgpr", "i32", f"COPY {part}(i32)")
        out = scalar("i32", "G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), " + part + "(i32)")
        block.take(f"$sgpr{j} = COPY {out}(i32)")
    block.finish("SI_RETURN_TO_EPILOG " + ", ".join(f"implicit $sgpr{j}" for j in range(words)))
    return args


def identify(before, after):
    require(before and after and before[:2] == after[:2], "different entry or live-ins")
    if after[-1] == "SI_RETURN":
        banked = any(":vgpr(" in line for line in before)
        if not banked and any(" = G_BUILD_VECTOR " in line and ":_(<7 x " in line for line in before):
            require(freeze_block(before, "vector") == freeze_block(after, "wide"), "different vector element")
            return "scalarFreeze"
        left, right = ("selected", "split") if banked else ("input", "wide")
        require(freeze_block(before, left) == freeze_block(after, right), "different element representation")
        return "splitFreeze" if banked else "widenFreeze"
    if after[-1] == "S_ENDPGM 0":
        require(min(len(before), len(after)) >= 14, "incomplete kernel")
        fp = any(" = G_FMUL " in line for line in before)
        require(kernel(before, False, fp) == kernel(after, True, fp), "different argument pointer")
        return "mulStore" if fp else "addStore"
    words = 2 if any(" = G_UNMERGE_VALUES " in line for line in before) else 1
    require(mask(before, False, words) == mask(after, True, words), "different arguments")
    return f"maskReturn{words}"


def match(lines):
    if lines[:1] != [HEADER] or lines.count("=>") != 1:
        return
    pos = lines.index("=>")
    sides = lines[1:pos], lines[pos+1:]
    for reverse in (False, True):
        try:
            model = identify(*(sides[::-1] if reverse else sides))
        except ValueError:
            continue
        term = {
            "widenFreeze": "BankLegalize.widenFreeze",
            "splitFreeze": "BankLegalize.splitFreeze",
            "scalarFreeze": "BankLegalize.scalarFreeze",
            "maskReturn1": "(fun n => @BankLegalize.maskReturn n 1)",
            "maskReturn2": "(fun n => @BankLegalize.maskReturn n 2)",
            "addStore": "@BankLegalize.addStore",
            "mulStore": "@BankLegalize.mulStore",
        }[model]
        return "bank." + model, term


def check_layout(layout):
    require(layout and byte_order(layout), "expected little-endian AMDGPU")
    specs = {}
    for field in layout.split("-"):
        if field.startswith("ni:"):
            require(all(int(x) not in (0, 1, 3, 4) for x in field.split(":")[1:]), "non-integral pointer")
        if field.startswith("p"):
            m = re.fullmatch(r"p(\d*):(.+)", field)
            require(m, "unsupported pointer flags")
            addr = int(m[1] or 0)
            require(addr not in specs, "duplicate pointer layout")
            specs[addr] = m[2]
    require(all(specs.get(k) == v for k, v in ((0, "64:64"), (1, "64:64"), (3, "32:32"), (4, "64:64"))),
            "unexpected pointer layout")


def transition(before, after, layout):
    check_layout(layout)
    kind = identify(before, after)
    return "\n".join([HEADER, *before, "=>", *after, ""]), boundary(kind)


def boundary(kind):
    req = ["fixed EXEC and common live-ins"]
    if kind in ("widenFreeze", "splitFreeze", "scalarFreeze"):
        req.extend(["integral p1 with one poison bit per 64-bit lane", "valid aligned 64-byte input snapshot",
                    "valid 56-byte destination, defined offsets, no concurrent observers"])
        details = dict(sourceReadBytes=56 if kind == "widenFreeze" else 64, targetReadBytes=64,
                       storedBytes=56, offsets=[0, 16, 32, 48], choices=7,
                       extraReadBytes=8 if kind == "widenFreeze" else 0)
    elif kind.startswith("maskReturn"):
        req.append("nonempty EXEC, integral pointer bits")
        details = dict(returnWords=int(kind[-1]))
    else:
        req.append("same valid invariant kernarg read and ordinary global store")
        if kind == "mulStore":
            req.append("common binary16 operation, FP mode and NaN result policy")
        details = dict(storeBits=16, addressSpace=1)
    return dict(scope="single-wave active-lane returns or ordered store address and payload",
                model=kind, requires=req, **details)


def freeze_block(lines, stage):
    """Validate contiguous 64-bit lanes, shared input snapshot and all stores.

    Pairs of i32 words are always kept together. A pair may only be bitcast
    as a whole, so an input pointer has exactly one poison bit and one choice.
    """
    banked = stage in ("selected", "split")
    split = stage == "split"
    v, s = ("vgpr", "sgpr") if banked else ("_", "_")
    block = Block(lines)
    block.take("liveins: $vgpr0, $vgpr1, $vgpr2, $vgpr3")

    def value(ty, rhs):
        return block.one(v, ty, rhs)

    def pointer(start):
        a, b = [value("i32", f"COPY $vgpr{j}") for j in (start, start + 1)]
        return value("p1", f"G_MERGE_VALUES {a}(i32), {b}(i32)")

    src, dst = pointer(0), pointer(2)
    origin, target = ir_name(lines, "from"), ir_name(lines, "into")
    ty = re.search(r" = G_LOAD " + re.escape(src) + r"\(p1\) :: \(load \(<\d+ x (i64|f64|p1|i32)>\)",
                   lines[8]) if len(lines) > 8 else None
    require(ty, "missing global vector load")
    elem = ty[1]
    if stage == "input":
        require(elem in ("i64", "f64", "p1"), "expected 64-bit lanes")
        vec = f"<7 x {elem}>"
        data = value(vec, f"G_LOAD {src}(p1) :: (load ({vec}) from {origin}, align 64, addrspace 1)")
        frozen = value(vec, f"G_FREEZE {data}")
        block.take(f"G_STORE {frozen}({vec}), {dst}(p1) :: (store ({vec}) into {target}, align 64, addrspace 1)")
        block.finish("SI_RETURN")
        return elem, origin, target
    require(elem in ("i64", "f64", "i32"), "unsupported widened element")
    pair = elem == "i32"
    wide = f"<{16 if pair else 8} x {elem}>"
    part = f"<{4 if pair else 2} x {elem}>"
    lane = "<2 x i32>" if pair else elem

    def address(base, offset):
        if not offset:
            return base
        index = block.one(v if base == src else s, "i64", f"G_CONSTANT i64 {offset}")
        if split and base == dst:
            index = value("i64", f"COPY {index}(i64)")
        return value("p1", f"nuw inbounds G_PTR_ADD {base}, {index}(i64)")

    def memory(offset, last=False):
        align = {0: ", align 64", 16: "", 32: ", align 32", 48: ", align 16" if last else ""}
        return (f" + {offset}" if offset else "") + align[offset] + (", basealign 64" if offset else "")

    if split:
        pieces = []
        for offset in range(0, 64, 16):
            p = address(src, offset)
            pieces.append(value(part, f"G_LOAD {p}(p1) :: (load ({part}) from {origin}{memory(offset)}, addrspace 1)"))
        data = value(wide, "G_CONCAT_VECTORS " + ", ".join(f"{x}({part})" for x in pieces))
    else:
        data = value(wide, f"G_LOAD {src}(p1) :: (load ({wide}) from {origin}, addrspace 1)")
    lanes = block.defs(v, [lane]*8, f"G_UNMERGE_VALUES {data}({wide})")[:7]
    if stage == "vector":
        require(not pair, "expected scalar elements")
        ty = f"<7 x {elem}>"
        vector = value(ty, "G_BUILD_VECTOR " + ", ".join(f"{x}({elem})" for x in lanes))
        result = value(ty, f"G_FREEZE {vector}")
        frozen = block.defs(v, [elem]*7, f"G_UNMERGE_VALUES {result}({ty})")
    elif pair:
        bits = []
        for x in lanes:
            raw = value("i64", f"G_BITCAST {x}({lane})")
            bits.append(value("p1", f"G_INTTOPTR {raw}(i64)") if stage == "wide" else
                        value("i64", f"G_FREEZE {raw}"))
        if stage == "wide":
            bits = [value("p1", f"G_FREEZE {x}") for x in bits]
        frozen = []
        for x in bits:
            raw = value("i64", f"G_PTRTOINT {x}(p1)") if stage == "wide" else x
            frozen.append(value(lane, f"G_BITCAST {raw}(i64)"))
    else:
        frozen = [value(lane, f"G_FREEZE {x}") for x in lanes]
    op = "G_CONCAT_VECTORS" if pair else "G_BUILD_VECTOR"
    groups = [value(part, f"{op} {a}({lane}), {b}({lane})") for a, b in zip(frozen[:6:2], frozen[1:6:2])]
    for j, x in enumerate([*groups, frozen[-1]]):
        offset = j * 16
        p = address(dst, offset)
        chunk = lane if j == 3 else part
        block.take(f"G_STORE {x}({chunk}), {p}(p1) :: (store ({chunk}) into {target}"
                   f"{memory(offset, j == 3)}, addrspace 1)")
    block.finish("SI_RETURN")
    return ("p1" if pair else elem), origin, target
