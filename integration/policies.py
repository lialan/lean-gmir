"""Explicit projections of target policies, debug locations and analysis inputs."""
import math
import re

from mir import REGISTER
from selection import optional


def boolean(x):
    return str(x).lower()


def splat(lines):
    if len(lines) != 2:
        return
    m = re.fullmatch(r"policy splat i([1-9][0-9]{0,3}) (-?[0-9]{1,310}) == (-?[0-9]{1,20})", lines[0])
    if not m:
        return
    width, x, k = map(int, m.groups())
    if width > 1024 or not -(1 << 63) <= k < 1 << 63 or not -(1 << (width-1)) <= x < 1 << width:
        return
    bits = x % (1 << width)
    signed = bits - (1 << width) if bits >> (width-1) else bits
    hit = boolean(signed == k)
    if lines[1] == "=> " + hit:
        return "splat", f"Policies.splat {width} {bits} ({k}) {hit} (by decide) (by decide)"


def stack(lines):
    if len(lines) != 2:
        return
    m = re.fullmatch(r"policy stack ([iv])([1-9][0-9]{0,5}):([0-9]+):([0-9]+) "
                     r"stack ([0-9]+) min ([0-9]+) stride ([0-9]+)", lines[0])
    if not m or any(len(t) > 8 for t in m.groups()[1:]):
        return
    vector = m[1] == "v"
    bits, abi, pref, cap, minimum, stride = map(int, m.groups()[1:])
    if (abi < 8 or pref < abi or any(not n or n & (n-1) for n in (abi, pref, cap, minimum))
            or not stride or not bits):
        return
    pref //= 8
    chosen = max(minimum, min(pref, cap) if vector else pref)
    access = math.gcd(chosen, stride)
    if lines[1] == f"=> align {chosen} access {access}":
        return "stack", f"Policies.stack {boolean(vector)} {pref} {cap} {minimum} {stride} {chosen} {access} (by decide)"


def debug(lines):
    if not 5 <= len(lines) <= 68 or lines[3] != "=>":
        return
    head = re.fullmatch(r"policy debug (LE|BE) piece ([1-9][0-9]{0,3})", lines[0])
    merge = re.fullmatch(rf"({REGISTER}) = G_(MERGE_VALUES|BUILD_VECTOR|CONCAT_VECTORS) (.+)", lines[1])
    dbg = re.fullmatch(rf"DBG_VALUE ({REGISTER}), (![0-9]+), fragment ([0-9]{{1,9}}), ([1-9][0-9]{{0,8}})", lines[2])
    if not head or not merge or not dbg or merge[1] != dbg[1]:
        return
    regs = merge[3].split(", ")
    count, size = len(regs), int(head[2])
    base, length = int(dbg[3]), int(dbg[4])
    if (not 2 <= count <= 64 or any(not re.fullmatch(REGISTER, x) or x == merge[1] for x in regs)
            or length > count*size or (head[1] == "BE" and length < count*size)):
        return
    mirror = head[1] == "BE" and merge[2] == "MERGE_VALUES"
    parts, expected = [], []
    for i, reg in enumerate(regs):
        if i*size >= length:
            break
        off = base + (count-1-i if mirror else i)*size
        n = min(size, length-i*size)
        expected.append(f"DBG_VALUE {reg}, {dbg[2]}, fragment {off}, {n}")
        parts.append((i, off, n))
    if expected == lines[4:]:
        return "salvage", f"Policies.salvage {boolean(mirror)} {count} {size} {base} {length} {parts} (by decide)"


def mips(lines):
    """A closed SSA component. An endpoint can constrain every COPY/hint
    on either side. Reject mixed evidence for non-narrow memory operations."""
    head = re.fullmatch(rf"policy mips (load|store) s(8|16|32|64) ({REGISTER})", lines[0])
    if not head or not 3 <= len(lines) <= 66:
        return
    direction, mem, root = head[1], int(head[2]), head[3]
    width = max(32, mem)
    parent, endpoints = {}, []
    for line in lines[1:-1]:
        hint = re.fullmatch(rf"({REGISTER}) = G_ASSERT_(ZEXT|SEXT|ALIGN) ({REGISTER}), ([1-9][0-9]{{0,8}})", line)
        copy = re.fullmatch(rf"({REGISTER}) = COPY ({REGISTER})", line)
        end = re.fullmatch(rf"(def|use) ({REGISTER}) (fpr|gpr|G_UNMERGE_VALUES)", line)
        if hint:
            n = int(hint[4])
            if (n & (n-1) if hint[2] == "ALIGN" else n >= width):
                return
            dst, src = hint[1], hint[3]
        elif copy:
            dst, src = copy.groups()
        elif end:
            if end[3] == "G_UNMERGE_VALUES" and (width != 64 or end[1] != "use"):
                return
            endpoints.append(end.groups())
            continue
        else:
            return
        if dst in parent:
            return
        parent[dst] = src
    defs = [r for kind, r, _ in endpoints if kind == "def"]
    if len(defs) != int(direction == "store"):
        return
    start = defs[0] if defs else root
    if start in parent:
        return
    visited, paths = set(), []
    for kind, r, bank in endpoints:
        if kind == "def":
            r = root
        depth = 0
        while r in parent:
            if depth >= len(parent):
                return
            visited.add(r)
            r = parent[r]
            depth += 1
        if r != start:
            return
        paths.append((depth, bank == "fpr"))
    if not paths or visited != set(parent) or (mem >= 32 and len({p[1] for p in paths}) != 1):
        return
    fp = mem >= 32 and paths[0][1]
    if lines[-1] == ("=> fpr" if fp else "=> gpr"):
        return "mipsBank", f"Policies.mipsBank {width} {mem} {str(paths).lower()} {boolean(fp)} (by decide)"


def wave(lines):
    """The incoming edge list is complete. Each edge supplies a wave mask."""
    head = re.fullmatch(r"policy wave (32|64)", lines[0])
    if not head or len(lines) < 4 or len(lines) > 66:
        return
    width = head[1]
    origins, loops, edges = {}, {}, {}
    for line in lines[1:-2]:
        m = re.fullmatch(rf"(bb\.[0-9]+) ({REGISTER}):i{width} = (SI_IF|SI_ELSE|IF_BREAK|COPY ({REGISTER}))", line)
        test = re.fullmatch(rf"(bb\.[0-9]+) SI_LOOP ({REGISTER})", line)
        if test:
            if test[1] in loops or test[2] not in origins:
                return
            loops[test[1]] = origins[test[2]]
        elif m and m[2] not in origins and m[1] not in loops:
            if m[4] and m[4] not in origins:
                return
            origins[m[2]] = origins[m[4]] if m[4] else (m[1], m[2], m[3])
        else:
            return
    phi = re.fullmatch(rf"({REGISTER}):i{width} = G_PHI (.+)", lines[-2])
    if not phi or phi[1] in origins or lines[-1] != f"=> uniform {phi[1]}":
        return
    for pair in phi[2].split(", "):
        m = re.fullmatch(rf"({REGISTER}) %(bb\.[0-9]+)", pair)
        if not m or m[2] in edges or m[1] not in origins:
            return
        origin = origins[m[1]]
        if origin[0] != m[2] or (origin[2] == "IF_BREAK" and loops.get(m[2]) != origin):
            return
        edges[m[2]] = {"IF_BREAK": ".loop", "SI_IF": ".savedIf", "SI_ELSE": ".savedElse"}[origin[2]]
    return "maskPhi", f"Policies.maskPhi {width} [{', '.join(edges.values())}] (by decide)"


def volatile(lines):
    head = re.fullmatch(r"policy volatile scalarize <([1-9][0-9]?) x i(8|16|32|64)>", lines[0])
    if not head or lines[1:2] != ["=>"]:
        return
    n, size = int(head[1]), int(head[2]) // 8
    events = [(i*size, size) for i in range(n)]
    if n > 1 and lines[2:] == [f"volatile load {b} at {i}" for i, b in events]:
        return "splitLoad", f"Policies.splitLoad {n} {size} {events} (by decide)"


def shuffle(lines):
    """Check the in-order store, including a witness for a rejected mask."""
    if len(lines) != 2:
        return
    m = re.fullmatch(r"policy st([234]) <([24]) x i32> shufflemask\((.+)\)", lines[0])
    if not m:
        return
    parts, n = list(range(int(m[1]))), int(m[2])
    order = [p*n+i for i in range(n) for p in parts]
    fields = m[3].split(", ")
    if len(fields) != len(order) or any(x != "undef" and x not in map(str, range(len(order))) for x in fields):
        return
    mask = [None if x == "undef" else int(x) for x in fields]
    args = f"{n} {parts} {optional(mask)}"
    for i, (src, dst) in enumerate(zip(mask, order)):
        if src is not None and src != dst:
            if lines[1] == "=> reject":
                return "shuffleMismatch", f"Selection.shuffleMismatch {args} {i} {src} {dst} (by decide)"
            return
    if lines[1] == "=> compatible":
        return "shuffle", f"Selection.shuffle {args} (by decide)"


def match(lines):
    fields = lines[0].split()
    if len(fields) >= 2:
        if fields[1] in ("st2", "st3", "st4"):
            return shuffle(lines)
        check = {"splat": splat, "stack": stack, "debug": debug, "mips": mips,
                 "wave": wave, "volatile": volatile}.get(fields[1])
        if check:
            return check(lines)
