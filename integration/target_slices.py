"""Decode complete memory and conversion slices into quantified Lean claims."""
import math
import re

from mir import REGISTER, Unsupported
from selection import definitions


def require(condition, message):
    if not condition:
        raise Unsupported(message)


def block(line):
    return re.fullmatch(r"bb\.\d+(?:\.\w+| \(%ir-block\.\d+\))?:", line)


def msa_copy(lines):
    """A vector copy with an independent source pointer and a displaced store."""
    src, dst = lines[1:10], lines[11:]
    regs, out = definitions(src), definitions(dst)
    require(len(regs) == 5 and len(out) == 5 and len(dst) == 9, "MSA copy definitions")
    base, ptr, val, const, addr = regs
    to, start, data, amount, end = out
    offset = re.fullmatch(rf"{const}:gprb\(s32\) = G_CONSTANT i32 (\d{{1,5}})", src[5])
    load = re.search(r" :: \(load \(<16 x s8>\) from %ir\.[\w.]+\)$", src[4])
    store = re.search(r" :: \(volatile store \(<16 x s8>\) into %ir\.[\w.]+\)$", src[7])
    require(offset and int(offset[1]) < 65536 and load and store, "MSA byte copy")
    require(block(src[0]) and src[1:] == ["liveins: $r4, $r5", f"{base}:gprb(p0) = COPY $r4",
            f"{ptr}:gprb(p0) = COPY $r5", f"{val}:fprb(<16 x s8>) = G_LOAD {ptr}(p0)" + load[0],
            src[5], f"{addr}:gprb(p0) = G_PTR_ADD {base}, {const}(s32)",
            f"G_STORE {val}(<16 x s8>), {addr}(p0)" + store[0], "RetRA"], "MSA copy source")
    require(dst == [*src[:2], f"{to}:gpr32 = COPY $r4", f"{start}:gpr32 = COPY $r5",
            f"{data}:msa128b = LD_B {start}, 0" + load[0], f"{amount}:gpr32 = ORi $r0, {offset[1]}",
            f"{end}:gpr32 = ADDu {to}, {amount}", f"ST_B {data}, {end}, 0" + store[0], "RetRA"],
            "MSA copy addresses or data")
    return "msa", f"TargetSlices.msa 1 {int(offset[1])} {int(offset[1])} 0 (by decide) (by decide) (by decide)"


def msa(lines):
    if lines[0] in ("mips msa LE", "mips msa BE") and len(lines) == 20 and lines[10] == "=>":
        return msa_copy(lines)
    require(lines[0] in ("mips msa LE", "mips msa BE") and len(lines) in (16, 18)
            and lines[9] == "=>", "MSA block shape")
    src, dst = lines[1:9], lines[10:]
    regs, out = definitions(src), definitions(dst)
    require(len(regs) == 4 and len(out) in (2, 4), "MSA SSA values")
    base, const, ptr, val = regs
    offset = re.fullmatch(rf"{const}:gprb\(s32\) = G_CONSTANT i32 (-?\d{{1,10}})", src[3])
    ty = re.fullmatch(rf"{val}:fprb\(<\d+ x s(8|16|32|64)>\) = G_LOAD .+", src[5])
    require(offset and ty and -(1 << 31) <= int(offset[1]) < 1 << 31, "MSA offset or type")
    w = int(ty[1])
    vector = f"<{128//w} x s{w}>"
    op = {8:"B", 16:"H", 32:"W", 64:"D"}[w]
    load, store = (f" :: (volatile {k} ({vector}))" for k in ("load", "store"))
    require(all(block(body[0]) for body in (src, dst)), "MSA entry")
    require(src == [src[0], "liveins: $r4", f"{base}:gprb(p0) = COPY $r4", src[3],
                    f"{ptr}:gprb(p0) = G_PTR_ADD {base}, {const}(s32)",
                    f"{val}:fprb({vector}) = G_LOAD {ptr}(p0)" + load,
                    f"G_STORE {val}({vector}), {ptr}(p0)" + store, "RetRA"], "MSA source")
    prefix = [dst[0], "liveins: $r4", f"{out[0]}:gpr32 = COPY $r4"]
    delta = 0
    if len(out) == 4:
        k = re.fullmatch(rf"{out[1]}:gpr32 = (ORi|ADDiu) \$r0, (\d{{1,5}})", dst[3])
        require(k and int(k[2]) < 65536, "MSA base displacement")
        delta = int(k[2])
        if k[1] == "ADDiu" and delta >= 32768:
            delta -= 65536
        prefix.extend([dst[3], f"{out[2]}:gpr32 = ADDu {out[0]}, {out[1]}"])
    addr, value = out[-2:]
    disp = re.search(r", (-?\d{1,6}) ::", dst[-3])
    require(disp, "MSA load displacement")
    ea = f"{addr}, {disp[1]}"
    require(dst == prefix + [f"{value}:msa128{op.lower()} = LD_{op} {ea}" + load,
                             f"ST_{op} {value}, {ea}" + store, "RetRA"], "MSA ordered accesses")
    imm = int(disp[1])
    scale = w // 8
    require(delta + imm == int(offset[1]) and imm % scale == 0 and -512 <= imm // scale < 512,
            "incorrect MSA address or unencodable immediate")
    return "msa", (f"TargetSlices.msa {scale} ({int(offset[1])}) ({delta}) ({imm}) "
                   "(by decide) (by decide) (by decide)")


def memory_operand(text):
    m = re.fullmatch(r"(volatile )?load( seq_cst)? \([si](\d+)\)"
                     r"(?: from (%ir\.[\w.]+|unknown-address)(?: ([+-]) (\d{1,19}))?)?"
                     r"(?:, (basealign|align) (\d{1,10}))?(, !tbaa !\d+)?(, !range !\d+)?", text)
    require(m and 0 < int(m[3]) <= 64, "unmodeled load metadata")
    width = int(m[3])
    offset = int(m[6] or 0) * (-1 if m[5] == "-" else 1)
    align = int(m[8] or (1 << ((width + 7) // 8 - 1).bit_length()))
    require(align.bit_count() == 1 and -(1 << 63) <= offset < 1 << 63, "invalid alignment or offset")
    require(m[7] != "align" or offset % align == 0, "alignment exceeds offset")
    return width, m[4] or "unknown-address", offset, align, m[9], m[10], (m[1], m[2])


def access(body):
    """One load, optionally followed by a store of its low bits and a mask."""
    require(len(body) >= 5 and block(body[0])
            and body[1].startswith("liveins: "), "load block")
    regs, pointers, constants, values = set(), {}, {}, {}
    load = store = result = None
    for index, line in enumerate(body[2:], 2):
        if result:
            require(index == len(body)-1 and line == "RET_ReallyLR implicit " + result[0], "unexpected load consumer")
            continue
        if m := re.fullmatch(rf"(\$[xw]\d+) = COPY ({REGISTER})\([is](\d+)\)", line):
            require(m[2] in values and values[m[2]][0] == int(m[3]), "load result width")
            result = m[1], values[m[2]]
            continue
        if m := re.fullmatch(rf"G_STORE ({REGISTER})\([si](\d+)\), ({REGISTER})\(p0\) :: \(store \([si](\d+)\)\)", line):
            require(not store and m[1] in values and values[m[1]] == (int(m[2]), None, None)
                    and m[3] in pointers, "unmodeled store")
            store = pointers[m[3]], int(m[4])
            continue
        reg = re.fullmatch(rf"({REGISTER}):_\((p0|[is]\d+)\) = (.+)", line)
        require(reg and reg[1] not in regs, "invalid load definition")
        name, ty, rhs = reg.groups()
        regs.add(name)
        if ty == "p0":
            if p := re.fullmatch(r"COPY (\$x\d+)", rhs):
                pointers[name] = p[1], 0
            else:
                p = re.fullmatch(rf"(?:nuw inbounds )?G_PTR_ADD ({REGISTER}), ({REGISTER})\([si]64\)", rhs)
                require(p and p[1] in pointers and constants.get(p[2], (0,))[0] == 64, "load address")
                base, off = pointers[p[1]]
                require(off == 0 and 0 < constants[p[2]][1] < 8, "load displacement")
                pointers[name] = base, constants[p[2]][1]
            continue
        w = int(ty[1:])
        require(0 < w <= 64, "load width")
        if k := re.fullmatch(rf"G_CONSTANT i{w} (\d{{1,20}})", rhs):
            require(int(k[1]) < 1 << w, "constant out of range")
            constants[name] = w, int(k[1])
        elif a := re.fullmatch(rf"G_(ZEXT|SEXT)?LOAD ({REGISTER})\(p0\) :: \((.*)\)", rhs):
            require(not load and a[2] in pointers, "load pointer")
            mem = memory_operand(a[3])
            require(mem[0] <= w, "load too wide")
            load = pointers[a[2]], a[1], w, mem
            values[name] = w, None, None
        elif a := re.fullmatch(rf"G_AND ({REGISTER}), ({REGISTER})", rhs):
            require(values.get(a[1]) == (w, None, None) and constants.get(a[2], (0,))[0] == w, "load mask")
            values[name] = w, constants[a[2]][1], None
        else:
            a = re.fullmatch(rf"G_(ANYEXT|ZEXT) ({REGISTER})(?:\([is](\d+)\))?", rhs)
            require(a and a[2] in values, "load extension")
            src, mask, ext = values[a[2]]
            require(not ext and src < w and int(a[3] or src) == src, "load extension width")
            values[name] = w, mask, a[1]
    require(load and result and (not store or store[1] <= load[3][0]), "missing load or invalid observation")
    return (*load, store, *result)


def narrow(lines):
    require(lines[0] in ("narrow LE", "narrow BE") and lines.count("=>") == 1, "load slice")
    little = lines[0].endswith("LE")
    mid = lines.index("=>")
    (base, off), kind, w, old, store, reg, (out, mask, ext) = access(lines[1:mid])
    (addr, delta), mode, v, new, written, dst, (size, other, final) = access(lines[mid+1:])
    width, origin, offset, align, aa, _, flags = old
    kept, obj, pos, required, tag, ranges, effects = new
    require(lines[2] == lines[mid+2] and lines[mid-1].startswith("RET_") == lines[-1].startswith("RET_"),
            "different live-ins or returns")
    require(base == addr and not off and reg == dst and out == size and store == written
            and (not store or 0 < store[1] <= kept and store[1] % 8 == 0), "load/store boundary")
    require(kept % 8 == 0 and kept <= width and delta == (0 if little else (width+7)//8 - kept//8),
            "incorrect narrowed byte range")
    require(obj == origin and pos == offset + delta and flags == effects and
            (not any(flags) or kept == width) and not ranges and
            (not tag or (width == kept and tag == aa)), "inconsistent access metadata")
    # MIParser initializes the base alignment from the rounded storage
    # size. The effective alignment also depends on the signed MMO offset.
    # A known object's base alignment survives adding the displacement,
    # even if the original effective alignment was smaller.
    limit = math.gcd(align, delta) if origin == "unknown-address" else align
    require(required <= limit, "overstated alignment")
    require(other is None and ((mask == (1 << kept)-1 and w == v and ext == final and mode == "ZEXT")
            or (mask is None and w == width == kept and v == out and ext in ("ZEXT", "ANYEXT") and
                final is None and mode == ("ZEXT" if ext == "ZEXT" else None))), "load result mismatch")
    known = str(origin != "unknown-address").lower()
    return "narrow", (f"And.intro (TargetSlices.narrow {str(little).lower()} {width} {kept} {delta} "
                      "(by decide) (by decide) (by decide)) "
                      f"(TargetSlices.address ({offset}) ({pos}) {delta} {align} {required} {known} "
                      "(by decide) (by decide) (by decide) (by decide))")


def comparison(header, left, right, scope, assumptions):
    text = "\n".join([header, *left, "=>", *right, ""])
    from mir import read_rewrite
    read_rewrite(text)
    return dict(status="SLICE_PENDING", obligation=text,
                boundary=dict(scope=scope, assumptions=assumptions))


def stack_events(lines):
    """Replace adjacent word accesses by a doubleword only at the same frame index.
    Keep block order, branch targets, PHI operands and all other uses verbatim.
    """
    names = re.findall(r"(%\d+):_", "\n".join(lines))
    require(len(set(names)) == len(names), "duplicate stack definition")
    events, frames, four = [], {}, set()
    words = 0
    i = 0
    while i < len(lines):
        line = lines[i]
        i += 1
        if m := re.fullmatch(r"(%\d+):_\(s32\) = G_CONSTANT i32 4", line):
            four.add(m[1])
            continue
        if m := re.fullmatch(r"(%\d+):_\(p0\) = G_FRAME_INDEX (%(?:fixed-)?stack\.\d+)", line):
            frames[m[1]] = m[2]
        read = re.fullmatch(r"(%\d+):_\(s32\) = G_LOAD (%\d+)\(p0\) :: "
                            r"\(invariant load \(s32\) from (%fixed-stack\.\d+), align (8|16)\)", line)
        write = re.fullmatch(r"(%\d+):_\(s32\), (%\d+):_\(s32\) = G_UNMERGE_VALUES (%\d+)\(s64\)", line)
        if not read and not write:
            events.append(line)
            continue
        require(i + 2 < len(lines), "truncated stack access")
        if read:
            lo, ptr, slot, align = read.groups()
        else:
            lo, hi, val = write.groups()
            store = re.fullmatch(rf"G_STORE {lo}\(s32\), (%\d+)\(p0\) :: "
                                 r"\(store \(s32\) into (%stack\.\d+), align 8\)", lines[i])
            require(store, "low stack store")
            ptr, slot = store.groups()
            i += 1
        if k := re.fullmatch(r"(%\d+):_\(s32\) = G_CONSTANT i32 4", lines[i]):
            four.add(k[1])
            i += 1
        require(i + (2 if read else 1) < len(lines) and frames.get(ptr) == slot, "stack object or length")
        addr = re.fullmatch(rf"(%\d+):_\(p0\) = nuw inbounds G_PTR_ADD {ptr}, (%\d+)\(s32\)", lines[i])
        require(addr and addr[2] in four, "stack displacement")
        high = addr[1]
        if read:
            high_load = re.fullmatch(rf"(%\d+):_\(s32\) = G_LOAD {high}\(p0\) :: "
                                     rf"\(invariant load \(s32\) from {re.escape(slot)} \+ 4, basealign {align}\)", lines[i+1])
            require(high_load, "high stack load")
            merged = re.fullmatch(rf"(%\d+):_\(s64\) = G_MERGE_VALUES {lo}\(s32\), {high_load[1]}\(s32\)", lines[i+2])
            require(merged, "stack word order")
            suffix = "" if align == "8" else ", align " + align
            events.append(f"{merged[1]}:_(s64) = G_LOAD {ptr}(p0) :: (invariant load (s64) from {slot}{suffix})")
        else:
            require(lines[i+1] == f"G_STORE {hi}(s32), {high}(p0) :: (store (s32) into {slot} + 4, basealign 8)",
                    "high stack store")
            events.append(f"G_STORE {val}(s64), {ptr}(p0) :: (store (s64) into {slot})")
        words += 1
        i += 3 if read else 2
    # Renumber only surviving SSA definitions, including loop backedges.
    names = re.findall(r"^(%\d+):", "\n".join(events), re.M)
    require(len(names) == len(set(names)), "duplicate SSA definition")
    ids = {name: str(index) for index, name in enumerate(names)}

    def lookup(m):
        require(m[0] in ids, "extra use of split address or word")
        return "%" + ids[m[0]]

    return words, re.sub(r"%\d+\b", lookup, "\n".join(events))


def stack_pair(lines):
    require(lines[0] == "stackpair LE" and lines.count("=>") == 1, "stack comparison")
    mid = lines.index("=>")
    old, a = stack_events(lines[1:mid])
    new, b = stack_events(lines[mid+1:])
    require(old and not new and a == b, "different control flow or stack consumers")
    return "stackpair", "TargetSlices.split 32 (by decide)"


def rvv(lines):
    """Bind scalable types, physical operands, VL, SEW and the conversion chain."""
    require(lines[0] in ("rvvcast 32", "rvvcast 64") and lines.count("=>") == 1, "RVV target")
    mid = lines.index("=>")
    a, b = lines[1:mid], lines[mid+1:]
    require(len(a) == 6 and len(b) in (7, 8, 9) and a[:2] == b[:2]
            and block(a[0]) and a[-1] == b[-1], "RVV block")
    op = re.fullmatch(r"(%\d+):_\(<vscale x (1|2|4|8|16|32|64) x (i8|i16|i32|i64|bf16|f32|f64)>\)"
                      r" = G_(FPTOSI|FPTOUI|FPEXT|FPTRUNC) (%\d+)\(<vscale x \2 x (bf16|f16|f32|f64)>\)", a[3])
    require(op, "RVV source cast")
    result, count, dst, code, arg, src = op.groups()
    lanes, sw, dw = int(count), int(src.lstrip("bfi")), int(dst.lstrip("bfi"))

    def ty(t):
        return f"<vscale x {lanes} x {t}>"

    def group(width):
        bits = width * lanes
        require(8 <= bits <= 512, "RVV group size")
        return "" if bits <= 64 else "m" + str(bits // 64)

    x, y = "$v8" + group(sw), "$v8" + group(dw)
    require(arg != result and a[1] == "liveins: " + x and a[2] == f"{arg}:_({ty(src)}) = COPY {x}"
            and a[4:] == [f"{y} = COPY {result}({ty(dst)})", "PseudoRET implicit " + y], "RVV ABI")
    regs = definitions([line.removeprefix("early-clobber ") for line in b])
    if code in ("FPTOSI", "FPTOUI"):
        require(src != "bf16" and dst.startswith("i") and len(regs) == 3
                and max(sw, dw) <= 2 * min(sw, dw), "RTZ cast shape")
        inp, undef, out = regs
        sew = min(sw, dw)
        bits = lanes * sew
        lmul = "M" + str(bits // 64) if bits >= 64 else "MF" + str(64 // bits)
        mode = "N" if sw > dw else "W" if sw < dw else ""
        signed = code == "FPTOSI"
        opcode = f"PseudoVF{mode}CVT_RTZ_{'X' if signed else 'XU'}_F_{'W' if sw > dw else 'V'}_{lmul}"
        early = "early-clobber " if mode else ""
        require(b[2:-1] == [f"{inp}:vr{group(sw)} = COPY {x}", f"{undef}:vr{group(dw)} = IMPLICIT_DEF",
                f"{early}{out}:vr{group(dw)} = nofpexcept {opcode} {undef}, {inp}, -1 /* vl=VLMAX */, "
                f"{sew.bit_length()-1} /* e{sew} */, 3 /* ta, ma */", f"{y} = COPY {out}"], "RTZ selection")
        return "rvv.rtz", f"TargetSlices.rtz {lanes} {sw} {dw} {str(signed).lower()}"
    require((src, dst, code) in (("bf16","f64","FPEXT"), ("f64","bf16","FPTRUNC"),
            ("bf16","f32","FPEXT"), ("f32","bf16","FPTRUNC")), "RVV bf16 types")
    wide = max(sw, dw) == 64
    require(len(regs) == 4 + wide, "RVV cast definitions")
    inp, vl, mask, *casts = regs
    xt = "i" + lines[0].split()[1]
    body = [f"{inp}:_({ty(src)}) = COPY {x}", f"{vl}:_({xt}) = G_CONSTANT {xt} -1",
            f"{mask}:_({ty('i1')}) = G_VMSET_VL {vl}({xt})"]
    prev = src
    for out, t in zip(casts, ["f32", dst] if wide else [dst]):
        kind = "FPEXTEND" if code == "FPEXT" else "VFNCVT_ROD" if t == "f32" else "FPROUND"
        body.append(f"{out}:_({ty(t)}) = G_{kind}_VL {inp}({ty(prev)}), {mask}({ty('i1')}), {vl}({xt})")
        inp, prev = out, t
    require(b[2:-1] == body + [f"{y} = COPY {inp}({ty(dst)})"], "RVV cast operands, mask or VL")
    active = f"TargetSlices.active {lanes} {sw} {dw}"
    lemma = {"f64": "rod", "f32": "roundSingle", "bf16": "widen"}[src]
    return "rvv.bfloat", f"And.intro ({active}) (TargetSlices.{lemma} {lanes})"


def pointer_projection(left, right):
    """Project only the bits defined by a terminal vector ANYEXT. For a split
    implicit vector use a shared arbitrary value per definition on both sides.
    """
    if min(len(left), len(right)) < 4:
        return
    ext = re.fullmatch(rf"({REGISTER}):_\(<(\d+) x i(\d+)>\) = G_ANYEXT ({REGISTER})\(<\2 x i1>\)", left[-3])
    if ext and int(ext[3]) > 1 and left[-1] == right[-1]:
        result, lanes, width, operand = ext.groups()
        ty, low = f"<{lanes} x i{width}>", f"<{lanes} x i1>"
        copy = re.fullmatch(rf"(\$\w+) = COPY {result}\({re.escape(ty)}\)", left[-2])
        if not copy:
            return
        out = copy[1]
        other = re.fullmatch(rf"{re.escape(out)} = COPY ({REGISTER})\({re.escape(ty)}\)", right[-2])
        if other and "%payload" not in "\n".join(right):
            return ([*left[:-3], f"{out} = COPY {operand}({low})", left[-1]],
                    [*right[:-2], f"%payload:_({low}) = G_TRUNC {other[1]}({ty})",
                     f"{out} = COPY %payload({low})", right[-1]],
                    "comparison bit of each lane, excluding ANYEXT fill bits")
    if not right[1].endswith(" = G_IMPLICIT_DEF") or left[1] != "liveins:" or any("$q0" in line or "%choice" in line for line in left + right):
        return
    pattern = rf"({REGISTER}):_\(<(\d+) x p0>\) = G_IMPLICIT_DEF"
    src, dst = re.fullmatch(pattern, left[2]), re.fullmatch(pattern, right[1])
    if src and dst and int(src[2]) == 2*int(dst[2]):
        ty = f"<{dst[2]} x p0>"
        return ([left[0], f"%choice:_({ty}) = COPY $q0",
                 f"{src[1]}:_(<{src[2]} x p0>) = G_CONCAT_VECTORS %choice({ty}), %choice", *left[3:]],
                [right[0], f"{dst[1]}:_({ty}) = COPY $q0", *right[2:]],
                "shared implicit vector, repeating the target lanes in both source halves")


def after_loads(left, right):
    """An identical prefix of interleaved loads supplies arbitrary shared lanes."""
    end = max((i for i, s in enumerate(left) if "intrinsic(@llvm.aarch64.neon.ld3)" in s), default=-1)
    if end < 1 or left[:end+1] != right[:end+1] or any("$q" in s for s in left + right):
        return
    copies = []
    for line in left[:end+1]:
        if "intrinsic(@llvm.aarch64.neon.ld3)" in line:
            regs = re.findall(r"(%\d+):_\(<2 x p0>\)", line.partition(" = ")[0])
            if len(regs) != 3:
                return
            for reg in regs:
                copies.append(f"{reg}:_(<2 x p0>) = COPY $q{len(copies)}")
    if len(copies) <= 8:
        return ([left[0], *copies, *left[end+1:]], [right[0], *copies, *right[end+1:]])


def inverted_branch(left, right):
    """Check the predicate selecting one successor, keeping both blocks intact."""
    if len(left) != len(right):
        return

    def strip_weight(line):
        if line.startswith("successors: "):
            return re.sub(r"\(0x[\da-fA-F]+\)", "", line)
        return line

    a, b = ([strip_weight(line) for line in body] for body in (left, right))
    diffs = [i for i, (x, y) in enumerate(zip(a, b)) if x != y]
    if len(diffs) != 3 or diffs != list(range(diffs[0], diffs[0]+3)):
        return
    i = diffs[0]
    cmp = re.fullmatch(rf"({REGISTER}):_\(s1\) = G_ICMP intpred\((eq|ne)\), "
                       rf"({REGISTER})\(s(\d{{1,3}})\), ({REGISTER})", a[i])
    if not cmp or not 0 < int(cmp[4]) <= 256:
        return
    reg, pred, _, width, _ = cmp.groups()
    inverse = "ne" if pred == "eq" else "eq"
    if b[i] != a[i].replace(f"({pred})", f"({inverse})"):
        return
    x = re.fullmatch(rf"G_BRCOND {reg}\(s1\), (%bb\.\d+)", a[i+1])
    y = re.fullmatch(r"G_BR (%bb\.\d+)", a[i+2])
    if not x or not y or b[i+1:i+3] != [f"G_BRCOND {reg}(s1), {y[1]}", f"G_BR {x[1]}"]:
        return
    if re.search(re.escape(reg) + r"(?![\w.])", "\n".join(a[:i] + a[i+3:])):
        return
    text = (f"inputs %x:_(i{width}), %y:_(i{width})\n"
            f"%a:_(i1) = G_ICMP intpred({pred}), %x, %y\nret %a\n=>\n"
            f"%b:_(i1) = G_ICMP intpred({inverse}), %x, %y\n"
            "%r:_(i1) = G_XOR %b, i1 1\nret %r\n")
    return dict(status="SLICE_PENDING", obligation=text,
                boundary=dict(scope="per-lane successor predicate with exchanged branch targets",
                              assumptions="identical surrounding instructions, convergence semantics excluded"))
