"""Closed selection slices. Validate SSA wiring before instantiating Lean proofs."""
import re

from mir import REGISTER


def definitions(lines):
    names = re.findall(rf"^({REGISTER}):", "\n".join(lines), re.M)
    return names if len(set(names)) == len(names) else []


def merge(src, dst):
    regs = definitions(src)
    if len(regs) != 5 or src[0] != "liveins: $w0, $w1":
        return
    a, b, x, y, out = regs
    if src[1:] != [f"{a}:gpr(i32) = COPY $w0", f"{b}:gpr(i32) = COPY $w1",
                   f"{x}:gpr(i16) = G_TRUNC {a}", f"{y}:gpr(i16) = G_TRUNC {b}",
                   f"{out}:gpr(i32) = G_MERGE_VALUES {x}, {y}",
                   f"$w0 = COPY {out}", "RET_ReallyLR implicit $w0"]:
        return
    if dst == [src[0], f"{a}:gpr32 = COPY $w0", f"{b}:gpr32 = COPY $w1",
               f"{out}:gpr32 = BFMWri {a}, {b}, 16, 15", *src[-2:]]:
        return "merge", "Selection.merge 32 16 16 15 (by decide)"


def widen(expected, regs, value, width, count):
    """Match one shared Q register or one fresh register per extraction."""
    if len(regs) not in (2, 2*count):
        return
    sub = "ssub" if width == 32 else "dsub"
    for pad, wide in zip(regs[::2], regs[1::2]):
        expected.extend([f"{pad}:fpr128 = IMPLICIT_DEF",
                         f"{wide}:fpr128 = INSERT_SUBREG {pad}, {value}, %subreg.{sub}"])
    return [regs[1]] * count if len(regs) == 2 else regs[1::2]


def fpr_unmerge(src, dst):
    """Check the ordered scalar FPR outputs of one G_UNMERGE_VALUES."""
    if len(src) < 3 or not (regs := definitions(dst)):
        return
    shape = re.fullmatch(rf"({REGISTER}):fpr\((?:<([248]) x (i8|i16|i32|f16)>|i(32|64))\) = COPY (\$[sd]0)",
                         src[1])
    if not shape:
        return
    v, phys = shape[1], shape[5]
    width = int(shape[4]) if shape[4] else int(shape[2]) * int(shape[3][1:])
    if width not in (32, 64) or phys != {32: "$s0", 64: "$d0"}[width]:
        return
    # A Q live-in also provides its low D or S subregister.
    if src[0] not in ("liveins: " + phys, "liveins: $q0"):
        return
    lhs, _, rhs = src[2].partition(" = ")
    lane = re.match(rf"{REGISTER}:fpr\((i8|i16|f16)\)", lhs)
    if not lane or rhs != f"G_UNMERGE_VALUES {v}":
        return
    ty = lane[1]
    if (ty == "f16") != (shape[3] == "f16"):
        return
    n = int(ty[1:])
    count = width // n
    names = [arg.partition(":")[0] for arg in lhs.split(", ")]
    if (len(names) != count or len(set([v, *names])) != count+1 or
            not all(re.fullmatch(REGISTER, r) for r in names) or
            lhs != ", ".join(f"{r}:fpr({ty})" for r in names)):
        return
    copy, outputs = regs[0], regs[-count:]
    expected = [src[0], f"{copy}:fpr{width} = COPY {phys}"]
    operands = widen(expected, regs[1:-count], copy, width, count-1)
    if not operands:
        return
    low = "b" if n == 8 else "h"
    expected.append(f"{outputs[0]}:fpr{n} = COPY {operands[0]}.{low}sub")
    for i, operand in enumerate(operands, 1):
        expected.append(f"{outputs[i]}:fpr{n} = DUPi{n} {operand}, {i}")
    if len(src) > 3:
        physregs = [f"${low}{i}" for i in range(count)]
        ret = "RET_ReallyLR " + ", ".join("implicit " + p for p in physregs)
        if src[3:] != [f"{p} = COPY {r}" for p, r in zip(physregs, names)] + [ret]:
            return
        expected.extend(f"{p} = COPY {r}" for p, r in zip(physregs, outputs))
        expected.append(ret)
    if dst == expected:
        return "fprUnmerge", f"Selection.unmergeLanes {width} {n} {count} {list(range(count))} (by decide)"


def unmerge(src, dst):
    """Match all returned lanes, including ANYEXT users and subregister padding."""
    if len(src) < 6 or not (regs := definitions(dst)):
        return
    bitcast = src[0] == "liveins: $w0"
    start = 2 if bitcast else 1
    shape = re.fullmatch(rf"({REGISTER}):fpr\((?:<(\d+) x i(8|16|32|64)>|i128)\) = (.+)", src[start])
    if not shape or (shape[2] and not re.fullmatch("[1-9][0-9]?", shape[2])):
        return
    v, width = shape[1], int(shape[2]) * int(shape[3]) if shape[2] else 128
    if width not in (32, 64, 128):
        return
    expected = [src[0]]
    if bitcast:
        if width != 32 or src[1] != f"{regs[0]}:gpr(i32) = COPY $w0" or shape[4] != f"G_BITCAST {regs[0]}":
            return
        expected.extend([f"{regs[0]}:gpr32all = COPY $w0", f"{v}:fpr32 = COPY {regs[0]}"])
    else:
        phys = {32: "$s0", 64: "$d0", 128: "$q0"}[width]
        if src[0] != f"liveins: {phys}" or shape[4] != f"COPY {phys}":
            return
        expected.append(f"{v}:fpr{width} = COPY {phys}")
    lhs, _, rhs = src[start+1].partition(" = ")
    lane = re.match(rf"{REGISTER}:gpr\(i(8|16|32|64)\)", lhs)
    if not lane or rhs != f"G_UNMERGE_VALUES {v}":
        return
    n = int(lane[1])
    count, out = width // n, max(n, 32)
    names = [item.partition(":")[0] for item in lhs.split(", ")]
    if count < 2 or len(names) != count or any(not re.fullmatch(REGISTER, r) for r in names):
        return
    if lhs != ", ".join(f"{r}:gpr(i{n})" for r in names):
        return
    operands = [v] * count
    if width < 128:
        results = count * (2 if n < 32 else 1)
        operands = widen(expected, regs[start:-results], v, width, count)
        if not operands:
            return
    expected.extend(f"{r}:gpr{out} = UMOVvi{n} {operands[i]}, {i}" for i, r in enumerate(names))
    tail = []
    if n < 32:
        results = regs[-count:]
        if len(results) != count:
            return
        for r, val in zip(results, names):
            tail.append(f"{r}:gpr(i32) = G_ANYEXT {val}")
            expected.append(f"{r}:gpr32all = COPY {val}")
        names = results
    phys = [("$x" if n == 64 else "$w") + str(i) for i in range(count)]
    copies = [f"{p} = COPY {r}" for p, r in zip(phys, names)]
    copies.append("RET_ReallyLR " + ", ".join("implicit " + p for p in phys))
    if src[start+2:] == tail + copies and dst == expected + copies:
        return "unmerge", f"Selection.unmerge {width} {n} {count} {list(range(count))} (by decide)"


# Source name, selected opcode, input type, output width, arity, immediate bounds.
NEON = {name: (name.upper() + f"v1i{w}", f"i{w}", w, arity, None)
        for w, arity, names in [
            (32, 1, "sqabs sqneg"), (32, 3, "sqrdmlah sqrdmlsh"),
            (32, 2, "suqadd usqadd sqdmulh sqrdmulh sqshl uqshl sqrshl uqrshl"),
            (64, 2, "sshl ushl srshl urshl")] for name in names.split()}
NEON["sqdmulls.scalar"] = ("SQDMULLi32", "i32", 64, 2, None)
for name in ("sqxtn", "uqxtn", "sqxtun"):
    NEON["scalar." + name] = (name.upper() + "v1i32", "i64", 32, 1, None)
for name in ("sqshrn", "sqshrun", "uqshrn", "sqrshrn", "sqrshrun", "uqrshrn"):
    NEON[name] = (name.upper() + "s", "i64", 32, 1, range(1, 33))
for name in ("saddv", "uaddv", "sminv", "uminv", "smaxv", "umaxv"):
    opcode = "ADDV" if name.endswith("addv") else name.upper()
    NEON[name] = (opcode + "v4i32v", "<4 x i32>", 32, 1, None)
for name, w in (("facge", 64), ("facgt", 32)):
    NEON[name] = ("nofpexcept " + name.upper() + str(w), f"f{w}", w, 2, None)
NEON.update(G_SLI=("SLId", "i64", 64, 2, range(64)), G_SRI=("SRId", "i64", 64, 2, range(1, 65)),
            G_SQSHLU_I=("SQSHLUs", "i32", 32, 1, range(32)))
for sign in ("S", "U"):
    NEON[f"G_{sign}ADDLP"] = (sign + "ADDLPv2i32_v1i64", "<2 x i32>", 64, 1, None)


def neon_operation(name, imm):
    """Only validated immediates and closed operation names enter Lean."""
    signed = str(name.startswith("s")).lower()
    rounded = str("rsh" in name).lower()
    if name in ("G_SLI", "G_SRI"):
        return f"Selection.shiftInsert {str(name == 'G_SLI').lower()} {imm[0]} (x 0) (x 1)"
    if name == "G_SQSHLU_I":
        return f"sat 32 false ((x 0).toInt * 2^{imm[0]})"
    if name in ("G_SADDLP", "G_UADDLP"):
        return f"Selection.pairAdd {str(name == 'G_SADDLP').lower()} (x 0)"
    if name.endswith(("addv", "minv", "maxv")):
        fn = {"addv": "(· + ·)", "minv": "min", "maxv": "max"}[name[1:]]
        return f"Selection.reduce {signed} {fn} (x 0)"
    if name.endswith("shl"):
        return f"Selection.variableShift {signed} {str('q' in name).lower()} {rounded} (x 0) (x 1)"
    if name.startswith("scalar.") or name.endswith(("shrn", "shrun")):
        source = str(name.removeprefix("scalar.").startswith("s")).lower()
        result = str(source == "true" and not name.endswith("un")).lower()
        return f"Selection.narrow {source} {result} {rounded} {imm[0] if imm else 0} (x 0)"
    return {
        "sqabs": "sat 32 true (Int.natAbs (x 0).toInt)",
        "sqneg": "sat 32 true (-(x 0).toInt)",
        "suqadd": "sat 32 true ((x 0).toInt + (x 1).toNat)",
        "usqadd": "sat 32 false ((x 0).toNat + (x 1).toInt)",
        "sqdmulls.scalar": "sat 64 true (2 * (x 0).toInt * (x 1).toInt)",
        "sqdmulh": "Selection.mulHigh false false 0 (x 0) (x 1)",
        "sqrdmulh": "Selection.mulHigh false true 0 (x 0) (x 1)",
        "sqrdmlah": "Selection.mulHigh false true (x 0) (x 1) (x 2)",
        "sqrdmlsh": "Selection.mulHigh true true (x 0) (x 1) (x 2)",
    }[name]


def transfer(src, dst):
    if len(src) not in (5, 6, 7) or not (regs := definitions(dst)):
        return
    m = re.fullmatch(rf"({REGISTER}):(gpr|fpr)\(i(32|64)\) = (?:G_INTRINSIC "
                     r"intrinsic\(@llvm\.aarch64\.neon\.([a-z.]+)\), |(G_\w+) )(.+)", src[-3])
    if not m or (name := m[4] or m[5]) not in NEON:
        return
    op, ty, output, arity, bounds = NEON[name]
    if len(src) != arity+4 or int(m[3]) != output:
        return
    width = {"<2 x i32>": 64, "<4 x i32>": 128, "i32": 32, "i64": 64, "f32": 32, "f64": 64}[ty]
    args = m[6].split(", ")
    imm = []
    if bounds is not None:
        if args[-1] not in map(str, bounds):
            return
        imm.append(args.pop())
    if len(args) != arity or len(set(args + [m[1]])) != arity+1:
        return
    live, inputs, moves, operands = [], [], [], []
    for i, arg in enumerate(args):
        gp = src[1+i].startswith(arg + ":gpr")
        if gp and not ty.startswith("i"):
            return
        phys = ("$" + ({32: "w", 64: "x"} if gp else {32: "s", 64: "d", 128: "q"})[width] + str(i))
        bank = "gpr" if gp else "fpr"
        if src[1+i] != f"{arg}:{bank}({ty}) = COPY {phys}":
            return
        live.append(phys)
        inputs.append(f"{arg}:{bank}{width}{'all' if gp else ''} = COPY {phys}")
        if gp:
            if arity + len(moves) >= len(regs):
                return
            tmp = regs[arity + len(moves)]
            moves.append(f"{tmp}:fpr{width} = COPY {arg}")
            arg = tmp
        operands.append(arg)
    if src[0] != "liveins: " + ", ".join(live):
        return
    pos = arity + len(moves)
    if pos >= len(regs):
        return
    result = regs[pos]
    suffix = ", implicit $fpcr" if ty.startswith("f") else ""
    body = [f"{result}:fpr{output} = {op} " + ", ".join(operands + imm) + suffix]
    if width == 128:
        if pos+3 >= len(regs):
            return
        pad, sub, low = regs[pos+1:pos+4]
        body.extend([f"{pad}:fpr128 = IMPLICIT_DEF", f"{sub}:fpr128 = INSERT_SUBREG {pad}, {result}, %subreg.ssub",
                     f"{low}:fpr32 = COPY {sub}.ssub"])
        result = low
    if m[2] == "gpr":
        body.append(f"{m[1]}:gpr{output}all = COPY {result}")
        out = "$w0" if output == 32 else "$x0"
    elif result == m[1]:
        out = "$s0" if output == 32 else "$d0"
    else:
        return
    tail = [f"{out} = COPY {m[1]}", f"RET_ReallyLR implicit {out}"]
    if src[-2:] == tail and dst == [src[0], *inputs, *moves, *body, *tail]:
        term = f"Selection.bankTransfer {width} {output} {arity}"
        if ty.startswith("f"):
            return "bankTransfer", term
        return "neonInteger", f"{term} (fun x => {neon_operation(name, imm)})"


def selected(lines, normalize):
    if lines[:2] != ["banks aarch64", "bb.0:"] or lines.count("=>") != 1:
        return
    mid = lines.index("=>")
    if mid < 4 or lines[mid+1:mid+2] != ["bb.0:"]:
        return
    src, dst = normalize(lines[2:mid]), lines[mid+2:]
    return merge(src, dst) or unmerge(src, dst) or fpr_unmerge(src, dst) or transfer(src, dst)


def optional(values):
    return "[" + ", ".join("none" if x is None else f"some {x}" for x in values) + "]"


def build_bytes(lines):
    """Project a v16i8 constant pool or undef base and its PINSRB chain."""
    if not 5 <= len(lines) <= 20 or lines[0] != "select x86 sse4.1 v16i8" or lines[2] != "=>":
        return
    if not lines[1].startswith("G_BUILD_VECTOR ") or not lines[3].startswith("base "):
        return
    source = lines[1][15:].split(", ")
    base = lines[3][5:].split(", ") if lines[3] != "base undef" else ["undef"] * 16
    if len(source) != 16 or len(base) != 16:
        return
    ids = {}
    for value in source + base:
        if value == "undef" or re.fullmatch(REGISTER, value) or (
                re.fullmatch(r"[0-9]{1,3}", value) and int(value) < 256):
            ids.setdefault(value, len(ids))
        else:
            return
    ids["undef"] = None
    if any(x.startswith("%") for x in base):
        return
    writes = []
    for line in lines[4:]:
        ins = re.fullmatch(r"(?:G_PINSR|PINSRB) anyext (\S+), ([0-9]|1[0-5])", line)
        if not ins or ins[1] not in source or ins[1] == "undef":
            return
        idx = int(ins[2])
        writes.append((idx, ids[ins[1]]))
        if source[idx] != ins[1]:
            return
    actual = list(base)
    for idx, _ in writes:
        actual[idx] = source[idx]
    if any(x != "undef" and x != y for x, y in zip(source, actual)):
        return
    a, b = (optional(map(ids.get, xs)) for xs in (source, base))
    return "buildBytes", f"Selection.buildBytes {a} {b} {writes} (by decide)"
