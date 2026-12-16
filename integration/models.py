"""Closed instruction patterns with quantified semantics outside scalar Rule."""
import re

from mir import DIVFIX, INTRINSIC, REGISTER, literal


def graph(obj, side, output):
    """Keep typed operands, result slots and flags, independent of SSA names."""
    refs = {name: i for i, (name, _) in enumerate(obj["inputs"])}

    def operand(a):
        return refs[a] if isinstance(a, str) else tuple(a)

    for name, op, widths, args in obj[side]:
        operands = tuple(map(operand, args))
        for i, w in enumerate(widths):
            result = w if len(widths) == 1 else (tuple(widths), i)
            refs[name if not i else f"{name}.{i}"] = (op, result, *operands)
    return operand(output)


def lit(w, n):
    return tuple(literal(f"i{w} {n}"))


def rotate(src, dst):
    for w in (8, 16):
        rep = 0
        for k in range(w, 17, 8):
            rep = ("G_OR", 32, ("G_AND", 32, rep, lit(32, 2**k-1)),
                   ("G_SHL", 32, rep, lit(64, k)))
        for left in (False, True):
            narrow = ("G_ROTL" if left else "G_ROTR", w,
                      ("G_TRUNC", w, 0), ("G_TRUNC", w, 1))
            a = ("G_SUB", 32, lit(32, 0), 1) if left else 1
            wide = ("G_ROTR", 32, rep, ("G_ANYEXT", 64, a))
            if src == ("G_ANYEXT", 32, narrow) and dst == wide:
                return "widenRotate", f"widenRotate {w} (by decide) {str(left).lower()}"
            if src == narrow and dst == ("G_TRUNC", w, wide):
                return "truncateRotate", f"truncateRotate {w} (by decide) {str(left).lower()}"


def scalable(widths, src, dst):
    ty, w, *extra = widths
    factor, _ = ty
    if src[:4] != ("G_INSERT_VECTOR_ELT", ty, 0, 1) or len(src) != 5:
        return
    idx = src[4]
    if extra:
        if extra not in ([32], [64]) or idx != 2:
            return
    elif not isinstance(idx, tuple) or idx[:2] not in (("lit", 32), ("lit", 64)):
        return
    if src == dst:
        return "insertSelf", "@Legalizer.insertSelf"
    if w == 1:
        byte = (factor, 8)
        insert = ("G_INSERT_VECTOR_ELT", byte, ("G_ZEXT", byte, 0), ("G_ANYEXT", 8, 1), idx)
        mask = ("G_AND", byte, insert, ("G_SPLAT_VECTOR", byte, lit(8, 1)))
        if dst == ("G_ICMP:ne", ty, mask, ("G_SPLAT_VECTOR", byte, lit(8, 0))):
            return "insertMask", "@Legalizer.insertMask"
    if w == 64 and extra != [64] and (extra or idx[1] == 32):
        twice = f"vscale x {2*int(factor.split()[-1])}"
        word = (twice, 32)
        vec = ("G_BITCAST", word, 0)
        mask = ("G_SPLAT_VECTOR", (twice, 1), lit(1, 1))
        lo, hi = [("G_UNMERGE_VALUES", ((32, 32), i), 1) for i in (0, 1)]
        first = ("G_VSLIDE1DOWN_VL", word, vec, vec, lo, mask, lit(32, 2))
        second = ("G_VSLIDE1DOWN_VL", word, first, first, hi, mask, lit(32, 2))
        tmp = ("G_BITCAST", ty, second)
        if idx == lit(32, 0) and dst == tmp:
            return "slideZero", "Legalizer.slideZero"
        vl = ("G_ADD", 32, idx, lit(32, 1))
        ones = ("G_SPLAT_VECTOR", (factor, 1), lit(1, 1))
        if dst == ("G_VSLIDEUP_VL", ty, 0, tmp, idx, ones, vl):
            return "slideInsert", "@Legalizer.slideRV32"


def fixed_division(w, src, dst):
    if (not isinstance(src, tuple) or len(src) != 5 or src[0] not in DIVFIX
            or src[1:4] != (w, 0, 1) or not isinstance(src[4], tuple)
            or src[4][:2] != ("lit", 32)):
        return
    signed = src[0].startswith("G_S")
    sat = src[0].endswith("SAT")
    scale = int(src[4][2], 16)
    trunc = ("G_TRUNC_SSAT_S" if signed else "G_TRUNC_USAT_U") if sat else "G_TRUNC"
    if (not isinstance(dst, tuple) or len(dst) != 3 or dst[:2] != (trunc, w)
            or not isinstance(dst[2], tuple)):
        return
    wide = dst[2][1]
    if (not isinstance(wide, int) or not w < wide <= 256 or scale + signed > w
            or w + scale + signed > wide):
        return
    ext = "G_SEXT" if signed else "G_ZEXT"
    a, b = (ext, wide, 0), (ext, wide, 1)
    if scale:
        a = ("G_SHL", wide, a, lit(wide, scale))
    q = ("G_SDIV" if signed else "G_UDIV", wide, a, b)
    for expanded in ([False, True] if signed else [False]):
        result = q
        if signed:
            rem = (("G_SUB", wide, a, ("G_MUL", wide, q, b)) if expanded
                   else ("G_SREM", wide, a, b))
            inexact = ("G_ICMP:ne", 1, rem, lit(wide, 0))
            negative = ("G_ICMP:slt", 1, ("G_XOR", wide, rem, b), lit(wide, 0))
            result = ("G_SELECT", wide, ("G_AND", 1, inexact, negative),
                      ("G_SUB", wide, q, lit(wide, 1)), q)
        if dst[2] == result:
            flags = " ".join(str(x).lower() for x in (signed, sat, expanded))
            return "fixedDivision", f"FixedDivision.lowerWide {w} {wide} {scale} {flags} (by decide)"


def bfloat(obj, widths, src, dst):
    guard = obj["guard"]
    if widths == [32] and guard == ["true"]:
        for signed in (False, True):
            op = "G_SITOFP" if signed else "G_UITOFP"
            low = ("G_AND", 32, 0, lit(32, 255))
            sticky = ("G_ADD", 32, low, lit(32, 255))
            odd = ("G_AND", 32, ("G_OR", 32, 0, sticky), lit(32, -256))
            mag = ("G_ADD", 32, 0, lit(32, 1 << 24)) if signed else 0
            wide = ("G_ICMP:ugt", 1, mag, lit(32, (1 << (25 if signed else 24)) - 1))
            value = ("G_SELECT", 32, wide, odd, 0)
            if src == (op, "bf16", 0) and dst == ("G_FPTRUNC", "bf16", (op, 32, value)):
                return "roundToOdd32", f"BFloat.roundToOdd32 {str(signed).lower()}"
    if widths != ["bf16", "bf16"] or guard != ["quietpayload", *(x for x, _ in obj["inputs"])]:
        return
    for op in ("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV"):
        z = (op, 32, ("G_FPEXT", 32, 0), ("G_FPEXT", 32, 1))
        bits = ("G_BITCAST", 32, z)
        low = ("G_AND", 32, ("G_LSHR", 32, bits, lit(32, 16)), lit(32, 1))
        total = ("G_ADD", 32, ("G_ADD", 32, bits, lit(32, 32767)), low)
        top = ("G_TRUNC", 16, ("G_LSHR", 32, total, lit(32, 16)))
        if src == ("G_FPTRUNC", "bf16", z) and dst == ("G_BITCAST", "bf16", top):
            return "quietPayload", "BFloat.arithmeticBits"


def wave_exit(lines):
    """Match a single if.break recurrence, with a fresh predicate per step."""
    if len(lines) < 14 or len(lines) > 64 or not lines[-1].startswith("=> uniform "):
        return
    declaration = re.fullmatch(rf"wave (32|64) breaks ({REGISTER})", lines[0])
    if not declaration:
        return
    w, cond = declaration.groups()
    ty = f"i{w}"
    zero = re.fullmatch(rf"({REGISTER}):_\({ty}\) = G_CONSTANT {ty} 0", lines[2])
    blocks = [line[:-1] for line in lines if re.fullmatch(r"bb\.(?:0|[1-9][0-9]*):", line)]
    if not zero or len(blocks) != 3 or len(set(blocks)) != 3:
        return
    entry, header, exit_block = blocks
    if (lines[1] != entry + ":" or lines[3] != header + ":" or
            lines[4] not in (f"successors: %{exit_block}, %{header}",
                             f"successors: %{header}, %{exit_block}")):
        return
    incoming = rf"({REGISTER})\({ty}\), %(bb\.[0-9]+)"
    phi = re.fullmatch(rf"({REGISTER}):_\({ty}\) = G_PHI {incoming}, {incoming}", lines[5])
    if not phi:
        return
    edges = {phi[3]: phi[2], phi[5]: phi[4]}
    if edges.get(entry) != zero[1] or header not in edges:
        return
    acc = phi[1]
    step, sep, rhs = lines[6].partition(":")
    if not sep or not re.fullmatch(REGISTER, step) or rhs != (
            f"sreg_{w}_xexec({ty}) = G_INTRINSIC intrinsic(@llvm.amdgcn.if.break), "
            f"{cond}(i1), {acc}({ty})"):
        return
    defs = [cond, zero[1], acc, step]
    i = 7
    while copy := re.fullmatch(rf"({REGISTER}):_\({ty}\) = COPY ({REGISTER})\({ty}\)", lines[i]):
        if copy[2] not in defs[3:]:
            return
        defs.append(copy[1])
        i += 1
    loop = re.fullmatch(rf"SI_LOOP ({REGISTER})\({ty}\), %{re.escape(header)}, implicit-def \$exec, "
                        r"implicit-def \$scc, implicit \$exec", lines[i])
    if not loop or loop[1] not in defs[3:] or edges[header] not in defs[3:]:
        return
    if lines[i+1:i+3] != [f"G_BR %{exit_block}", exit_block + ":"]:
        return
    if len(lines) != i+7:
        return
    out = re.fullmatch(rf"({REGISTER}):_\({ty}\) = G_PHI ({REGISTER})\({ty}\), "
                       rf"%{re.escape(header)}", lines[i+3])
    if not out or out[2] not in defs[3:] or len(set(defs + [out[1]])) != len(defs)+1:
        return
    if lines[i+4:] == [f"G_INTRINSIC_W_SIDE_EFFECTS intrinsic(@llvm.amdgcn.end.cf), {out[1]}({ty})",
                       "S_ENDPGM 0", f"=> uniform {out[1]}"]:
        return "waveExit", f"Legalizer.waveExit {w}"


def stack_capture(lines):
    """Observe a saved pointer and the restored SP across one arbitrary write."""
    shift = {"stack flat": 0, "stack wave32": 5, "stack wave64": 6}.get(lines[0])
    if shift is None or len(lines) != (5 if shift == 0 else 6):
        return
    copy = re.fullmatch(rf"({REGISTER}):_\(p5\) = COPY \$sp", lines[1])
    if not copy or copy[1] == "%after":
        return
    saved = copy[1]
    if shift:
        addr = re.fullmatch(rf"({REGISTER}):_\(p5\) = G_AMDGPU_WAVE_ADDRESS ({REGISTER})", lines[2])
        if not addr or addr[2] != saved or addr[1] in (saved, "%after"):
            return
        saved = addr[1]
    if lines[-3:] == ["$sp = COPY %after", f"$sp = COPY {copy[1]}", f"=> restore {saved}"]:
        return "stackCapture", f"AMDGPU.stackCapture {shift}"


PACKED = {INTRINSIC + "cvt.pk." + fmt + ".f32" for fmt in ("fp8", "bf8")}


def packed(src, dst):
    # The same conversion bytes occur on both sides. Word selection controls
    # which half of the old destination survives.
    for high, mask in ((False, 0xffff0000), (True, 0xffff)):
        for ones in (False, True):
            outer, inner = ("G_OR", "G_AND") if ones else ("G_AND", "G_OR")
            changed = (inner, 32, 2, lit(32, mask ^ 0xffffffff if ones else mask))
            for op in PACKED:
                for sel in ((1, -1) if high else (0,)):
                    value = (op, 32, 0, 1, lit(32, -1 if ones else 0), lit(32, sel))
                    if src == (outer, 32, changed, value) and dst == (outer, 32, 2, value):
                        return "packedMask", f"AMDGPU.packedMask {str(high).lower()} {str(ones).lower()}"


def match(obj):
    if "stack" in obj:
        return stack_capture(obj["stack"])
    if "wave" in obj:
        return wave_exit(obj["wave"])
    if obj["pointers"] or obj["pointer_outputs"] or len(obj["outputs"]) != 1:
        return
    ops = {op for key in ("source", "target") for _, op, _, _ in obj[key]}
    bf = any(w == "bf16" for key in ("source", "target") for _, _, ws, _ in obj[key] for w in ws)
    if not bf and not ops.intersection(DIVFIX | PACKED | {
            "G_INSERT_VECTOR_ELT", "G_ANYEXT", "G_AMDGPU_FMED3"}):
        return
    widths = [w for _, w in obj["inputs"]]
    a, b = obj["outputs"][0]
    src, dst = graph(obj, "source", a), graph(obj, "target", b)
    if bf:
        return bfloat(obj, widths, src, dst)
    if obj["guard"] != ["true"]:
        return
    if widths == [32, 32, 32]:
        return packed(src, dst)
    if widths == [32]:
        lo, hi = lit(32, 0x40000000), lit(32, 0x40800000)
        if (src == ("G_FMAXNUM", 32, ("nnan G_FMINNUM", 32, 0, hi), lo)
                and dst == ("G_AMDGPU_FMED3", 32, 0, lo, hi)):
            return "med3Nnan", "AMDGPU.med3Nnan"
    if ops & DIVFIX and len(widths) == 2 and widths[0] == widths[1] and isinstance(widths[0], int):
        return fixed_division(widths[0], src, dst)
    if widths == [32, 32]:
        return rotate(src, dst)
    if (2 <= len(widths) <= 3 and isinstance(widths[0], tuple)
            and isinstance(widths[0][0], str) and widths[0][1] == widths[1]
            and isinstance(src, tuple)):
        return scalable(widths, src, dst)
