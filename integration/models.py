"""Closed instruction patterns with quantified semantics outside scalar Rule."""
import re
import bank_legalize
import policies
import selection
import target_slices

from mir import AARCH64, DIVFIX, INTRINSIC, REGISTER, TYPE, Unsupported, literal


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
        # llc uses VMSET at the same VL as its consumer. Only active bits
        # matter. The nonzero path discards the temporary tail on slide-up.
        active = ("G_VMSET_VL", (twice, 1), lit(32, 2))
        keep = idx == lit(32, 0)
        tail = ("G_IMPLICIT_DEF", word)
        first = ("G_VSLIDE1DOWN_VL", word, vec if keep else tail, vec, lo, active, lit(32, 2))
        second = ("G_VSLIDE1DOWN_VL", word, first if keep else tail, first, hi, active, lit(32, 2))
        tmp = ("G_BITCAST", ty, second)
        if keep and dst == tmp:
            return "slideZero", "Legalizer.slideZero"
        if not extra:
            vl = lit(32, (int(idx[2], 16) + 1) % 2**32)
        active = ("G_VMSET_VL", (factor, 1), vl)
        if dst == ("G_VSLIDEUP_VL", ty, 0, tmp, idx, active, vl, lit(32, 2)):
            return "slideInsert", "@Legalizer.slideRV32"


def vector_division(obj, ty):
    # Expand unmerges and rebuilds before matching. Require the very same
    # scalar theorem on every lane, with no cross-lane dependencies.
    from fixed import expand
    n, w = ty
    if not isinstance(n, int) or n < 2:
        return
    flat, _ = expand(obj, [], [])
    if len(flat["outputs"]) != n:
        return
    proof = None
    for i, (a, b) in enumerate(flat["outputs"]):
        inputs = flat["inputs"]
        pair = [inputs[i], inputs[n + i]]
        lane = dict(flat, inputs=pair + [x for x in inputs if x not in pair])
        hit = fixed_division([w, w], graph(lane, "source", a), graph(lane, "target", b))
        if not hit or (proof and hit != proof):
            return
        proof = hit
    return proof


def promoted_division(widths, src, dst):
    # The terminal ANYEXT may choose the target's high bits. Check the
    # payload for every pair of small inputs using kernel reduction.
    if len(widths) != 2 or widths[0] != widths[1] or not isinstance(widths[0], int):
        return
    wide = widths[0]
    if not isinstance(src, tuple) or src[:2] != ("G_ANYEXT", wide):
        return
    node = src[2]
    if (not isinstance(node, tuple) or node[0] not in DIVFIX or len(node) != 5
            or not isinstance(node[1], int) or not isinstance(node[4], tuple)
            or node[4][:2] != ("lit", 32)):
        return
    w, scale = node[1], int(node[4][2], 16)
    signed, sat = node[0].startswith("G_S"), node[0].endswith("SAT")
    if not (1 < w <= 4 and 2*w <= wide <= 64 and 0 < scale <= w - signed):
        return
    if node[2:4] != (("G_TRUNC", w, 0), ("G_TRUNC", w, 1)):
        return

    def extend(i):
        if signed:
            return (f"G_SEXT_INREG:{w}", wide, i)
        return ("G_AND", wide, i, lit(wide, (1 << w) - 1))

    def cmp(pred, x, y):
        return ("G_ICMP:" + pred, 32, x, y)

    def clamp(v, pred, k):
        test = (f"G_SEXT_INREG:{2*w}", wide, v) if signed else v
        return ("G_SELECT", wide, cmp(pred, test, k), v, ("COPY", wide, k))

    a, b = ("G_SHL", wide, extend(0), lit(64, scale)), extend(1)
    if signed:
        d = ("COPY", wide, b)
        q = ("G_SDIV", wide, a, d)
        r = ("G_SUB", wide, a, ("G_MUL", wide, q, b))
        nz = cmp("ne", ("G_AND", wide, r, lit(wide, (1 << (2*w)) - 1)), lit(wide, 0))
        zero = ("COPY", wide, lit(wide, 0))
        signs = ("G_XOR", 32, cmp("slt", a, zero), cmp("slt", d, zero))
        v = ("G_SELECT", wide, ("G_AND", 32, nz, signs), ("G_SUB", wide, q, lit(wide, 1)), q)
        if sat:
            v = clamp(v, "slt", lit(wide, (1 << (w-1)) - 1))
            v = clamp(v, "sgt", lit(wide, -(1 << (w-1))))
    else:
        v = ("G_UDIV", wide, a, b)
        if sat:
            k = ("COPY", wide, lit(wide, (1 << w) - 1))
            v = ("G_SELECT", wide, cmp("ult", v, k), v, k)
    if dst == v:
        if not sat:
            # The operands can have all values of `w` bits, and the scale is not 0, so some quotient does not fit.
            raise no_range(node[0])
        flags = f"{signed} {sat}".lower()
        return "promotedDivision", f"FixedDivision.promote {w} {wide} {scale} {flags} (by decide +kernel)"


def no_range(op):
    return Unsupported(f"unspecified-result: no proof that each quotient of {op} fits")


def quotient_fits(op, w, scale, lhs, rhs):
    """The theorem of GMIR/FixedRange.lean for a quotient without saturation.

    A form without a theorem has operands whose quotient does not fit, and LLVM gives no result for them. A standalone
    rewrite has no function that excludes these operands, so it is unsupported.
    """
    signed = op.startswith("G_S")

    def value(n):
        return n - (1 << w) if signed and n >> (w - 1) else n

    if isinstance(lhs, tuple) and lhs[0] == "G_AND":
        mask = int(lhs[3][2], 16)
        if 0 <= value(mask) << scale < 1 << (w - signed):
            return f"FixedDivision.maskedFits {w} {scale} {str(signed).lower()} {mask} (by decide)"
    if not signed and not scale:
        return f"FixedDivision.unsignedZeroFits {w}"
    if signed and isinstance(lhs, tuple) and lhs[0].startswith("G_SEXT_INREG:"):
        n = int(lhs[0].partition(":")[2])
        if n + scale < w:
            return f"FixedDivision.signedExtendFits {w} {n} {scale} (by decide)"
    if signed and isinstance(rhs, tuple):
        # `fixed_division` checks that the divisor is a multiple of the scale.
        b = int(rhs[2], 16)
        d = value(b) >> scale
        if d != -1:
            return f"FixedDivision.signedConstantFits {w} {scale} {b} {d % (1 << w)} (by decide)"
    raise no_range(op)


def fixed_division(widths, src, dst):
    if (not isinstance(src, tuple) or len(src) != 5 or src[0] not in DIVFIX
            or not isinstance(src[1], int) or not isinstance(src[4], tuple)
            or src[4][:2] != ("lit", 32)):
        return
    w, lhs, rhs = src[1:4]
    signed = src[0].startswith("G_S")
    sat = src[0].endswith("SAT")
    scale = int(src[4][2], 16)
    if scale + signed > w or w > 256:
        return

    def result(kind, term):
        # A bitwise select also needs the low-bit mask identity.
        if isinstance(dst, tuple) and dst[0] == "G_OR":
            term = f"And.intro ({term}) FixedDivision.maskSelect"
        if not sat:
            term = f"And.intro ({quotient_fits(src[0], w, scale, lhs, rhs)}) ({term})"
        return kind, term

    # The sign extension or exact reduction of a literal denominator
    # discharges the two same-width shift conditions without a guard.
    if signed and not sat and w > 1 and scale:
        if (widths == [w, w] and rhs == 1 and isinstance(lhs, tuple)
                and lhs[1:] == (w, 0) and (m := re.fullmatch(r"G_SEXT_INREG:([1-9][0-9]{0,2})", lhs[0]))):
            n = int(m[1])
            if 1 < n <= w - scale:
                for sw in {w, 64}:
                    a = ("G_SHL", w, lhs, lit(sw, scale))
                    if (expanded := floor_pattern(w, a, rhs, dst)) is not None:
                        return result("signedExtend", f"FixedDivision.signedExtend {w} {n} {scale} {expanded} (by decide)")
        if widths == [w] and lhs == 0 and isinstance(rhs, tuple) and rhs[:2] == ("lit", w):
            b = int(rhs[2], 16)
            signed_b = b - (1 << w) if b >> (w - 1) else b
            d, rem = divmod(signed_b, 1 << scale)
            if d and not rem and (expanded := floor_pattern(w, lhs, lit(w, d), dst)) is not None:
                return result("signedConstant", f"FixedDivision.signedConstant {w} {scale} {expanded} "
                                                f"{b} {d % (1 << w)} (by decide)")
    # An identical masked dividend on both sides instantiates the same
    # universally quantified input to the widening theorem.
    masked = (isinstance(lhs, tuple) and lhs[:3] == ("G_AND", w, 0) and len(lhs) == 4
              and isinstance(lhs[3], tuple) and lhs[3][:2] == ("lit", w))
    if widths != [w, w] or rhs != 1 or (lhs != 0 and not masked):
        return
    same = scale == 0 and (not signed or (not sat and w > 1))
    if same and not signed and dst == ("G_UDIV", w, lhs, rhs):
        return result("unsignedZero", f"FixedDivision.unsignedZero {w} (by decide) {str(sat).lower()}")
    trunc = ("G_TRUNC_SSAT_S" if signed else "G_TRUNC_USAT_U") if sat else "G_TRUNC"
    if sat and isinstance(dst, tuple) and dst[:2] == ("G_TRUNC", w) and len(dst) == 3:
        value = dst[2]
        if not isinstance(value, tuple) or not isinstance(value[1], int) or not w < value[1] <= 256:
            return
        wide = value[1]
        if signed:
            value = unclamp(value, wide, "sgt", -(1 << (w - 1)))
        value = unclamp(value, wide, "slt" if signed else "ult", (1 << (w - signed)) - 1)
        if value is None:
            return
        dst = (trunc, w, value)
    if (isinstance(dst, tuple) and len(dst) == 3 and dst[:2] == (trunc, w)
            and isinstance(dst[2], tuple)):
        wide = dst[2][1]
        if not isinstance(wide, int) or not w < wide <= 256 or w + scale + signed > wide:
            return
        dst = dst[2]
        ext = "G_SEXT" if signed else "G_ZEXT"
        a, b = (ext, wide, lhs), (ext, wide, rhs)
        if scale:
            a = ("G_SHL", wide, a, lit(wide, scale))
    elif same and signed:
        wide, a, b = w, lhs, rhs
    else:
        return
    if signed:
        expanded = floor_pattern(wide, a, b, dst)
        if expanded is None:
            return
        if wide == w:
            return result("signedZero", f"FixedDivision.signedZero {w} (by decide) {expanded}")
    elif dst == ("G_UDIV", wide, a, b):
        expanded = "false false"
    else:
        return
    flags = f"{str(signed).lower()} {str(sat).lower()} {expanded}"
    return result("fixedDivision", f"FixedDivision.lowerWide {w} {wide} {scale} {flags} (by decide)")


def unclamp(node, w, pred, bound):
    if isinstance(node, tuple) and len(node) == 5 and node[:2] == ("G_SELECT", w):
        cond, x, k = node[2:]
        if k == lit(w, bound) and any(cond == ("G_ICMP:" + pred, cw, x, k) for cw in (1, 32)):
            return x


def floor_pattern(w, a, b, dst):
    q = ("G_SDIV", w, a, b)
    for expanded in (False, True):
        rem = ("G_SUB", w, a, ("G_MUL", w, q, b)) if expanded else ("G_SREM", w, a, b)
        if isinstance(dst, tuple) and dst[:2] == ("G_OR", w):
            ones = lit(w, -1)
            for cw in (8, 16, 32):
                if cw >= w:
                    continue
                def low(v):
                    return ("G_TRUNC", cw, v)
                nz = low(("G_XOR", w, ("G_ICMP:eq", w, rem, lit(w, 0)), ones))
                signs = ("G_XOR", cw, low(("G_ICMP:slt", w, a, lit(w, 0))),
                         low(("G_ICMP:slt", w, b, lit(w, 0))))
                mask = ("G_SEXT_INREG:1", w, ("G_ZEXT", w, ("G_AND", cw, nz, signs)))
                dec = ("G_SUB", w, q, lit(w, 1))
                if dst == ("G_OR", w, ("G_AND", w, dec, mask),
                           ("G_AND", w, q, ("G_XOR", w, mask, ones))):
                    return f"{expanded} true".lower()
        for cw in (1, 32):
            inexact = ("G_ICMP:ne", cw, rem, lit(w, 0))
            negative = ("G_ICMP:slt", cw, ("G_XOR", w, rem, b), lit(w, 0))
            left = ("G_ICMP:slt", cw, a, lit(w, 0))
            right = ("G_ICMP:slt", cw, b, lit(w, 0))
            signs = [negative, ("G_XOR", cw, left, right)]
            if isinstance(b, tuple) and b[:2] == ("lit", w) and int(b[2], 16) < 1 << (w - 1):
                signs.append(("G_XOR", cw, left, ("COPY", cw, lit(cw, 0))))
            for sign in signs:
                result = ("G_SELECT", w, ("G_AND", cw, inexact, sign),
                          ("G_SUB", w, q, lit(w, 1)), q)
                if dst == result:
                    return f"{expanded} {sign != negative}".lower()


def normalize64(signed):
    """Match the high-word count, shift cap and low-word sticky bit together."""
    def halves(x):
        return [("G_UNMERGE_VALUES", ((32, 32), i), x) for i in (0, 1)]

    lo, hi = halves(0)
    if signed:
        sign = ("G_ASHR", 32, ("G_XOR", 32, lo, hi), lit(32, 31))
        cap = ("G_ADD", 32, lit(32, 32), sign)
        count = (INTRINSIC + "sffbh", 32, hi)
        shift = ("G_UMIN", 32, ("G_SUB", 32, count, lit(32, 1)), cap)
    else:
        shift = ("G_CTLZ", 32, hi)
    lo, hi = halves(("G_SHL", 64, 0, shift))
    n = ("G_OR", 32, hi, ("G_UMIN", 32, lit(32, 1), lo))
    return n, ("G_SUB", 32, lit(32, 32), shift)


def bfloat(obj, widths, src, dst):
    guard = obj["guard"]
    arm = obj.get("profile") == AARCH64
    if not arm and widths in ([32], [64]) and guard == ["true"]:
        for signed in (False, True):
            op = "G_SITOFP" if signed else "G_UITOFP"
            if src != (op, "bf16", 0):
                continue
            n, scale = normalize64(signed) if widths == [64] else (0, None)
            low = ("G_AND", 32, n, lit(32, 255))
            sticky = ("G_ADD", 32, low, lit(32, 255))
            odd = ("G_AND", 32, ("G_OR", 32, n, sticky), lit(32, -256))
            mag = ("G_ADD", 32, n, lit(32, 1 << 24)) if signed else n
            wide = ("G_ICMP:ugt", 1, mag, lit(32, (1 << (25 if signed else 24)) - 1))
            value = (op, 32, ("G_SELECT", 32, wide, odd, n))
            if scale is not None:
                value = ("G_FLDEXP", 32, value, scale)
            if dst == ("G_FPTRUNC", "bf16", value):
                rule = f"roundToOdd{widths[0]}"
                return rule, f"BFloat.{rule} {str(signed).lower()}"
    premise = ["true"] if arm else ["quietpayload", *(x for x, _ in obj["inputs"])]
    if widths != ["bf16", "bf16"] or guard != premise:
        return
    for op in ("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV"):
        z = (op, 32, ("G_FPEXT", 32, 0), ("G_FPEXT", 32, 1))
        bits = ("G_BITCAST", 32, z)
        low = ("G_AND", 32, ("G_LSHR", 32, bits, lit(32, 16)), lit(32, 1))
        total = ("G_ADD", 32, ("G_ADD", 32, bits, lit(32, 32767)), low)
        top = ("G_TRUNC", 16, ("G_LSHR", 32, total, lit(32, 16)))
        if src == ("G_FPTRUNC", "bf16", z) and dst == ("G_BITCAST", "bf16", top):
            if arm:
                return "aarch64Binary", f'AArch64.roundBinary "{op[2:]}"'
            return "quietPayload", "BFloat.arithmeticBits"


def counted_exit(lines, w, cond):
    """Remove only an independent i32 induction variable and its exit PHI."""
    if len(lines) < 19:
        return
    entry, header = lines[1][:-1], lines[4][:-1]
    zero = re.fullmatch(rf"({REGISTER}):_\(i32\) = G_CONSTANT i32 0", lines[3])
    one = re.fullmatch(rf"({REGISTER}):_\(i32\) = G_CONSTANT i32 1", lines[-10])
    phi = re.fullmatch(rf"({REGISTER}):_\(i32\) = G_PHI ({REGISTER})\(i32\), "
                       rf"%{re.escape(header)}, ({REGISTER})\(i32\), %{re.escape(entry)}", lines[7])
    if not zero or not one or not phi or phi[3] != zero[1]:
        return
    if lines[-9] != f"{phi[2]}:_(i32) = G_ADD {phi[1]}, {one[1]}":
        return
    out, _, rhs = lines[-4].partition(":")
    if not re.fullmatch(REGISTER, out) or rhs != f"_(i32) = G_PHI {phi[2]}(i32), %{header}":
        return
    mask = lines[:3] + lines[4:7] + lines[8:-10] + lines[-8:-4] + lines[-3:]
    regs = [cond] + [line.partition(":")[0] for line in lines if line.startswith("%")]
    if len(set(regs)) != len(regs):
        return
    if mask[-1].endswith(f", temporal {out}"):
        mask[-1] = mask[-1].removesuffix(f", temporal {out}")
        if wave_exit(mask):
            return "classifyExit", f"Legalizer.classifyExit {w} (by decide)"
    elif wave_exit(mask):
        return "countedMask", f"Legalizer.countedMask {w}"


def wave_exit(lines):
    """Match a single if.break recurrence, with a fresh predicate per step."""
    if len(lines) < 14 or len(lines) > 64 or not lines[-1].startswith("=> uniform "):
        return
    declaration = re.fullmatch(rf"wave (32|64) breaks ({REGISTER})", lines[0])
    if not declaration:
        return
    w, cond = declaration.groups()
    if lines[3].startswith("%"):
        return counted_exit(lines, w, cond)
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
    while i + 7 < len(lines) and (copy := re.fullmatch(
            rf"({REGISTER}):_\({ty}\) = COPY ({REGISTER})\({ty}\)", lines[i])):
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


def frexp(obj, widths):
    if len(widths) != 1 or widths[0] not in (16, 32, 64) or obj["guard"] != ["true"]:
        return
    w = widths[0]
    if len(obj["source"]) != 1 or len(obj["target"]) not in (1, 2):
        return
    a, b = obj["source"][0], obj["target"][0]
    for stmt in (a, b):
        if (stmt[1] != "G_FFREXP" or len(stmt[2]) != 2 or stmt[2][0] != w
                or not isinstance(stmt[2][1], int) or stmt[2][1] > 256
                or stmt[3] != [obj["inputs"][0][0]]):
            return
    dst, mid = a[2][1], b[2][1]
    exponent = b[0] + ".1"
    if dst != mid:
        if len(obj["target"]) != 2 or mid not in ((16, 32) if w == 16 else (32,)):
            return
        name, op, result, args = obj["target"][1]
        if (op != ("G_TRUNC" if dst < mid else "G_SEXT")
                or result != [dst] or args != [exponent]):
            return
        exponent = name
    if obj["outputs"] != [[a[0], b[0]], [a[0] + ".1", exponent]]:
        return
    return "frexpResize", f"FloatingFold.frexpResize {w} {mid} {dst} (by decide) (by decide)"


def volatile_load(lines):
    if len(lines) != 2:
        return volatile_split(lines)
    src = re.fullmatch(r"volatile load <([1-9][0-9]{0,3}) x i(8|16|32|64)> align ([1-9][0-9]{0,5})", lines[0])
    if not src:
        return
    lanes, width, align = map(int, src.groups())
    wide = 1 << (lanes - 1).bit_length()
    size = lanes * (width // 8)
    if wide == lanes or align <= size or align & (align - 1):
        return
    if lines[1] == f"=> forbid widening to <{wide} x i{width}>":
        return "forbidWiden", f"Legalizer.forbidWiden {size} {wide * (width // 8)} {align} (by decide)"


def volatile_split(lines):
    """Only the explicit AArch64 halfword policy may change event boundaries."""
    if len(lines) != 19 or lines[0] != "volatile aarch64 v3i16-as-halfwords" or lines[6] != "=>":
        return

    def access(block, split):
        if block[0] != "bb.0:" or block[-1] != "RET_ReallyLR implicit $d0":
            return False
        regs = [line.partition(":")[0] for line in block[1:-2]]
        if len(set(regs)) != len(regs) or not all(re.fullmatch(REGISTER, x) for x in regs):
            return False
        base, result = regs[0], regs[-1]
        if block[1] != f"{base}:_(p0) = COPY $x0" or block[-2] != f"$d0 = COPY {result}(<3 x i16>)":
            return False
        if not split:
            return block[2] == (f"{result}:_(<3 x i16>) = G_LOAD {base}(p0) :: "
                                "(volatile load (<3 x i16>), align 8)")
        lanes = []
        for i, align in enumerate((8, 2, 4)):
            ptr, val = regs[3*i:3*i+2]
            if i:
                offset = regs[3*i-1]
                if block[3*i:3*i+2] != [f"{offset}:_(i64) = G_CONSTANT i64 {2*i}",
                                        f"{ptr}:_(p0) = G_PTR_ADD {base}, {offset}(i64)"]:
                    return False
            if block[3*i+2] != f"{val}:_(i16) = G_LOAD {ptr}(p0) :: (volatile load (i16), align {align})":
                return False
            lanes.append(val + "(i16)")
        return block[-3] == f"{result}:_(<3 x i16>) = G_BUILD_VECTOR " + ", ".join(lanes)

    if access(lines[1:6], False) and access(lines[7:], True):
        return "volatileResult", "AArch64.volatileResult"


def constant_bank(lines):
    """A complete non-debug use summary for an ordinary scalar constant."""
    if len(lines) != 4 or lines[0] != "banks amdgpu ordinary":
        return
    const = re.fullmatch(rf"({REGISTER}):_\(s(16|32|64)\) = (G_F?CONSTANT) (i|bits)(16|32|64) (-?[0-9]{{1,20}})", lines[1])
    if not const:
        return
    reg, width, opcode, kind, size, value = const.groups()
    if width != size or (kind == "bits") != (opcode == "G_FCONSTANT"):
        return
    if not -(1 << (int(width) - 1)) <= int(value) < 1 << int(width):
        return
    start = f"uses {reg} = "
    if not lines[2].startswith(start):
        return
    kinds = {"divergent G_PHI": ".divergentPhi", "uniform G_PHI": ".uniformPhi", "other": ".other"}
    users = lines[2][len(start):]
    uses = [] if users == "none" else users.split(", ")
    if len(uses) > 64 or any(u not in kinds for u in uses):
        return
    vgpr = bool(uses) and all(u == "divergent G_PHI" for u in uses)
    if lines[3] == f"=> {'vgpr' if vgpr else 'sgpr'} {reg}":
        args = ", ".join(kinds[u] for u in uses)
        return "constantBank", f"Legalizer.constantBank {width} [{args}] {str(vgpr).lower()} (by decide)"


def neon_operands(lines):
    """Elide llc's optional use types only when they agree with the definition."""
    types = {}
    result = []
    for line in lines:
        lhs, eq, rhs = line.partition(" = ")
        if not line.startswith("G_STORE "):
            def use(m):
                return m[1] if types.get(m[1]) == m[2] else m[0]
            line = (lhs + eq if eq else "") + re.sub(rf"({REGISTER})\({TYPE}\)", use,
                                                    rhs if eq else line)
        if eq:
            for item in lhs.split(", "):
                if m := re.fullmatch(rf"({REGISTER}):(?:_|gpr|fpr)\({TYPE}\)", item):
                    types[m[1]] = m[2]
        result.append(line)
    return result


def neon_banks(lines):
    """Compare banked and selected MIR for scalar NEON saturating arithmetic."""
    if not 16 <= len(lines) <= 19 or lines[:2] != ["banks aarch64", "bb.0:"] or lines[8] != "=>":
        return
    src, dst = neon_operands(lines[1:8]), lines[9:]
    if src[:2] != dst[:2] or src[-1] != dst[-1]:
        return
    op = re.fullmatch(rf"({REGISTER}):(gpr|fpr)\(i(32|64)\) = G_INTRINSIC "
                      rf"intrinsic\(@llvm\.aarch64\.neon\.([su]q(?:add|sub))\), "
                      rf"({REGISTER}), ({REGISTER})", src[4])
    if not op:
        return
    result, bank, w, name, x, y = op.groups()
    if len({x, y, result}) != 3:
        return
    gpr, fpr = f"gpr{w}all", f"fpr{w}"
    gp, fp = ("$x", "$d") if w == "64" else ("$w", "$s")
    out = (gp if bank == "gpr" else fp) + "0"
    if src[-2:] != [f"{out} = COPY {result}", f"RET_ReallyLR implicit {out}"]:
        return
    regs = [line.partition(":")[0] for line in dst[2:-2]]
    if not all(re.fullmatch(REGISTER, r) for r in regs) or len(set(regs)) != len(regs):
        return
    inputs, operands = [], []
    pos = 4
    for i, reg in enumerate((x, y)):
        if src[2+i] == f"{reg}:gpr(i{w}) = COPY {gp}{i}":
            inputs.append(gp + str(i))
            if dst[2+i] != f"{reg}:{gpr} = COPY {inputs[-1]}":
                return
            tmp = dst[pos].partition(":")[0]
            if dst[pos] != f"{tmp}:{fpr} = COPY {reg}":
                return
            operands.append(tmp)
            pos += 1
        elif src[2+i] == f"{reg}:fpr(i{w}) = COPY {fp}{i}":
            inputs.append(fp + str(i))
            if dst[2+i] != f"{reg}:{fpr} = COPY {inputs[-1]}":
                return
            operands.append(reg)
        else:
            return
    if src[1] != "liveins: " + ", ".join(inputs):
        return
    value = dst[pos].partition(":")[0] if bank == "gpr" else result
    tail = [f"{value}:{fpr} = {name.upper()}v1i{w} " + ", ".join(operands)]
    if bank == "gpr":
        tail.append(f"{result}:{gpr} = COPY {value}")
    if dst[pos:] == tail + src[-2:]:
        signed = "true" if name.startswith("s") else "false"
        sub = "true" if name.endswith("sub") else "false"
        return "neonCopies", f"AArch64.neonCopies {w} {signed} {sub}"


def aarch64(obj, widths):
    if len(obj["outputs"]) != 1 or obj["guard"] != ["true"]:
        return
    a, b = obj["outputs"][0]
    src, dst = graph(obj, "source", a), graph(obj, "target", b)
    if widths == ["bf16", "bf16"]:
        return bfloat(obj, widths, src, dst)
    op = "G_INTRINSIC:" + AARCH64.replace(" ", ":") + ":llvm.aarch64.neon.sqadd"
    if widths == [64, 64] and src == (op, 64, 0, 1):
        add = ("fpr64 SQADDv1i64", 64, ("fpr64 COPY", 64, 0), ("fpr64 COPY", 64, 1))
        if dst == ("gpr64all COPY", 64, add):
            return "sqaddCopies", "AArch64.sqaddCopies"


def half_pack(n, src, dst):
    trunc = ("G_TRUNC", (n, 16), 0)
    if src != ("G_ANYEXT", 16*(n+1), ("G_BITCAST", 16*n, ("G_BITCAST", (n, 16), trunc))):
        return
    lanes = [("G_AND", 32, ("G_UNMERGE_VALUES", ((32,)*n, i), 0), lit(32, 65535))
             for i in range(n)]
    lanes.extend([lit(32, 0)] * (8-n))

    def word(i):
        return ("G_OR", 32, lanes[i], ("G_SHL", 32, lanes[i+1], lit(32, 16)))

    low = ("G_MERGE_VALUES", 64, word(0), word(2))
    if n == 3 and dst == low:
        return "packThree", "HalfPack.three"
    high = ("G_MERGE_VALUES", 64, word(4), word(6))
    wide = ("G_MERGE_VALUES", 192, low, high, ("G_IMPLICIT_DEF", 64))
    if n == 5 and dst == ("G_TRUNC", 96, wide):
        return "packFive", "HalfPack.five"


def interleaved_store(lines):
    """One ordinary aligned i32-vector store and one NEON structure store."""
    if lines[0] != "interleave aarch64" or lines.count("=>") != 1:
        return
    mid = lines.index("=>")
    src, dst = lines[1:mid], lines[mid+1:]
    if len(src) < 7 or len(dst) < 6 or src[0] != dst[0] or not re.fullmatch(
            r"bb\.\d+(?: \(%ir-block\.[\w.]+\))?:", src[0]):
        return
    live = src[1].startswith("liveins: ")
    if live:
        inputs = re.findall(r" = COPY (\$\w+)$", "\n".join(src), re.M)
        if src[1] != dst[1] or sorted(src[1].removeprefix("liveins: ").split(", ")) != sorted(inputs):
            return
        src, dst = src[:1] + src[2:], dst[:1] + dst[2:]
    src, dst = neon_operands(src), neon_operands(dst)
    pointer = re.fullmatch(rf"({REGISTER}):_\(p0\) = COPY \$x0", src[1])
    if not pointer:
        return
    p = pointer[1]
    instruction, sep, mmo = dst[-2].partition(" :: ")
    if (live and not sep) or (sep and (not mmo or src[-2].partition(" :: ")[2] != mmo)):
        return
    store = re.fullmatch(r"G_INTRINSIC_W_SIDE_EFFECTS intrinsic\(@llvm\.aarch64\.neon\.st([234])\), "
                         r"(.+), " + re.escape(p), instruction)
    if not store:
        return
    k = int(store[1])
    if len(dst) != k+4 or dst[:-2] != src[:k+2] or dst[-1] != "RET_ReallyLR":
        return
    inputs, n = [], None
    for i, line in enumerate(dst[2:-2]):
        m = re.fullmatch(rf"({REGISTER}):_\(<([24]) x i32>\) = COPY \$([dq]){i}", line)
        if not m or (m[2], m[3]) not in (("2", "d"), ("4", "q")):
            return
        if n is not None and n != int(m[2]):
            return
        n = int(m[2])
        inputs.append(m[1])
    operands = store[2].split(", ")
    if sorted(operands) != sorted(inputs) or len(set(inputs + [p])) != k+1:
        return
    body = src[k+2:]
    used = set(inputs + [p])
    args = inputs
    if k > 2:
        # IRTranslator can form the two halves with identity shuffles.
        # For ST3 the high padding lanes must never reach the final store.
        pad = inputs[-1]
        if k == 3 and body and "G_IMPLICIT_DEF" in body[0]:
            pad = body[0].partition(":")[0]
            if (not re.fullmatch(REGISTER, pad) or pad in used or
                    body.pop(0) != f"{pad}:_(<{n} x i32>) = G_IMPLICIT_DEF"):
                return
            used.add(pad)
        args = []
        for a, b in (inputs[:2], (inputs[2], pad)):
            name = body[0].partition(":")[0] if body else ""
            if not re.fullmatch(REGISTER, name) or name in used:
                return
            lhs = f"{name}:_(<{2*n} x i32>) = "
            lanes = [str(i) if i < n or b in inputs else "undef" for i in range(2*n)]
            if body.pop(0) not in (lhs + f"G_CONCAT_VECTORS {a}, {b}",
                                   lhs + f"G_SHUFFLE_VECTOR {a}, {b}, shufflemask({', '.join(lanes)})"):
                return
            args.append(name)
            used.add(name)
    ty = f"<{n*k} x i32>"
    if len(body) != 3 or body[-1] != dst[-1]:
        return
    shuffle = re.fullmatch(rf"({REGISTER}):_\({ty}\) = G_SHUFFLE_VECTOR "
                           + re.escape(", ".join(args)) + r", shufflemask\(([0-9, ]+)\)", body[0])
    if not shuffle or shuffle[1] in used:
        return
    prefix = f"G_STORE {shuffle[1]}({ty}), {p}(p0) :: (store ({ty})"
    if not re.fullmatch(re.escape(prefix) + r"(?: into %ir\.[\w.]+)?, align 4\)", body[1]):
        return
    parts = [inputs.index(x) for x in operands]
    mask = [p*n+i for i in range(n) for p in parts]
    if shuffle[2] == ", ".join(map(str, mask)):
        return "interleavedStore", f"AArch64.interleavedStore {n} {parts} {mask} (by decide)"


def mips(lines):
    """Check unaligned MIPS32 word selection with or without address folding."""
    head = re.fullmatch(r"mips (micro )?(LE|BE)", lines[0])
    if not head or len(lines) < 17 or lines[9] != "=>":
        return
    bits = 12 if head[1] else 16
    little = head[2] == "LE"
    src_regs = selection.definitions(lines[1:9])
    dst_regs = selection.definitions(lines[10:])
    if len(src_regs) != 4:
        return
    p, k, addr, v = src_regs
    const = re.fullmatch(re.escape(k) + r":gprb\(s32\) = G_CONSTANT i32 (-?[0-9]{1,5})", lines[4])
    if not const:
        return
    off = int(const[1])
    limit = 1 << (bits - 1)
    fold = -limit <= off and off + 3 < limit
    if not fold and not 0 <= off <= 65535:
        return
    load = lines[2] == "liveins: $r4"
    if len(dst_regs) != 2 + 2*load + 2*(not fold):
        return
    q, *rest = dst_regs
    block = ["bb.0:", "liveins: $r4" if load else "liveins: $r4, $r5"]
    src = block + [f"{p}:gprb(p0) = COPY $r4", lines[4], f"{addr}:gprb(p0) = G_PTR_ADD {p}, {k}"]
    dst = block + [f"{q}:gpr32 = COPY $r4"]
    base, delta, offset = q, 0, off
    if not fold:
        imm, base, *rest = rest
        delta, offset = off, 0
        dst += [f"{imm}:gpr32 = ORi $r0, {off}", f"{base}:gpr32 = ADDu {q}, {imm}"]
    l, r = (offset + 3, offset) if little else (offset, offset + 3)
    if load:
        undef, partial, out = rest
        src += [f"{v}:gprb(s32) = G_LOAD {addr} :: (load (s32), align 1)",
                f"$r2 = COPY {v}", "RetRA implicit $r2"]
        dst += [f"{undef}:gpr32 = IMPLICIT_DEF",
                f"{partial}:gpr32 = LWL {base}, {l}, {undef} :: (load (s32), align 1)",
                f"{out}:gpr32 = LWR {base}, {r}, {partial} :: (load (s32), align 1)",
                f"$r2 = COPY {out}", "RetRA implicit $r2"]
    else:
        value, = rest
        src += [f"{v}:gprb(s32) = COPY $r5", f"G_STORE {v}, {addr} :: (store (s32), align 1)", "RetRA"]
        dst += [f"{value}:gpr32 = COPY $r5", f"SWL {value}, {base}, {l} :: (store (s32), align 1)",
                f"SWR {value}, {base}, {r} :: (store (s32), align 1)", "RetRA"]
    if lines[1:] == src + ["=>"] + dst:
        return "mipsWord", (f"Mips.word {bits} {str(little).lower()} ({off}) {delta} ({l}) ({r}) "
                            "(by decide) (by decide) (by decide)")


def ds(lines):
    """Compare a single append/consume event with M0 and SCC dead on exit."""
    if len(lines) not in (4, 5, 7) or lines[2] != "=>":
        return
    src = re.fullmatch(r"%v:vgpr\(s32\) = G_INTRINSIC_W_SIDE_EFFECTS "
                       r"intrinsic\(@llvm\.amdgcn\.ds\.(append|consume)\), "
                       r"p([23]) ([0-9]{1,5}|%addr:sgpr\(aligned-u16\))", lines[1])
    if not src:
        return
    op, space, ptr = src.groups()
    append = str(op == "append").lower()
    instr = f"%v:vgpr_32 = DS_{op.upper()} "
    addr = int(ptr) if ptr.isdigit() else None
    if addr is not None and (addr >= 65536 or addr % 4):
        return
    if space == "3":
        if addr is None or lines[0] not in ("ds lds", "ds lds init-m0"):
            return
        init = lines[0] == "ds lds init-m0"
        setup = ["$m0 = S_MOV_B32 -1"] if init else []
        if lines[3:] == setup + [instr + f"{addr}, 0"]:
            return "lds", f"AMDGPU.lds {append} {str(init).lower()} {addr} {addr} (by decide)"
        return
    gds = re.fullmatch(r"ds gds size ([0-9]{1,5})", lines[0])
    if not gds or not 0 < int(gds[1]) < 65536 or lines[-1] != instr + "0, 1":
        return
    size = int(gds[1])
    if addr is None:
        if lines[3:-1] == ["%hi:sreg_32 = S_LSHL_B32 %addr, 16",
                           f"%packed:sreg_32 = S_OR_B32 %hi, {size}", "$m0 = COPY %packed"]:
            return "gds", f"AMDGPU.gds {append} {size}"
    else:
        packed = (addr << 16) | size
        if lines[3:-1] == [f"$m0 = S_MOV_B32 {packed}"]:
            return "constantGDS", f"AMDGPU.constantGDS {append} {size} {addr} {packed} (by decide)"


def x86(lines):
    """Require a supported native width and the PR's direct, pad or split action."""
    if len(lines) != 4 or lines[2] != "=>":
        return
    profiles = ("sse2", "ssse3", "avx", "avx2", "avx512f", "avx512vl", "avx512bw")
    cpu = lines[0].removeprefix("x86 ")
    if cpu not in profiles:
        return
    src = re.fullmatch(r"(G_ABS|G_SMULH|G_UMULH) <([1-9][0-9]{0,3}) x s(8|16|32|64)>", lines[1])
    if not src:
        return
    op, count, width = src.groups()
    w, n = int(width), int(count)
    avx2 = cpu not in ("sse2", "ssse3", "avx")
    avx512 = cpu.startswith("avx512")
    if op == "G_ABS":
        if cpu == "sse2" or (w == 64 and not avx512):
            return
    elif w != 16:
        return
    wide = avx512 if w >= 32 else cpu == "avx512bw"
    bits = 512 if wide else 256 if avx2 else 128
    size = min(max(n, 128 // w), bits // w)
    if size * w not in (128, 256, 512):
        return
    if w == 64 and size < 8 and cpu != "avx512vl":
        return
    action = "legal" if size == n else "pad" if n < size else "split"
    if lines[3] == f"{action} {op} <{size} x s{w}>":
        return "x86Vector", f"X86.vector .{cpu} .{op[2:].lower()} {w} {n} {size} (by decide) (by decide)"


def asm(lines):
    """One opaque AMDGPU side effect with the =v,v register contract."""
    if len(lines) != 9:
        return
    src = re.fullmatch(r'asm (bf16|f16) "=v,v" sideeffect (&"[^"\\]+")', lines[0])
    if not src:
        return
    ty, template = src.groups()
    if lines[1:] == [
            "=>",
            f"%bits:_(i16) = G_BITCAST %x({ty})",
            "%wide:_(i32) = G_ANYEXT %bits(i16)",
            "%arg:vgpr_32_lo256 = COPY %wide(i32)",
            f"INLINEASM {template}, sideeffect attdialect, regdef:VGPR_32_Lo256, "
            "def %15, reguse:VGPR_32_Lo256, %arg",
            "%copy:_(i32) = COPY %15",
            "%low:_(i16) = G_TRUNC %copy(i32)",
            f"%result:_({ty}) = G_BITCAST %low(i16)"]:
        return "asmGlue", "@InlineAsm.glue"


def match(obj):
    if "stackpair" in obj:
        return target_slices.stack_pair(obj["stackpair"])
    if "rvvcast" in obj:
        return target_slices.rvv(obj["rvvcast"])
    if "narrow" in obj:
        return target_slices.narrow(obj["narrow"])
    if "select" in obj:
        return selection.build_bytes(obj["select"])
    if "policy" in obj:
        return policies.match(obj["policy"])
    if "asm" in obj:
        return asm(obj["asm"])
    if "x86" in obj:
        return x86(obj["x86"])
    if "ds" in obj:
        return ds(obj["ds"])
    if "mips" in obj:
        if obj["mips"][0].startswith("mips msa "):
            return target_slices.msa(obj["mips"])
        return mips(obj["mips"])
    if "banks" in obj:
        return (bank_legalize.match(obj["banks"]) or constant_bank(obj["banks"]) or neon_banks(obj["banks"]) or
                selection.selected(obj["banks"], neon_operands))
    if "interleave" in obj:
        return interleaved_store(obj["interleave"])
    if "volatile" in obj:
        return volatile_load(obj["volatile"])
    if "stack" in obj:
        return stack_capture(obj["stack"])
    if "wave" in obj:
        return wave_exit(obj["wave"])
    if obj["pointers"] or obj["pointer_outputs"]:
        return
    widths = [w for _, w in obj["inputs"]]
    if obj.get("profile") == AARCH64:
        return aarch64(obj, widths)
    if len(obj["outputs"]) == 2:
        return frexp(obj, widths)
    if len(obj["outputs"]) != 1:
        return
    ops = {op for key in ("source", "target") for _, op, _, _ in obj[key]}
    bf = any(w == "bf16" for key in ("source", "target") for _, _, ws, _ in obj[key] for w in ws)
    if not bf and not ops.intersection(DIVFIX | PACKED | {
            "G_INSERT_VECTOR_ELT", "G_ANYEXT", "G_AMDGPU_FMED3", "G_FLDEXP", "G_AMDGPU_READANYLANE"}):
        return
    a, b = obj["outputs"][0]
    src, dst = graph(obj, "source", a), graph(obj, "target", b)
    if "G_AMDGPU_READANYLANE" in ops:
        first = INTRINSIC + "readfirstlane"
        convergent = first.replace("G_INTRINSIC:", "G_INTRINSIC_CONVERGENT:")
        if (widths == [32] and obj["guard"] == ["uniform", obj["inputs"][0][0]]
                and src == (convergent, 32, 0)
                and dst == ("G_AMDGPU_READANYLANE", 32, 0)):
            return "readFirstUniform", "Legalizer.readFirstUniform"
        return
    if bf:
        return bfloat(obj, widths, src, dst)
    if obj["guard"] != ["true"]:
        return
    if widths in ([(3, 32)], [(5, 32)]) and "G_ANYEXT" in ops:
        return half_pack(widths[0][0], src, dst)
    if "G_FLDEXP" in ops and len(widths) == 2:
        w, k = widths
        if (w in (16, 32, 64) and isinstance(k, int) and k <= 32
                and src == ("G_FLDEXP", w, 0, 1)):
            if dst == src:
                return "ldexp", f"FloatingFold.extendScale {w} {k} {k} (by decide)"
            if k < 32 and dst == ("G_FLDEXP", w, 0, ("G_SEXT", 32, 1)):
                return "extendScale", f"FloatingFold.extendScale {w} {k} 32 (by decide)"
        return
    if widths == [32, 32, 32]:
        return packed(src, dst)
    if widths == [32]:
        lo, hi = lit(32, 0x40000000), lit(32, 0x40800000)
        if (src == ("G_FMAXNUM", 32, ("nnan G_FMINNUM", 32, 0, hi), lo)
                and dst == ("G_AMDGPU_FMED3", 32, 0, lo, hi)):
            return "med3Nnan", "AMDGPU.med3Nnan"
    if ops & DIVFIX:
        if len(widths) == 2 and widths[0] == widths[1] and isinstance(widths[0], tuple):
            return vector_division(obj, widths[0])
        return fixed_division(widths, src, dst) or promoted_division(widths, src, dst)
    if widths == [32, 32]:
        return rotate(src, dst)
    if (2 <= len(widths) <= 3 and isinstance(widths[0], tuple)
            and isinstance(widths[0][0], str) and widths[0][1] == widths[1]
            and isinstance(src, tuple)):
        return scalable(widths, src, dst)
