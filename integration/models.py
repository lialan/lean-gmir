"""Match closed rewrites outside the deterministic scalar DAG."""
from mir import DIVFIX, literal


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


def fixed_division(src, dst):
    if not isinstance(src, tuple) or src[0] not in DIVFIX or src[1:] != (32, 0, 1, lit(32, 8)):
        return
    signed = src[0].startswith("G_S")
    sat = src[0].endswith("SAT")
    ext = "G_SEXT" if signed else "G_ZEXT"
    a = ("G_SHL", 64, (ext, 64, 0), lit(64, 8))
    b = (ext, 64, 1)
    q = ("G_SDIV" if signed else "G_UDIV", 64, a, b)
    if signed:
        rem = ("G_SREM", 64, a, b)
        inexact = ("G_ICMP:ne", 1, rem, lit(64, 0))
        negative = ("G_ICMP:slt", 1, ("G_XOR", 64, rem, b), lit(64, 0))
        q = ("G_SELECT", 64, ("G_AND", 1, inexact, negative), ("G_SUB", 64, q, lit(64, 1)), q)
    trunc = ("G_TRUNC_SSAT_S" if signed else "G_TRUNC_USAT_U") if sat else "G_TRUNC"
    if dst == (trunc, 32, q):
        return "fixedDivision", f"FixedDivision.lower32 {str(signed).lower()} {str(sat).lower()}"


def match(obj):
    if obj["pointers"] or obj["pointer_outputs"] or len(obj["outputs"]) != 1:
        return
    ops = {op for key in ("source", "target") for _, op, _, _ in obj[key]}
    if not ops.intersection(DIVFIX | {"G_INSERT_VECTOR_ELT", "G_ANYEXT"}):
        return
    widths = [w for _, w in obj["inputs"]]
    a, b = obj["outputs"][0]
    src, dst = graph(obj, "source", a), graph(obj, "target", b)
    if obj["guard"] != ["true"]:
        return
    if widths == [32, 32]:
        return fixed_division(src, dst) or rotate(src, dst)
    if (2 <= len(widths) <= 3 and isinstance(widths[0], tuple)
            and isinstance(widths[0][0], str) and widths[0][1] == widths[1]
            and isinstance(src, tuple)):
        return scalable(widths, src, dst)
