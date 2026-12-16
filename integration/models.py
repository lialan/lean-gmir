"""Match closed rewrites outside the deterministic scalar DAG."""
from mir import literal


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


def match(obj):
    if (obj["guard"] != ["true"] or obj["pointers"] or obj["pointer_outputs"]
            or [w for _, w in obj["inputs"]] != [32, 32] or len(obj["outputs"]) != 1):
        return
    a, b = obj["outputs"][0]
    return rotate(graph(obj, "source", a), graph(obj, "target", b))
