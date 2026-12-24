"""The existential negation of Rule.Valid for a decoded scalar statement."""
import mir
from symbolic_bits import Circuit, Unsupported, bits, resize, value
from symbolic_ops import Value, classes, compare, mismatch, operation, matches_mask, traps


def contains(c, item, zero, one):
    x, poison = item
    return c.all(c.both(-c.both(z, o), c.either(poison, c.mux(b, -z, -o)))
                 for b, z, o in zip(x, zero, one, strict=True))


def guard(c, inputs, g):
    op, *args = g
    if op == "true":
        return 1
    if op == "and":
        return c.all(guard(c, inputs, sub) for sub in args)
    w, i, *args = args
    (x, poison), zero, one = inputs[i]

    def literal(s):
        return bits(w, int(s, 16))

    def covers(word, mask):
        return c.all(b for b, m in zip(word, literal(mask), strict=True) if m == 1)

    if op == "defined":
        return -poison
    if op == "zero":
        return c.all(zero)
    if op == "ones":
        return c.all(one)
    if op == "required":
        return covers(zero, args[0])
    if op == "knownbits":
        return c.both(covers(zero, args[0]), covers(one, args[1]))
    if op == "ult":
        return c.less(tuple(-z for z in zero), inputs[args[0]][2])
    if op == "masks":
        other = inputs[args[0]][2 if args[1] else 1]
        return c.all(c.either(a, b) for a, b in zip(zero, other, strict=True))
    if op in ("sdivfits", "udivfits"):
        j, k = args
        signed = op == "sdivfits"
        y, py = inputs[j][0]
        key = "G_SDIV" if signed else "G_UDIV"
        return c.all((-poison, -py, c.equal(x, resize(x[:k], w, signed)),
                      c.equal(y, resize(y[:k], w, signed)),
                      -traps(c, key, [Value(x), Value(y)]),
                      -traps(c, key, [Value(x[:k]), Value(y[:k])])))
    if op == "nonzero":
        ok = c.any(x)
    elif op == "fpclasses":
        ok = matches_mask(c, classes(c, x), args[0])
    elif op == "align":
        ok = covers(tuple(-b for b in x), args[0])
    elif op == "signbit":
        ok = x[-1] if args[0] else -x[-1]
    elif op == "signbits":
        ok = c.equal(x, resize(x[:w + 1 - args[0]], w, True))
    elif op == "powerof2":
        prev = c.add(x, bits(w, -1))[0]
        ok = c.both(c.any(x), -c.any(c.both(a, b) for a, b in zip(x, prev)))
    elif op in ("srange", "urange"):
        pred = op[0] + "le"
        ok = c.both(compare(c, pred, literal(args[0]), x), compare(c, pred, x, literal(args[1])))
    elif op == "ranges":
        bounds = args[0]
        ok = c.any((c.both if int(a, 16) < int(b, 16) else c.either)(
            -c.less(x, literal(a)), c.less(x, literal(b))) for a, b in zip(bounds[::2], bounds[1::2]))
    else:
        raise Unsupported("guard " + op)
    return c.either(poison, ok)


def statement(names, dag, layout, budget):
    if "freeze" in dag:
        import frozen
        step = frozen.search(dag["outputs"])
        if "witness" in step and "low" not in dag:
            return dict(status="candidate", **step)
        return dict(status="none", reason="source freeze choices can match the target")
    if "guard" not in dag and "nodes" in dag:
        from region_core.statement import render
        from region_graph import Syntax
        names, dag, layout = mir.read_rewrite(render(dag, Syntax))
    if "guard" not in dag or layout and ("scalable" in layout or "reverse" in layout.get("moreResults", ())):
        raise Unsupported("specialized statement or result choices")
    c = Circuit()
    inputs = [(Value(c.word(w), c.fresh()), c.word(w), c.word(w)) for w in dag["inputs"]]
    valid = c.all(contains(c, *row) for row in inputs)
    valid = c.both(valid, guard(c, inputs, dag["guard"]))
    nodes = []

    def read(ref):
        kind, i, slot = ref
        if kind == "in":
            return inputs[i][0]
        if kind == "lit":
            if not 1 <= i <= 128:
                raise Unsupported(f"width {i}")
            return Value(bits(i, int(slot, 16)))
        return nodes[i][slot]

    for key, widths, args in dag["nodes"]:
        nodes.append(operation(c, key, widths, [read(a) for a in args]))
    outputs = [(read(a), read(b)) for a, b in dag["outputs"]]
    failures = [mismatch(c, a, b) for a, b in outputs]
    model = c.solve(c.both(valid, c.any(failures)), budget, prefer=[-x.poison for x, _, _ in inputs])
    if model is None:
        return dict(status="none", reason="unsatisfiable statement constraint")

    def hexword(word):
        return format(value(model, word), f"0{(len(word) + 3) // 4}x")

    def show(item):
        return "poison" if item.poison in model else hexword(item.word)

    rows = [[show(item), hexword(z), hexword(o)] for item, z, o in inputs]
    observed = dict(guard=True, refines=False, outputs=[[show(a), show(b)] for a, b in outputs])
    return dict(status="candidate", witness=mir.group_inputs(names, rows), observed=observed,
                output=next(i for i, failed in enumerate(failures) if failed in model))
