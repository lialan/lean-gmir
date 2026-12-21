"""One canonical form for a local statement.

The DAG is hash-consed. Output pairs sort by the digest of each expression.
Inputs get numbers by first visit. Operand order is never normalized.
"""
from ..canon import canonical, digest, require

KIND = "local"


def walk(side, roots):
    """Nodes below the roots in left-to-right postorder, plus input visits."""
    order, inputs, state = [], [], {}
    seen = set()
    for root in roots:
        stack = [(root, False)]
        while stack:
            ref, done = stack.pop()
            if ref[0] == "in":
                if ref[1] not in seen:
                    seen.add(ref[1])
                    inputs.append(ref[1])
                continue
            if ref[0] == "lit":
                continue
            n = ref[1]
            if done:
                state[n] = 2
                order.append(n)
                continue
            if n in state:
                require(state[n] == 2, "cyclic local statement")
                continue
            state[n] = 1
            stack.append((ref, True))
            stack.extend((x, False) for x in reversed(side[n][3]))
    return order, inputs


class Builder:
    def __init__(self, numbering):
        self.numbering, self.nodes, self.index = numbering, [], {}

    def ref(self, names, ref):
        if ref[0] == "in":
            return ["in", self.numbering[ref[1]]]
        if ref[0] == "lit":
            return ["lit", ref[1], ref[2]]
        return ["n", names[ref[1]], ref[2]]

    def side(self, table, roots):
        order, _ = walk(table, roots)
        names, created = {}, []
        for n in order:
            op, flags, types, args = table[n]
            node = [op, list(flags), list(types), [self.ref(names, x) for x in args]]
            key = canonical(node)
            if key not in self.index:
                self.index[key] = len(self.nodes)
                self.nodes.append(node)
            names[n] = self.index[key]
            if names[n] not in created:
                created.append(names[n])
        return [self.ref(names, r) for r in roots], created


def expression_digest(table, root, types, short=digest):
    _, inputs = walk(table, [root])
    b = Builder({x: k for k, x in enumerate(inputs)})
    (ref,), _ = b.side(table, [root])
    return short(dict(inputs=[types[x] for x in inputs], nodes=b.nodes, output=ref)), canonical(
        [[types[x] for x in inputs], b.nodes, ref])


def complement(table, root):
    """The complement of an `i1` value, as one more node of the old side.

    A branch with exchanged successors needs it. No instruction has the
    operation `not`: the adapter prints it and evaluates it.
    """
    table["not", root] = ("not", [], ["i1"], [root])
    return ("n", ("not", root), 0)


def build(old, new, outputs, types, *, short=digest):
    """Return the DAG, the order of inputs and the map from outputs to slots.

    `old` and `new` map a node to (opKey, flags, types, operands). An operand
    is ("in", key), ("n", node, slot) or ("lit", type, bits).
    """
    keyed = []
    for k, (a, b) in enumerate(outputs):
        x, y = expression_digest(old, a, types, short), expression_digest(new, b, types, short)
        keyed.append(((x[0], y[0]), (x[1], y[1]), k))
    # A short-digest collision falls back to the full bytes, then to position.
    keyed.sort()
    order, merged = [k for *_, k in keyed], {}
    _, seen = walk(old, [outputs[k][0] for k in order])
    _, later = walk(new, [outputs[k][1] for k in order])
    inputs = list(dict.fromkeys([*seen, *later]))
    b = Builder({x: k for k, x in enumerate(inputs)})
    left, a_nodes = b.side(old, [outputs[k][0] for k in order])
    right, b_nodes = b.side(new, [outputs[k][1] for k in order])
    rows, slots = [], {}
    for k, pair in zip(order, zip(left, right)):
        pair = [list(x) for x in pair]
        key = canonical(pair)
        if key not in merged:
            merged[key] = len(rows)
            rows.append(pair)
        slots[k] = merged[key]
    dag = dict(inputs=[types[x] for x in inputs], nodes=b.nodes, outputs=rows)
    return dict(dag=dag, inputs=inputs, outputs=[slots[k] for k in range(len(outputs))],
                sides=[a_nodes, b_nodes])


def postorder(dag, side):
    """Node order of one side, recomputed from the DAG alone."""
    table = {k: (op, flags, types, [tuple(x) for x in args]) for k, (op, flags, types, args) in enumerate(dag["nodes"])}
    order, _ = walk(table, [tuple(o[side]) for o in dag["outputs"]])
    return order


def limit_gap(limits, dag):
    """Name the first per-proof limit that the statement exceeds."""
    sizes = [("inputs", len(dag["inputs"])), ("outputs", len(dag["outputs"])),
             ("instructionsPerSide", max(len(postorder(dag, s)) for s in (0, 1))),
             ("nodes", len(dag["nodes"]))]
    return next((dict(name="verifier-limit", limit=k, value=n, allowed=limits[k])
                 for k, n in sizes if n > limits[k]), None)


def render(dag, syntax):
    """Write the statement in the standalone rewrite syntax of the checker.

    The syntax can have `header(dag)`: lines that say how the statement treats immediate undefined behavior.
    """
    header = getattr(syntax, "header", lambda dag: [])(dag)
    lines = ["inputs " + ", ".join(f"%x{i}:_({t})" for i, t in enumerate(dag["inputs"])), ""] if dag["inputs"] else []
    for side, letter in ((0, "a"), (1, "b")):
        names = {}

        def ref(r):
            if r[0] == "in":
                return f"%x{r[1]}"
            if r[0] == "lit":
                return syntax.literal(r[1], r[2])
            return names[r[1], r[2]]
        count = 0
        for n in postorder(dag, side):
            op, flags, types, args = dag["nodes"][n]
            left = []
            for k, t in enumerate(types):
                names[n, k] = f"%{letter}{count}"
                left.append(f"%{letter}{count}:_({t})")
                count += 1
            lines.append(", ".join(left) + " = " + syntax.render(op, flags, [ref(x) for x in args]))
        lines.append("ret " + ", ".join(ref(o[side]) for o in dag["outputs"]))
        if not side:
            lines.append("=>")
    return "\n".join([*header, *lines]) + "\n"


def statement_key(dag, direction, conclusion, checker_deps, kind=KIND):
    return digest(dict(kind=kind, dag=dag, direction=direction, conclusion=conclusion, checkerDeps=checker_deps))
