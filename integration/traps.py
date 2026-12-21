"""Local statements with divisions that can trap (I04).

A division by zero, by a poison divisor or with signed overflow is undefined
behavior and not poison. `Expr.eval` gives an arbitrary value there, so a plain
local statement about such a division would say something false. A rewrite text
that starts with the line `undefined division` has another meaning: all
divisions of a side run. The outputs count only where no source division traps,
and then no target division traps. `guardRule` in GMIR/Traps.lean is this form
and `guardRule_valid` proves its meaning. This module writes it for one text.

The Lean decoder rejects a division that can trap in any other statement
(`coversTraps` in GMIR/Decode.lean).

A statement can also have premises (A01). The line `given N` says that the first N
values of the source `ret` are conditions that the context of a region gives, for
example a branch condition. They have the place of the first conditions of
`guardRule`: the outputs count only where each premise is a defined 1. The target
has `i1 true` in the place of a premise, so it computes nothing for it. A premise
that no context gives does not become true here: `InstsSimUnder.context` in
GMIR/Facts.lean asks for the fact of each condition.
"""
from mir import UNDEFINED as HEADER, Unsupported, expect
from worker import canonical

# The two results of a combined operation have the condition of the separate ones: `rem_traps` in Traps.lean.
DIVISIONS = ("G_SDIV", "G_UDIV", "G_SREM", "G_UREM", "G_SDIVREM", "G_UDIVREM")


def safe(op, width, divisor):
    """`Expr.safeAt`: the divisor is a literal (an integer) for which the division never traps."""
    return divisor is not None and divisor != 0 and not (op[2] == "S" and divisor == (1 << width) - 1)


def needs_header(dag):
    """A canonical statement of RegionCore has a division that can trap."""
    def divisor(ref):
        while ref[0] == "n" and dag["nodes"][ref[1]][0] == "COPY":
            ref, = dag["nodes"][ref[1]][3]
        return int(ref[2], 16) if ref[0] == "lit" else None
    return any(op in DIVISIONS and not safe(op, int(types[0][1:]), divisor(args[1])) for op, _, types, args in dag["nodes"])


def literal(width, value):
    return ["lit", width, f"{value:0{(width + 3) // 4}x}"]


class Side:
    """The statements of one side, with the conditions of its divisions."""

    def __init__(self, statements, taken, trapping=True, given=()):
        self.taken, self.rows, self.conditions = taken, [], list(given)
        seen = set()
        for row in statements:
            self.rows.append(row)
            _, op, widths, args = row
            if op not in DIVISIONS:
                continue
            (a, b), w, signed = args, widths[0], op[2] == "S"
            key = (signed, str(a), str(b), w)
            if key in seen or safe(op, w, int(b[2], 16) if isinstance(b, list) else None):
                continue
            seen.add(key)
            if not trapping:
                raise Unsupported("unsupported divisor")
            # The condition is `Expr.runs`, node for node.
            condition = nonzero = self.emit("G_ICMP:ne", 1, [b, literal(w, 0)])
            if signed:
                minus = self.emit("G_ICMP:eq", 1, [b, literal(w, (1 << w) - 1)])
                fits = self.emit("G_ICMP:ne", 1, [a, literal(w, 1 << (w - 1))])
                condition = self.emit("G_SELECT", 1, [minus, fits, nonzero])
            self.conditions.append(condition)

    def emit(self, op, width, args):
        x = f"%trap{len(self.taken)}"
        while x in self.taken:
            x += "_"
        self.taken.add(x)
        self.rows.append([x, op, [width], args])
        return x

    def under(self, value, width, conditions):
        """`Expr.under`: the value, or poison if one of the conditions does not hold."""
        for c in reversed(conditions):
            value = self.emit("require", width, [c, value])
        return value


def expand(obj, layout, trapping=True, given=0):
    """Write the conditions of each side into the scalar statement. Return it with its layout.

    `trapping` says that the text has the line `undefined division`, and `given` is the number of premises.
    """
    if layout is None:
        widths = {x: w for x, w in obj["inputs"]}
        widths.update((f"{x}.{k}" if k else x, w) for x, _, ws, _ in obj["source"] for k, w in enumerate(ws))
        kinds = [ref[1] if isinstance(ref, list) else widths[ref] for ref, _ in obj["outputs"]]
        layout = dict(inputs=[[x, 1, w] for x, w in obj["inputs"]], outputs=[[1, w] for w in kinds])
    if layout.keys() != {"inputs", "outputs"} or any(n != 1 for n, _ in layout["outputs"]):
        raise Unsupported("division that can trap or premise in a statement with vectors or pointers")
    premises, rest = obj["outputs"][:given], obj["outputs"][given:]
    shapes = layout["outputs"][given:]
    expect(rest and all(w == 1 for _, w in layout["outputs"][:given]) and all(t == literal(1, 1) for _, t in premises),
           "a premise is an i1 value of the source with i1 true on the target")
    taken = {x for x, _ in obj["inputs"]} | {x for side in ("source", "target") for x, *_ in obj[side]}
    source = Side(obj["source"], taken, trapping, [s for s, _ in premises])
    target = Side(obj["target"], taken, trapping)
    expect(not trapping or len(source.conditions) > given or target.conditions, "no division of the statement can trap")
    outputs = [[source.under(s, w, source.conditions), t]
               for (s, t), (_, w) in zip(rest, shapes, strict=True)]
    outputs.append([side.under(literal(1, 1), 1, side.conditions) for side in (source, target)])
    if len(source.rows) > 64 or len(target.rows) > 64 or len(outputs) > 64:
        raise Unsupported("too many instructions")
    layout = dict(layout, outputs=[*shapes, [1, 1]])
    return dict(obj, source=source.rows, target=target.rows, outputs=outputs), layout


def reverse(dag):
    """The statement of the other direction, in the same form.

    `expand` gives the conditions of the source to each source value. In the other direction, the target
    is the source: its values get its conditions, and the values of the old source lose theirs. The result
    keeps the unused nodes. `proof.reverse_dag` removes them.
    """
    nodes = [list(n) for n in dag["nodes"]]
    index = {canonical(n): k for k, n in enumerate(nodes)}

    def conditions(ref):
        found = []
        while ref[0] == "n":
            condition, ref = nodes[ref[1]][2]
            found.append(condition)
        return found

    def width(ref):
        return dag["inputs"][ref[1]] if ref[0] == "in" else ref[1] if ref[0] == "lit" else nodes[ref[1]][1][ref[2]]

    def under(ref, given):
        for c in reversed(given):
            node = ["require", [width(ref)], [c, ref]]
            if (key := canonical(node)) not in index:
                index[key] = len(nodes)
                nodes.append(node)
            ref = ["n", index[key], 0]
        return ref
    *values, (source, target) = dag["outputs"]
    old, new, outputs = conditions(source), conditions(target), []
    for s, t in values:
        for _ in old:
            s = nodes[s[1]][2][1]
        outputs.append([under(t, new), s])
    return dict(dag, nodes=nodes, outputs=[*outputs, [target, source]])
