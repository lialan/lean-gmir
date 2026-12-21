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
"""
from mir import UNDEFINED as HEADER, Unsupported, expect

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

    def __init__(self, statements, taken):
        self.taken, self.rows, self.conditions = taken, [], []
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


def expand(obj, layout):
    """Write the conditions of each side into the scalar statement. Return it with its layout."""
    if layout is None:
        widths = {x: w for x, w in obj["inputs"]}
        widths.update((f"{x}.{k}" if k else x, w) for x, _, ws, _ in obj["source"] for k, w in enumerate(ws))
        kinds = [ref[1] if isinstance(ref, list) else widths[ref] for ref, _ in obj["outputs"]]
        layout = dict(inputs=[[x, 1, w] for x, w in obj["inputs"]], outputs=[[1, w] for w in kinds])
    if layout.keys() != {"inputs", "outputs"} or any(n != 1 for n, _ in layout["outputs"]):
        raise Unsupported("division that can trap in a statement with vectors or pointers")
    taken = {x for x, _ in obj["inputs"]} | {x for side in ("source", "target") for x, *_ in obj[side]}
    source, target = Side(obj["source"], taken), Side(obj["target"], taken)
    expect(source.conditions or target.conditions, "no division of the statement can trap")
    outputs = [[source.under(s, w, source.conditions), t]
               for (s, t), (_, w) in zip(obj["outputs"], layout["outputs"], strict=True)]
    outputs.append([side.under(literal(1, 1), 1, side.conditions) for side in (source, target)])
    if len(source.rows) > 64 or len(target.rows) > 64 or len(outputs) > 64:
        raise Unsupported("too many instructions")
    layout = dict(layout, outputs=[*layout["outputs"], [1, 1]])
    return dict(obj, source=source.rows, target=target.rows, outputs=outputs), layout
