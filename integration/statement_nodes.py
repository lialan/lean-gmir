"""First-use numbering of scalar DAGs exchanged with Lean."""


def _key(node):
    # References are flat triples (input, literal or numbered result).
    op, widths, args = node
    return op, tuple(widths), tuple(map(tuple, args))


class NodeTable:
    """Intern operations, never result slots. Existing node numbers stay valid."""

    def __init__(self, nodes=()):
        self.nodes = list(nodes)
        self._indices = {}
        for i, node in enumerate(self.nodes):
            self._indices.setdefault(_key(node), i)

    def intern(self, node):
        key = _key(node)
        i = self._indices.setdefault(key, len(self.nodes))
        if i == len(self.nodes):
            self.nodes.append(node)
        return i

    def ref(self, op, widths, operands, slot=0):
        return ["n", self.intern([op, widths, operands]), slot]

    def guarded(self, value, width, guards):
        for guard in reversed(guards):
            value = self.ref("require", [width], [guard, value])
        return value
