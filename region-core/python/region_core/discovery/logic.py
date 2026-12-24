"""Bit-vector implications for the abstract IR using reduced ordered BDDs.

Order word bits low to high, interleaving registers for carry propagation.
These decisions only select proof obligations. Lean checks their coverage.
"""
from .modular import W


class Limit(Exception):
    """The symbolic search budget ran out."""


class Logic:
    def __init__(self, limit):
        self.limit = limit
        self.nodes = [None, None]
        self.unique = {}
        self.cache = {}
        self.variables = {}
        self.reads = {}

    def node(self, key, left, right):
        if left == right:
            return left
        triple = key, left, right
        if triple not in self.unique:
            if len(self.nodes) >= self.limit:
                raise Limit("nodes")
            self.unique[triple] = len(self.nodes)
            self.nodes.append(triple)
        return self.unique[triple]

    def ite(self, c, y, n):
        if not c or y == n:
            return n
        if c == 1:
            return y
        if y == 1 and not n:
            return c
        args = c, y, n
        if args not in self.cache:
            top = min(self.nodes[x][0] for x in args if x > 1)

            def branch(i):
                return self.ite(*(self.nodes[x][i] if x > 1 and self.nodes[x][0] == top else x for x in args))
            self.cache[args] = self.node(top, branch(1), branch(2))
        return self.cache[args]

    def both(self, x, y):
        return self.ite(x, y, 0)

    def either(self, x, y):
        return self.ite(x, 1, y)

    def neg(self, x):
        return self.ite(x, 0, 1)

    def xor(self, x, y):
        return self.ite(x, self.neg(y), y)

    def word(self, name, width=W):
        if name not in self.variables:
            index = len(self.variables)
            self.variables[name] = tuple(self.node((i if width > 1 else -1, index), 0, 1) for i in range(width))
        return self.variables[name]

    def constant(self, k, width=W):
        return tuple(k >> i & 1 for i in range(width))

    def equal(self, a, b):
        eq = 1
        for x, y in zip(a, b, strict=True):
            eq = self.ite(self.xor(x, y), 0, eq)
        return eq

    def same(self, a, b):
        # A memory consists of a base symbol and writes. Identical bases
        # with pointwise equal address/value pairs suffice for frame equality.
        if not isinstance(a[0], str):
            return self.equal(a, b)
        if a[0] != b[0] or len(a[1]) != len(b[1]):
            return 0
        eq = 1
        for (x, v), (y, w) in zip(a[1], b[1]):
            eq = self.both(eq, self.both(self.equal(x, y), self.equal(v, w)))
        return eq

    def le(self, a, b):
        le = 1
        for x, y in zip(a, b, strict=True):
            le = self.ite(self.xor(x, y), y, le)
        return le

    def select(self, cond, yes, no):
        return tuple(self.ite(cond, x, y) for x, y in zip(yes, no, strict=True))

    def load(self, memory, address):
        base, writes = memory
        reads = self.reads.setdefault(base, {})
        if address not in reads:
            value = self.word((base, address))
            for addr, other in reads.items():
                value = self.select(self.equal(address, addr), other, value)
            reads[address] = value
        result = reads[address]
        for addr, value in writes:
            result = self.select(self.equal(address, addr), value, result)
        return result

    def expr(self, e, env, width=W):
        op = e[0]
        if op == "c":
            return self.constant(e[1], width)
        if op in ("o", "n"):
            if isinstance(e[1], tuple):
                return self.load(env[op, "mem"], env[op, e[1][1]])
            return env[e]
        a = self.expr(e[1], env, width)
        if op == "bnot":
            return (self.neg(a[0]),)
        b = self.expr(e[2], env, width)
        if op == "eq":
            return (self.equal(a, b),)
        if op == "load":
            return self.load(a, b)
        if op == "store":
            return a[0], (*a[1], (b, self.expr(e[3], env)))
        if op == "sel":
            return self.select(a[0], b, self.expr(e[3], env))
        if op in ("and", "band", "xor"):
            f = self.xor if op == "xor" else self.both
            return tuple(f(x, y) for x, y in zip(a, b, strict=True))
        if op not in ("add", "sub"):
            raise ValueError(op)
        carry, out = int(op == "sub"), []
        for x, y in zip(a, b, strict=True):
            if op == "sub":
                y = self.neg(y)
            diff = self.xor(x, y)
            out.append(self.xor(diff, carry))
            carry = self.ite(diff, carry, x)
        return tuple(out)

    def atom(self, a, env):
        if a[0] == "guarded":
            return self.ite(self.atom(a[1], env), self.atom(a[2], env), 1)
        if a[0] == "frame":
            return self.same(env["o", a[1]], env["n", a[2]])
        x, y = (self.expr(t, env, a[1]) for t in a[2:])
        if a[0] == "natle":
            return self.le(x, y)
        eq = self.equal(x, y)
        return eq if a[0] == "eq" else self.neg(eq)

    def model(self, constraint):
        """Read a satisfying path of a nonempty diagram. Unconstrained bits are zero."""
        if not constraint:
            raise ValueError("empty diagram")
        high = set()
        while constraint > 1:
            key, lo, hi = self.nodes[constraint]
            if not lo:
                high.add(key)
            constraint = lo or hi

        def bit(root):
            while root > 1:
                key, lo, hi = self.nodes[root]
                root = hi if key in high else lo
            return root

        def read(bits):
            return sum(bit(b) << i for i, b in enumerate(bits))
        return read

    def cubes(self, guard):
        """Disjoint implicants of a Boolean expression over mask registers."""
        names = {self.nodes[v[0]][0]: k for k, v in self.variables.items() if len(v) == 1}

        def visit(root, path):
            if root == 1:
                yield path
            elif root:
                key, lo, hi = self.nodes[root]
                yield from visit(lo, (*path, (names[key], 0)))
                yield from visit(hi, (*path, (names[key], 1)))
        yield from visit(guard, ())
