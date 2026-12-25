"""Little-endian words over signed DIMACS literals. Literal 1 is true."""
from functools import cache
from pathlib import Path
import subprocess


class Unsupported(Exception):
    pass


class Limit(Exception):
    pass


def bits(width, n):
    return tuple(1 if n >> i & 1 else -1 for i in range(width))


def resize(x, width, signed=False):
    return x[:width] + (x[-1] if signed else -1,) * (width - len(x))


def value(model, x):
    return sum(1 << i for i, bit in enumerate(x) if bit in model)


# The bundled CaDiCaL is sequential. Disable preprocessing, lucky phases,
# random decision modes, shuffling, rephasing and both walk modes.
OPTIONS = ("-q", "--plain", "--walk=false", "--walknonstable=false", "--warmup=false", "--lucky=false",
           "--luckyearly=false", "--luckylate=false", "--luckyassumptions=false",
           "--randec=false", "--randecfocused=false", "--randecstable=false",
           "--rephase=0", "--shuffle=false", "--shufflequeue=false", "--shufflescores=false",
           "--shufflerandom=false", "--sweep=false", "--sweeprand=false")


@cache
def solver():
    root = Path(__file__).resolve().parents[1]
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=root,
                                     text=True).strip()
    return str(Path(prefix) / "bin" / "cadical")


class Circuit:
    def __init__(self):
        self.size = 1
        self.gates = {}
        self.clauses = [(1,)]

    def fresh(self):
        if self.size >= 500000:
            raise Limit("circuit size")
        self.size += 1
        return self.size

    def word(self, width):
        if not 1 <= width <= 128:
            raise Unsupported(f"width {width}")
        return tuple(self.fresh() for _ in range(width))

    def both(self, a, b):
        if a == b or b == 1:
            return a
        if a == 1:
            return b
        if a == -1 or b == -1 or a == -b:
            return -1
        key = (a, b) if a < b else (b, a)
        if key not in self.gates:
            z = self.gates[key] = self.fresh()
            self.clauses.extend(((-z, a), (-z, b), (z, -a, -b)))
        return self.gates[key]

    def either(self, a, b):
        return -self.both(-a, -b)

    def mux(self, c, a, b):
        return a if a == b else self.either(self.both(c, a), self.both(-c, b))

    def xor(self, a, b):
        return self.mux(a, -b, b)

    def all(self, xs):
        result = 1
        for x in xs:
            result = self.both(result, x)
        return result

    def any(self, xs):
        return -self.all(-x for x in xs)

    def select(self, c, x, y):
        return tuple(self.mux(c, a, b) for a, b in zip(x, y, strict=True))

    def equal(self, x, y):
        return self.all(-self.xor(a, b) for a, b in zip(x, y, strict=True))

    def less(self, x, y):
        lt = -1
        for a, b in zip(x, y, strict=True):
            lt = self.mux(self.xor(a, b), b, lt)
        return lt

    def add(self, x, y, sub=False, incoming=-1):
        carry = -incoming if sub else incoming
        out = []
        for a, b in zip(x, y, strict=True):
            b = -b if sub else b
            diff = self.xor(a, b)
            out.append(self.xor(diff, carry))
            carry = self.mux(diff, carry, a)
        return tuple(out), -carry if sub else carry

    def negate(self, x):
        return self.add(bits(len(x), 0), x, True)[0]

    def product(self, x, y):
        if all(abs(a) == 1 for a in x):
            x, y = y, x
        out = bits(len(x), 0)
        for k, bit in enumerate(y):
            if bit != -1:
                term = (-1,) * k + tuple(self.both(bit, a) for a in x[:len(x)-k])
                out = self.add(out, term)[0]
        return out

    def shift(self, x, count, right=False, signed=False):
        w = len(x)
        for k, bit in enumerate(count[:(w - 1).bit_length()]):
            n = 1 << k
            shifted = resize(x[n:], w, signed) if right else (-1,) * n + x[:-n]
            x = self.select(bit, shifted, x)
        return x

    def divide(self, x, y, signed):
        """Restoring division. Signed quotients round toward zero."""
        a = self.select(x[-1], self.negate(x), x) if signed else x
        b = self.select(y[-1], self.negate(y), y) if signed else y
        q, rem = [], bits(len(a), 0)
        for bit in reversed(a):
            rem = (bit,) + rem[:-1]
            reduced, borrow = self.add(rem, b, True)
            q.append(-borrow)
            rem = self.select(borrow, rem, reduced)
        quotient = tuple(reversed(q))
        if signed:
            quotient = self.select(self.xor(x[-1], y[-1]), self.negate(quotient), quotient)
            rem = self.select(x[-1], self.negate(rem), rem)
        return self.select(self.any(y), quotient, bits(len(x), 0)), rem

    def solve(self, goal, budget, *, prefer=(), fallback=()):
        """Try preferred subcases in order before the unrestricted obligation."""
        for literals in (prefer, fallback):
            if not literals:
                continue
            from copy import copy
            restricted = copy(self)
            restricted.clauses = self.clauses + [(literal,) for literal in literals]
            try:
                model = restricted.solve(goal, budget)
            except Limit:
                model = None
            if model is not None:
                return model
        if type(budget) is dict:
            budget = budget.get("conflicts", 50000)
        if type(budget) is not int or not 0 < budget <= 2147483647:
            raise Limit("invalid conflict budget")
        self.clauses.append((goal,))
        data = f"p cnf {self.size} {len(self.clauses)}\n" + "".join(
            " ".join(map(str, row)) + " 0\n" for row in self.clauses)
        run = subprocess.run([solver(), *OPTIONS, "-c", str(budget)], input=data,
                             capture_output=True, text=True, env={"LC_ALL": "C"})
        lines = run.stdout.splitlines()
        status = [line for line in lines if line.startswith("s ")]
        if status == ["s UNSATISFIABLE"] and run.returncode == 20:
            return None
        if status != ["s SATISFIABLE"] or run.returncode != 10:
            raise Limit("conflict limit or solver failure")
        literals = [int(x) for row in lines if row.startswith("v ") for x in row.split()[1:]]
        model = set(literals[:-1])
        if (literals[-1:] != [0] or len(model) != self.size or
                {abs(x) for x in model} != set(range(1, self.size + 1)) or
                any(model.isdisjoint(clause) for clause in self.clauses)):
            raise Limit("invalid SAT model")
        return model
