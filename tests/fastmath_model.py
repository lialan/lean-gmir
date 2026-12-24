"""An independent executor for the pairs of fastmath_cases.py (Phase 2.9, C2). It uses no reader, graph or rule of the product.

The functions have one block. The numeric operations and the NaN results come from float_model.py. The flags are the text of
LangRef.md at the model pin:

    nnan, ninf   "If an argument is a nan [+/-Inf], or the result would be a nan [+/-Inf], it produces a poison value instead". A
                 G_SELECT and a conversion of an integer have a result only, and a comparison has arguments only
    nsz          "treat the sign of a zero argument or zero result as insignificant"
    nneg         poison for a negative operand of G_UITOFP
    contract     a product and a sum with the flag are one fused operation
    reassoc      the operands of a chain of sums, or of products, in each order and with each grouping. Each link has the flag
    arcp         a / b is a * (1 / b), a / (b / c) is a * (c / b), and the same from the right to the left

A rewrite changes only the result of its last instruction: an inner result keeps its value for its other users. The tests of `nnan`
and `ninf` read the original values. `afn` has no other result here, because the pin has no text for one. So `verdict` has no
answer for a pair in which the new value needs `afn` or another rewrite: the caller lists these pairs.
"""
import itertools
import re

import float_model as model
import float_reference as ref
from float_model import POISON

FLAGS = "nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc", "nneg", "nofpexcept"
CHAINS = "G_FADD", "G_FMUL"
RESULT_ONLY = "G_SELECT", "G_SITOFP", "G_UITOFP"


def parse(lines):
    """(name or physical register, type, flags, operation, operand names, text after the operation) for each line."""
    found = []
    for line in lines:
        if " = " not in line:
            continue        # The live-ins.
        left, right = line.split(" = ", 1)
        words, flags = right.split(" "), set()
        while words[0] in FLAGS:
            flags.add(words.pop(0))
        code = " ".join(words)
        name, _, ty = left.partition(":_(")
        found.append((name, ty.rstrip(")") or None, flags, words[0], re.findall(r"[%$]\w+", code), code))
    return found


def bit(fmt, x):
    return ref.class_bit(fmt, x)


def forbidden(flags, fmt, values):
    """One of the numbers breaks `nnan` or `ninf`. Class bits: 0 and 1 are the NaNs, 2 and 9 the infinities."""
    bad = ({0, 1} if "nnan" in flags else set()) | ({2, 9} if "ninf" in flags else set())
    return any(x != POISON and bit(fmt, x) in bad for x in values)


def signs(flags, fmt, x):
    """The value and, with `nsz`, the zero of the other sign."""
    sign = 1 << model.FORMATS[fmt][0] - 1
    return [x, x ^ sign] if "nsz" in flags and x != POISON and x % sign == 0 else [x]


def number(op, fmt, xs, target):
    """The results of an operation without a flag."""
    if POISON in xs:
        return [POISON]
    if op in ("G_FNEG", "G_FABS"):
        sign = 1 << model.FORMATS[fmt][0] - 1
        return [xs[0] ^ sign if op == "G_FNEG" else xs[0] % sign]
    if op in model.ARITHMETIC:
        return model.arithmetic(op, fmt, list(xs), target)
    return model.wide(op, fmt, list(xs), target)


def every(op, fmt, sides, target):
    return [z for xs in itertools.product(*sides) for z in number(op, fmt, xs, target)]


class Function:
    def __init__(self, lines):
        self.code = parse(lines)
        self.made = {i[0]: i for i in self.code if i[0].startswith("%")}

    def leaves(self, name, op):
        """The operands of the chain that ends at `name`."""
        _, _, flags, own, args, _ = self.made[name]
        assert own == op and "reassoc" in flags
        return [y for x in args for y in (
            self.leaves(x, op) if x in self.made and self.made[x][3] == op and "reassoc" in self.made[x][2] else [x])]

    def by(self, name, op, flag):
        """The operands of the instruction `op` with the flag that made the value, or None."""
        while name in self.made and self.made[name][3] == "COPY":
            name = self.made[name][4][0]
        i = self.made.get(name)
        return i[4] if i and i[3] == op and flag in i[2] else None

    def rewrites(self, i, regs, target):
        """The results of the other expressions."""
        name, ty, flags, op, args, _ = i
        found = []

        def run(op, *sides):
            return every(op, ty, sides, target)
        one = [ref.encode(ty, 1)] if ty in model.FORMATS else None
        if "contract" in flags and op in ("G_FADD", "G_FSUB"):
            for k, x in enumerate(args):
                if product := self.by(x, "G_FMUL", "contract"):
                    a, b = ([regs[p]] for p in product)
                    c = [regs[args[1 - k]]]
                    if op == "G_FSUB" and k == 0:
                        c = run("G_FNEG", c)
                    if op == "G_FSUB" and k == 1:
                        a = run("G_FNEG", a)
                    found += run("G_FMA", a, b, c)
        if "reassoc" in flags and op in CHAINS and len(leaves := self.leaves(name, op)) > 2:
            assert len(leaves) == 3, "a longer chain has more forms"
            for order in itertools.permutations(leaves):
                a, b, c = ([regs[x]] for x in order)
                found += run(op, run(op, a, b), c) + run(op, a, run(op, b, c))
        if "arcp" in flags and op == "G_FDIV":
            a, b = ([regs[x]] for x in args)
            found += run("G_FMUL", a, run("G_FDIV", one, b))
            if inner := self.by(args[1], "G_FDIV", "arcp"):
                p, q = ([regs[x]] for x in inner)
                found += run("G_FMUL", a, run("G_FDIV", q, p))
        if "arcp" in flags and op == "G_FMUL":
            for k, x in enumerate(args):
                if inner := self.by(x, "G_FDIV", "arcp"):
                    p, q = ([regs[y]] for y in inner)
                    a = [regs[args[1 - k]]]
                    found += run("G_FDIV", a, run("G_FDIV", q, p))
                    if p == one:
                        found += run("G_FDIV", a, q)
        return found

    def results(self, i, regs, target):
        _, ty, flags, op, args, code = i
        xs = [regs[a] for a in args]
        source = self.made[args[0]][1] if args and args[0] in self.made else ty
        if op == "G_SELECT":
            values = [POISON if xs[0] == POISON else xs[1 if xs[0] else 2]]
            return [POISON if forbidden(flags, ty, values) else values[0]] if ty in model.FORMATS else values
        if op == "G_FCONSTANT":
            return [model.constant(*code.split()[1:])]
        if op == "G_CONSTANT":
            text = code.split()[-1]
            return [int(text == "true") if text in ("true", "false") else int(text) % (1 << model.width(ty))]
        if POISON in xs:
            return [POISON]
        if op in ("COPY", "G_BITCAST", "G_ZEXT"):
            return xs
        if op == "G_TRUNC":
            return [xs[0] % (1 << model.width(ty))]
        if op == "G_ANYEXT":
            return [xs[0], xs[0] | (1 << model.width(ty)) - (1 << model.width(source))]
        if op == "G_IS_FPCLASS":
            return [int(code.split(", ")[1]) >> bit(source, xs[0]) & 1]
        if op == "G_FCMP":
            if forbidden(flags, source, xs):
                return [POISON]
            return [int(ref.compare(source, re.search(r"floatpred\((\w+)\)", code)[1], *xs))]
        if op == "G_FCOPYSIGN":
            sign = 1 << model.width(ty) - 1
            values = [xs[0] % sign | (sign if xs[1] >> model.width(self.made[args[1]][1]) - 1 else 0)]
            return [POISON if forbidden(flags, ty, [*xs, *values]) else values[0]]
        if op in ("G_FPEXT", "G_FPTRUNC"):
            if forbidden(flags, source, xs):
                return [POISON]
            return [POISON if forbidden(flags, ty, [z]) else z for x in signs(flags, source, xs[0]) for z in model.convert(source, ty, x, target)]
        if op in ("G_SITOFP", "G_UITOFP"):
            if "nneg" in flags and xs[0] >> model.width(source) - 1:
                return [POISON]
            values = [model.integral(code, op, ty, source, xs)]
            return [POISON if forbidden(flags, ty, [z]) else y for z in values for y in signs(flags, ty, z)]
        # An operation on numbers of one format. `original` has the results that the flags test.
        original = every(op, ty, [[x] for x in xs], target)
        if forbidden(flags, ty, xs):
            return [POISON]
        flipped = every(op, ty, [signs(flags, ty, x) for x in xs], target)
        values = [POISON if forbidden(flags, ty, [z]) else z for z in flipped]
        if all(forbidden(flags, ty, [z]) for z in original):
            return [POISON]
        return values + self.rewrites(i, regs, target)

    def outcomes(self, entry, target):
        found, todo = set(), [(0, dict(entry), {})]
        while todo:
            k, regs, given = todo.pop()
            if k == len(self.code):
                found.add(tuple(given[r] for r in sorted(given)))
                continue
            name, *_ = i = self.code[k]
            for v in set(self.results(i, regs, target)):
                if name.startswith("$"):
                    todo.append((k + 1, regs, {**given, name: v}))
                else:
                    todo.append((k + 1, {**regs, name: v}, given))
        return found


def entries(old):
    """The states of float_model.py. Three operands also have the witnesses of a fusion and of another order."""
    rows = model.entries(old)
    inputs = sorted(rows[0])
    if len(inputs) == 3 and "(f32)" in "\n".join(old):
        for row in ((0x4B800000, 0x3F800000, 0xCB800000), (0x3F800001, 0x3F7FFFFE, 0xBF800000), (0x7F7FFFFF, 0x7F7FFFFF, 0xFF7FFFFF)):
            rows.append(dict(zip(inputs, row)))
    return rows


def verdict(old, new):
    """As `float_model.verdict`. A rewrite of the new side needs a permission of the old side, so both sides have their rewrites."""
    a, b = Function(old), Function(new)
    states = entries(old)
    answers = {all(model.permits(a.outcomes(e, t), b.outcomes(e, t)) for e in states) for t in model.TARGETS}
    return {(True,): "PROVED", (False,): "REFUTED"}.get(tuple(answers))
