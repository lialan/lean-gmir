"""An interpreter of MIR text with floating-point values, vectors and memory, from LangRef.md and GenericOpcode.md.

It uses nothing of the pipeline: no importer, no lanes as registers, no expansion of a fused access. The host processor
and the C library compute and round (`struct` and `float`), and bf16 has a rounding of its own here. `outcomes` returns each
permitted result of one function from one entry state. A result has the returned registers and the memory together.

A value is an integer (the bits), None for poison, or a tuple of these for a vector. Each operation with a NaN result
makes one choice for each lane (LangRef.md, "Behavior of Floating-Point NaN values"): each sign, and the preferred NaN, or
the payload of an operand, quieted or unchanged. The target-specific NaNs are left out, so an environment without them.
"""
import math
import re
import struct

FIELDS = {"f16": (5, 10), "bf16": (8, 7), "f32": (8, 23), "f64": (11, 52)}
PACK = {"f16": ("<e", "<H"), "f32": ("<f", "<I"), "f64": ("<d", "<Q")}
TYPE = r"<\d+ x \w+>|\w+"
ACCESS = re.compile(rf"(?:(%\w+):_\(({TYPE})\) = )?G_(LOAD|ZEXTLOAD|FPEXTLOAD|STORE|FPTRUNCSTORE) (?:(%\w+)\(({TYPE})\), )?(%\w+)\(p1\) :: "
                    rf"\((?:load|store) \(({TYPE})\)(?:, align (\d+))?, addrspace 1\)")


def width(ty):
    return 64 if ty == "p1" else int(re.search(r"\d+$", ty)[0])


def shape(ty):
    """(number of lanes or None, type of a lane)."""
    m = re.fullmatch(r"<(\d+) x (\w+)>", ty)
    return (int(m[1]), m[2]) if m else (None, ty)


def special(ty, x):
    """"nan", "inf" or None."""
    e, f = FIELDS[ty]
    if x >> f & (1 << e) - 1 != (1 << e) - 1:
        return None
    return "nan" if x & (1 << f) - 1 else "inf"


def number(ty, x):
    if ty == "bf16":
        ty, x = "f32", x << 16
    real, whole = PACK[ty]
    return struct.unpack(real, struct.pack(whole, x))[0]


def rounded(ty, v):
    """The bits of the nearest value, with ties to even."""
    if ty != "bf16":
        real, whole = PACK[ty]
        try:
            return struct.unpack(whole, struct.pack(real, v))[0]
        except OverflowError:
            return struct.unpack(whole, struct.pack(real, math.copysign(math.inf, v)))[0]
    # The upper half of f32, with one rounding. If v is no f32 value, x is the f32 value next to it on the side of zero, and
    # its last bit says that v is above it. So v is never in the middle of two results by mistake.
    x = rounded("f32", v)
    if number("f32", x) != v:
        x = x - (abs(number("f32", x)) > abs(v)) | 1
    return x + 0x7FFF + (x >> 16 & 1) >> 16


def nans(ty, sources):
    """The permitted NaNs of an operation. `sources` has the (type, bits) of each NaN operand."""
    e, f = FIELDS[ty]
    top, quiet = (1 << e) - 1 << f, 1 << f - 1
    found = {top | quiet}
    for source, x in sources:
        g = FIELDS[source][1]
        fraction = x & (1 << g) - 1
        fraction = fraction << f - g if f >= g else fraction >> g - f
        found.add(top | fraction | quiet)
        if fraction:
            found.add(top | fraction)
    return sorted(x | s << e + f for x in found for s in (0, 1))


def results(value):
    """A list denotes NaN alternatives. A tuple is one vector."""
    return value if isinstance(value, list) else (value,)


class Run:
    def __init__(self, inputs, rights):
        self.inputs, self.rights = inputs, rights

    def scalar(self, op, flags, out, types, values, extra):
        """One lane of an operation."""
        if op == "G_SELECT":
            return None if values[0] is None else values[1] if values[0] else values[2]
        if None in values:
            return None
        ty, (x, *rest) = types[0], values
        if ty not in FIELDS:
            return self.integer(op, out, ty, x, *rest)
        sign, y = 1 << width(ty) - 1, rest[0] if rest else None
        found = [(t, v) for t, v in zip(types, values) if special(t, v) == "nan"]
        if "nnan" in flags and found:
            return None
        if op in ("G_FNEG", "G_FABS"):
            return x ^ sign if op == "G_FNEG" else x & ~sign
        if op == "G_FCOPYSIGN":
            return x & ~sign | (y >> width(types[1]) - 1) * sign
        if op in ("G_BITCAST", "G_ZEXT", "G_TRUNC", "COPY"):
            return x % (1 << width(out))
        if op == "G_IS_FPCLASS":
            assert int(extra) in (2, 3)
            quiet = x >> FIELDS[ty][1] - 1 & 1
            return int(bool(found) and (int(extra) == 3 or bool(quiet)))
        if op == "G_FCMP":
            a, b = number(ty, x), number(ty, y)
            return int({"uno": bool(found), "olt": a < b, "ogt": a > b, "ole": a <= b}[extra])
        a = number(ty, x)
        if op in ("G_FPEXT", "G_FPTRUNC"):
            result = a
        else:
            b = number(ty, y)
            # The double result of two f16 or f32 values has more than 2p + 2 bits, so the second rounding changes nothing.
            assert ty != "f64"
            result = {"G_FADD": lambda: a + b, "G_FSUB": lambda: a - b, "G_FMUL": lambda: a * b}[op]()
        if math.isnan(result):
            return None if "nnan" in flags else nans(out, found)
        return rounded(out, result)

    @staticmethod
    def integer(op, out, ty, x, y=None):
        w = width(out)
        return {"COPY": lambda: x, "G_BITCAST": lambda: x, "G_ZEXT": lambda: x, "G_TRUNC": lambda: x, "G_AND": lambda: x & y,
                "G_OR": lambda: x | y, "G_XOR": lambda: x ^ y, "G_PTR_ADD": lambda: x + y, "G_ADD": lambda: x + y,
                "G_LSHR": lambda: x >> y}[op]() % (1 << w)

    def operation(self, text, out, regs):
        """`text` is the right side of a definition of type `out`."""
        flags, op, rest = re.fullmatch(r"((?:\w+ )*?)(COPY|G_\w+)\s*(.*)", text).groups()
        if op == "COPY" and rest.startswith("$"):
            return self.entry(rest, out)
        if op == "G_CONSTANT":
            text = rest.split()[1]
            return int({"true": 1, "false": 0}.get(text, text)) % (1 << width(out))
        if op == "G_FCONSTANT":
            return rounded(out, float(rest.split()[1]))
        reads, last = [], None
        for name, ty in re.findall(rf"(%\w+)(?:\(({TYPE})\))?", rest):
            # The printer writes a type once for each type index. An operand without one has the type of its definition.
            last = regs[name][0]
            assert not ty or ty == last, text
            reads.append(regs[name])
        values = [v for _, v in reads]
        count, lane = shape(out)
        if op == "G_ICMP" and rest.startswith("intpred(eq)"):
            return int(values[0] == values[1])
        if op == "G_BUILD_VECTOR":
            return tuple(values)
        if op == "G_EXTRACT_VECTOR_ELT":
            return None if values[1] is None or values[1] >= len(values[0]) else values[0][values[1]]
        if op == "G_SHUFFLE_VECTOR":
            both = values[0] + values[1]
            return tuple(None if x == "undef" else both[int(x)] for x in re.search(r"shufflemask\((.*)\)", rest)[1].split(", "))
        if op == "G_BITCAST" and shape(reads[0][0])[0] != count:
            n, source = shape(reads[0][0])
            parts = values[0] if n else (values[0],)
            # One poison bit makes each result lane that contains it poison. Both shapes here have one common lane.
            assert not (n and count)
            if None in parts:
                assert not count or set(parts) == {None}
                if not count:
                    return None
                return (None,) * count
            whole = sum(x << k * width(source) for k, x in enumerate(parts))
            return whole if not count else tuple(whole >> k * width(lane) & (1 << width(lane)) - 1 for k in range(count))
        m = re.match(r"\w*pred\((\w+)\)", rest) or re.search(r", (\d+)$", rest)
        types = [shape(t) for t, _ in reads]
        rows = [[v if n is None else v[k] for (n, _), v in zip(types, values)] for k in range(count or 1)]
        if not count:
            return self.scalar(op, flags.split(), lane, [t for _, t in types], rows[0], m and m[1])
        vectors = [()]
        for row in rows:
            values = results(self.scalar(op, flags.split(), lane, [t for _, t in types], row, m and m[1]))
            vectors = [(*v, x) for v in vectors for x in values]
        return vectors

    def entry(self, place, ty):
        x, (count, lane) = self.inputs[place], shape(ty)
        if isinstance(x, tuple):
            assert len(x) == count
            return x
        if count is None:
            return None if x is None else x % (1 << width(ty))
        return tuple(None if x is None else x >> k * width(lane) & (1 << width(lane)) - 1 for k in range(count))

    def access(self, m, regs, cells):
        """One load or store of the complete memory type. Yield each resulting state, or None for undefined behavior."""
        to, out, op, value, ty, base, memory, align = m.groups()
        count, lane = shape(memory)
        w = width(lane) // 8
        size, at = w * (count or 1), regs[base][1]
        if at is None or at % int(align or size) or any(self.rights.get(at + k, 0) < (1 if to else 2) for k in range(size)):
            yield None
            return
        if to:
            row = [cells[at + k] for k in range(size)]
            parts = [row[k * w:k * w + w] for k in range(count or 1)]
            found = [None if None in p else int.from_bytes(bytes(p), "little") for p in parts]
            if op == "FPEXTLOAD":
                found = [self.scalar("G_FPEXT", (), out, [lane], found, None)]
            for x in results(tuple(found) if count else found[0]):
                yield {**regs, to: (out, x)}, cells
            return
        values = regs[value][1] if count else (regs[value][1],)
        stores = (values,)
        if op == "FPTRUNCSTORE":
            stores = ((x,) for x in results(self.scalar("G_FPTRUNC", (), lane, [ty], values, None)))
        for store in stores:
            after = cells.copy()
            for k, x in enumerate(store):
                for n in range(w):
                    after[at + k * w + n] = None if x is None else x >> 8 * n & 255
            yield regs, after

    def run(self, lines, regs, cells, ends):
        """Propagate the result relation of each instruction to its users exactly once per path."""
        if not lines:
            yield tuple(sorted(ends.items())), tuple(sorted(cells.items()))
            return
        line, *rest = lines
        if m := ACCESS.fullmatch(line):
            for state in self.access(m, regs, cells):
                if state is None:
                    yield "undefined"
                else:
                    yield from self.run(rest, *state, ends)
        elif line.startswith("$"):
            place, name = re.match(r"(\$\w+) = COPY (%\w+)", line).groups()
            yield from self.run(rest, regs, cells, {**ends, place: regs[name][1]})
        else:
            name, ty, text = re.fullmatch(rf"(%\w+):_\(({TYPE})\) = (.*)", line).groups()
            for value in results(self.operation(text, ty, regs)):
                yield from self.run(rest, {**regs, name: (ty, value)}, cells, ends)


def outcomes(lines, inputs, cells=(), rights=None):
    """The returned registers and memory of one given entry state."""
    return set(Run(inputs, rights or {}).run(lines, {}, dict(cells), {}))


def flat(value):
    return value if isinstance(value, tuple) else (value,)


def allowed(source, target):
    """One source result permits one target result: all registers and all bytes together."""
    if source == "undefined" or target == "undefined":
        return source == "undefined"
    return all(a == b and all(x is None or x == y for x, y in zip(flat(v), flat(w), strict=True))
               for one, two in zip(source, target) for (a, v), (b, w) in zip(one, two, strict=True))


def refines(old, new, *state):
    """Some source result permits each target result."""
    source, target = outcomes(old, *state), outcomes(new, *state)
    return "undefined" in source or all(any(allowed(s, t) for s in source) for t in target)
