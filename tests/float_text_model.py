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


class Run:
    """One execution. `script` gives the first choices, and `sizes` records the number of options of each one."""

    def __init__(self, script):
        self.script, self.sizes = script, []

    def choose(self, options):
        k = self.script[len(self.sizes)] if len(self.sizes) < len(self.script) else 0
        self.sizes.append(len(options))
        return options[k]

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
            return None if "nnan" in flags else self.choose(nans(out, found))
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
        found = tuple(self.scalar(op, flags.split(), lane, [t for _, t in types], row, m and m[1]) for row in rows)
        return found if count else found[0]

    def entry(self, place, ty):
        x, (count, lane) = self.inputs[place], shape(ty)
        if isinstance(x, tuple):
            assert len(x) == count
            return x
        if count is None:
            return None if x is None else x % (1 << width(ty))
        return tuple(None if x is None else x >> k * width(lane) & (1 << width(lane)) - 1 for k in range(count))

    def access(self, m, regs):
        """One load or store of the complete memory type. Return False for undefined behavior."""
        to, out, op, value, ty, base, memory, align = m.groups()
        count, lane = shape(memory)
        w = width(lane) // 8
        size, at = w * (count or 1), regs[base][1]
        if at is None or at % int(align or size) or any(self.rights.get(at + k, 0) < (1 if to else 2) for k in range(size)):
            return False
        if to:
            row = [self.cells[at + k] for k in range(size)]
            parts = [row[k * w:k * w + w] for k in range(count or 1)]
            found = [None if None in p else int.from_bytes(bytes(p), "little") for p in parts]
            if op == "FPEXTLOAD":
                found = [self.scalar("G_FPEXT", (), out, [lane], found, None)]
            regs[to] = out, tuple(found) if count else found[0]
            return True
        values = regs[value][1] if count else (regs[value][1],)
        if op == "FPTRUNCSTORE":
            values = [self.scalar("G_FPTRUNC", (), lane, [ty], values, None)]
        for k, x in enumerate(values):
            for n in range(w):
                self.cells[at + k * w + n] = None if x is None else x >> 8 * n & 255
        return True

    def run(self, lines, inputs, cells, rights):
        """(returned registers, memory), or "undefined"."""
        self.inputs, self.cells, self.rights = inputs, dict(cells), rights
        regs, ends = {}, {}
        for line in lines:
            if m := ACCESS.fullmatch(line):
                if not self.access(m, regs):
                    return "undefined"
            elif line.startswith("$"):
                place, name = re.match(r"(\$\w+) = COPY (%\w+)", line).groups()
                ends[place] = regs[name][1]
            else:
                name, ty, text = re.fullmatch(rf"(%\w+):_\(({TYPE})\) = (.*)", line).groups()
                regs[name] = ty, self.operation(text, ty, regs)
        return tuple(sorted(ends.items())), tuple(sorted(self.cells.items()))


def outcomes(lines, inputs, cells=(), rights=None, limit=20000):
    """The set of all results from one entry state: each sequence of choices once."""
    found, script = set(), []
    for _ in range(limit):
        run = Run(script)
        found.add(run.run(lines, inputs, dict(cells), rights or {}))
        script = script + [0] * (len(run.sizes) - len(script))
        while script and script[-1] + 1 >= run.sizes[len(script) - 1]:
            script.pop()
        if not script:
            return found
        script[-1] += 1
    raise AssertionError("too many choices")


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


# Zeros, a small and a large number, a tie, infinities, and quiet and signaling NaNs of each format.
CORNERS = {16: [0, 0x8000, 0x3C00, 0x3F80, 0x0001, 0x7BFF, 0x7C00, 0xFC00, 0x7C01, 0xFE01, 0x7F81, 0x7FC1, 0xFF80],
           32: [0, 1 << 31, 0x3F800000, 0x3F801000, 0x477FF000, 0x7F800000, 0x7F800001, 0xFFC00001, 0x7FA00000, 0x33000001]}
CORNERS[64] = [0, 1 << 63, 0x3FF0000000000000, 0x3FF0020000400000, 0x3FF0020000000000, 0x7FF0000000000000, 0x7FF0000000000001,
               0xFFF8000000000001, 0x40EFFE0000000000]


def inputs(lines, rng, count):
    """Entry values for each register that `lines` reads as a number: one for each lane, a corner, random or poison."""
    places = {p: shape(t) for t, p in re.findall(rf"%\w+:_\(({TYPE})\) = COPY (\$\w+)", "\n".join(lines)) if t != "p1"}
    for _ in range(count):
        found = {}
        # Often the registers share a few values, so that a comparison sees equal operands and both zeros.
        few = rng.random() < 0.5
        pool = {w: rng.sample(row, 2) + row[:2] if few else row for w, row in CORNERS.items()}
        for place, (n, lane) in places.items():
            size = width(lane) * (n or 1)
            # A 32-bit register can hold a 16-bit value (`G_TRUNC`), so its low half has the corners of 16 bits sometimes.
            w = rng.choice([x for x in (16, 32, 64) if x <= width(lane)])
            row = [rng.getrandbits(w) if not few and rng.random() < 0.3 else rng.choice(pool[w]) for _ in range(size // w)]
            value = sum(x << k * w for k, x in enumerate(row))
            parts = tuple(value >> k * width(lane) & (1 << width(lane)) - 1 for k in range(n or 1))
            # The contract covers each entry state, also one with a poison register or a poison lane.
            parts = tuple(None if rng.random() < 0.06 else x for x in parts)
            found[place] = parts if n else parts[0]
        yield found


def states(lines, rng, count):
    """Entry states with memory at `$vgpr2_vgpr3` and `$vgpr4_vgpr5`. The two ranges are equal sometimes."""
    for values in inputs(lines, rng, count):
        source, result = rng.choice([(0x1000, 0x2000), (0x1000, 0x1000), (0x1002, 0x2000), (0x1000, 0x2002)])
        rights, cells = {}, {}
        for base, level in (source, 1), (result, 2):
            size = rng.choice([2, 4, 4, 8])
            row = [rng.choice(CORNERS[16]) for _ in range(4)]
            for k in range(8):
                cells[base + k] = None if rng.random() < 0.02 else row[k // 2] >> 8 * (k % 2) & 255
                if k < size:
                    rights[base + k] = max(level, rights.get(base + k, 0))
        yield {**values, "$vgpr2_vgpr3": source, "$vgpr4_vgpr5": result}, tuple(cells.items()), rights
