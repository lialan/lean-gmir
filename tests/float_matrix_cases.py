"""The matrix of 29D01: addition, multiplication, comparison with selection, and conversion, for f16 and f32 with 2, 3 and 4
lanes. Each combination has one correct pair (`_p`) and one wrong pair (`_r`), so the matrix has 48 pairs.

The format of a conversion is the format of its result: `convert_f16_3` is `fptrunc <3 x f32> to <3 x f16>`, and
`convert_f32_3` is `fpext <3 x f16> to <3 x f32>`. The new side of a conversion is one conversion for each lane, as
LegalizerHelper::fewerElementsVectorMultiEltType makes it.

The expected results come from LangRef.md and GenericOpcode.md at the model pin, before any run. `BITS` has the pairs without
a choice: `gmir diff` and strict replay. `CHOICES` has the others: tests/RegionFloatMatrix.lean has a theorem with the name
of each one (WAITS FOR 2.6 C2). In each pair of `CHOICES` that is wrong, only the last lane is wrong.
"""
FORMATS, LANES = ("f16", "f32"), (2, 3, 4)
OPERATIONS = ("add", "mul", "compare_select", "convert")
WORD = {"f16": "half", "f32": "float"}
NEGATIVE_ZERO, ZERO, ONE, TWO = "-0.000000e+00", "0.000000e+00", "1.000000e+00", "2.000000e+00"
# The results of a conversion have registers of their own.
RESULT = 8


def registers(first, count):
    return "$" + "_".join(f"vgpr{first + k}" for k in range(count))


def place(ty, n, first):
    """(register, shape of the register) for `<n x ty>`. Three f16 values have one 32-bit register for each lane."""
    if (ty, n) == ("f16", 3):
        return registers(first, 3), "<3 x i32>"
    return registers(first, n if ty == "f32" else n // 2), f"<{n} x {ty}>"


class Body:
    """The lines of one function. `add` returns the name of the new register."""

    def __init__(self):
        self.lines = []

    def add(self, ty, text):
        name = f"%{sum(not x.startswith('$') for x in self.lines)}"
        self.lines.append(f"{name}:_({ty}) = {text}")
        return name

    def read(self, ty, n, first=0):
        register, shape = place(ty, n, first)
        x = self.add(shape, f"COPY {register}")
        if shape != f"<{n} x {ty}>":
            x = self.add("<3 x i16>", f"G_TRUNC {x}(<3 x i32>)")
            x = self.add("<3 x f16>", f"G_BITCAST {x}(<3 x i16>)")
        return x

    def write(self, x, ty, n, first=0):
        register, shape = place(ty, n, first)
        if shape != f"<{n} x {ty}>":
            x = self.add("<3 x i16>", f"G_BITCAST {x}(<3 x f16>)")
            x = self.add("<3 x i32>", f"G_ZEXT {x}(<3 x i16>)")
        self.lines.append(f"{register} = COPY {x}({shape})")
        return self.lines


def same(ty, n):
    b = Body()
    return b.write(b.read(ty, n), ty, n)


def constant(op, ty, n, most, last):
    """`op %0, c` with the constant `last` in the last lane and `most` in the others."""
    b = Body()
    x = b.read(ty, n)
    row = [b.add(ty, f"G_FCONSTANT {WORD[ty]} {t}") for t in (*[most] * (n - 1), last)]
    c = b.add(f"<{n} x {ty}>", "G_BUILD_VECTOR " + ", ".join(f"{r}({ty})" for r in row))
    return b.write(b.add(f"<{n} x {ty}>", f"{op} {x}, {c}"), ty, n)


def selected(ty, n, predicate, swap=False):
    """`select (fcmp predicate x, y), x, y`. `swap` exchanges the operands of the comparison only."""
    b = Body()
    x = b.read(ty, n)
    y = b.read(ty, n, 4)
    one, two = (y, x) if swap else (x, y)
    c = b.add(f"<{n} x i1>", f"G_FCMP floatpred({predicate}), {one}(<{n} x {ty}>), {two}")
    return b.write(b.add(f"<{n} x {ty}>", f"G_SELECT {c}(<{n} x i1>), {x}, {y}"), ty, n)


def converted(ty, n):
    """One conversion of the complete vector."""
    b, source = Body(), other(ty)
    x = b.read(source, n)
    op = "G_FPEXT" if ty == "f32" else "G_FPTRUNC"
    return b.write(b.add(f"<{n} x {ty}>", f"{op} {x}(<{n} x {source}>)"), ty, n, RESULT)


def by_lanes(ty, n, order):
    """The lane `k` of the result is the conversion of the lane `order[k]`."""
    b, source = Body(), other(ty)
    x = b.read(source, n)
    row = []
    for k in order:
        i = b.add("i32", f"G_CONSTANT i32 {k}")
        e = b.add(source, f"G_EXTRACT_VECTOR_ELT {x}(<{n} x {source}>), {i}(i32)")
        row.append(b.add(ty, f"{'G_FPEXT' if ty == 'f32' else 'G_FPTRUNC'} {e}({source})"))
    return b.write(b.add(f"<{n} x {ty}>", "G_BUILD_VECTOR " + ", ".join(f"{r}({ty})" for r in row)), ty, n, RESULT)


def other(ty):
    return "f16" if ty == "f32" else "f32"


def pairs():
    """{name: (operation, format, lanes, old, new, expected)}"""
    found = {}

    def put(op, ty, n, correct, wrong):
        for end, (old, new), want in ("p", correct, True), ("r", wrong, False):
            found[f"{op}_{ty}_{n}_{end}"] = op, ty, n, old, new, want
    for ty in FORMATS:
        for n in LANES:
            # -0 + -0 = -0 and -0 + +0 = +0, so only -0 is the neutral element.
            put("add", ty, n, (constant("G_FADD", ty, n, NEGATIVE_ZERO, NEGATIVE_ZERO), same(ty, n)),
                (constant("G_FADD", ty, n, NEGATIVE_ZERO, ZERO), same(ty, n)))
            put("mul", ty, n, (constant("G_FMUL", ty, n, ONE, ONE), same(ty, n)),
                (constant("G_FMUL", ty, n, ONE, TWO), same(ty, n)))
            # The zeros compare equal, so `ole` selects the other zero.
            put("compare_select", ty, n, (selected(ty, n, "olt"), selected(ty, n, "ogt", swap=True)),
                (selected(ty, n, "olt"), selected(ty, n, "ole")))
            put("convert", ty, n, (converted(ty, n), by_lanes(ty, n, range(n))),
                (converted(ty, n), by_lanes(ty, n, [*range(n - 1), 0])))
    return found


MATRIX = pairs()
CASES = {name: tuple(row[3:]) for name, row in MATRIX.items()}
BITS = {name: CASES[name] for name, row in MATRIX.items() if row[0] == "compare_select"}
CHOICES = {name: CASES[name] for name, row in MATRIX.items() if row[0] != "compare_select"}
GAPS = {}

# The bits of each class of values that 29D01 names, and one input that separates each wrong pair of `CHOICES`.
VALUES = {"f16": {"normal": 0x3C00, "negative zero": 0x8000, "quiet NaN": 0x7E01, "signaling NaN": 0x7C01, "largest": 0x7BFF,
                  "smallest": 0x0001, "infinity": 0xFC00},
          "f32": {"normal": 0x3F800000, "negative zero": 0x80000000, "quiet NaN": 0x7FC00001, "signaling NaN": 0x7F800001,
                  "largest": 0x7F7FFFFF, "smallest": 0x00000001, "infinity": 0xFF800000}}


def source(name):
    """The format of the operand of a pair."""
    op, ty, *_ = MATRIX[name]
    return other(ty) if op == "convert" else ty


def packed(ty, n, lanes, first=0):
    """{register: value} for the bits of the lanes."""
    register, shape = place(ty, n, first)
    w = 32 if "i32" in shape or ty == "f32" else 16
    return {register: sum(x << k * w for k, x in enumerate(lanes))}


def witness(name):
    """The lanes of an operand for which the last lane of the target is wrong."""
    op, _, n, *_ = MATRIX[name]
    ty = source(name)
    one, zero = VALUES[ty]["normal"], VALUES[ty]["negative zero"]
    return [zero] * n if op == "add" else [one] * n if op == "mul" else [*[one] * (n - 1), zero]


def directed(name):
    """Each class of values in each lane. The other lanes and the second operand are normal numbers, then zeros."""
    op, _, n, *_ = MATRIX[name]
    ty = source(name)
    for rest in ("normal", "negative zero"):
        for value in VALUES[ty].values():
            for k in range(n):
                lanes = [value if i == k else VALUES[ty][rest] for i in range(n)]
                found = packed(ty, n, lanes)
                if op == "compare_select":
                    found |= packed(ty, n, [0] * n, 4)
                yield found
