"""Bounded unsigned reductions over one vector load, before AArch64 selection.

Track exact lane ownership through regrouping. A scalar sum is represented
modulo its accumulator width. Widening a wrapped sum before adding more
terms is deliberately outside this model.
"""
import re

from mir import REGISTER, bindings
from slices import USE
from worker import require


def wide_load(lines):
    return any(int(m[1]) > 64 for line in lines
               if (m := re.search(r" = G_LOAD .* :: \(load \(<([1-9]\d{1,2}) x i8>\)", line)))


def summary(lines):
    require(7 <= len(lines) <= 512 and re.fullmatch(r"bb\.\d+:", lines[0])
            and lines[1] == "liveins: $x0" and lines[-1] == "RET_ReallyLR implicit $w0",
            "expected one unsigned reduction block")
    ptr = re.fullmatch(rf"({REGISTER}):_\(p0\) = COPY \$x0", lines[2])
    src = re.fullmatch(rf"({REGISTER}):_\((<([1-9]\d{{1,2}}) x i8>)\) = G_LOAD ({REGISTER})\(p0\)"
                       r" :: \(load \(\2\), align 1\)", lines[3])
    require(ptr and src and ptr[1] == src[4] and ptr[1] != src[1], "expected one byte-vector load")
    n = int(src[3])
    require(64 < n <= 512, "unsupported reduction length")
    # Entry = printed type, kind, original lane indices, modulo width.
    values = {src[1]: (src[2], "vector", tuple(range(n)), 8)}

    def operand(text):
        m = USE.fullmatch(text)
        require(m and m[1] in values, "unknown reduction operand")
        item = values[m[1]]
        require(m[2] in (None, item[0]), "mistyped reduction operand")
        return item

    for line in lines[4:-2]:
        lhs, _, rhs = line.partition(" = ")
        defs = bindings(lhs)
        op, _, rest = rhs.partition(" ")
        operands = [] if op == "G_CONSTANT" else [operand(x) for x in rest.split(", ")]
        require(operands or rhs == "G_CONSTANT i64 0", "expected lane zero")
        if op == "G_UNMERGE_VALUES":
            require(len(operands) == 1 and operands[0][0] == src[2] and len(defs)*4 == n
                    and all(t == "<4 x i8>" for _, t in defs), "invalid reduction split")
            indices = operands[0][2]
            parts = [("vector", indices[i:i+4], 8) for i in range(0, n, 4)]
        else:
            require(len(defs) == 1, "expected one reduction result")
            ty = defs[0][1]
            if not operands:
                require(ty == "i64", "expected i64 index")
                parts = [("zero", (), 64)]
            else:
                parts = [step(op, ty, operands)]
        for (name, ty), part in zip(defs, parts, strict=True):
            require(name not in values and name != ptr[1], "duplicate reduction result")
            values[name] = (ty, *part)
    out = re.fullmatch(r"\$w0 = COPY (.+)", lines[-2])
    require(out, "expected w0 reduction result")
    ty, kind, indices, width = operand(out[1])
    require(ty == "i32" and kind == "sum" and sorted(indices) == list(range(n)),
            "expected each loaded lane exactly once")
    return n, width


def step(op, ty, args):
    t, kind, lanes, w = args[0]
    if op == "G_CONCAT_VECTORS":
        require(len(args) == 4 and ty == "<16 x i8>" and all(a[0] == "<4 x i8>" for a in args),
                "invalid byte regrouping")
        return "vector", sum((a[2] for a in args), ()), 8
    if op == "G_ADD":
        require(len(args) == 2 and ty == t == args[1][0] and kind == args[1][1] == "sum"
                and w == args[1][3] and ty == f"i{w}", "mixed accumulator widths")
        require(len(lanes) + len(args[1][2]) <= 512, "reduction too large")
        return "sum", lanes + args[1][2], w
    if op == "G_EXTRACT_VECTOR_ELT":
        require(kind == "low" and len(args) == 2 and args[1][1] == "zero" and ty == "i32",
                "expected UADDLV lane zero")
        return "sum", lanes, 32
    require(len(args) == 1, "unexpected reduction arity")
    if op == "G_ZEXT" and kind == "vector":
        require(w == 8 and ty in (f"<{len(lanes)} x i16>", f"<{len(lanes)} x i32>"),
                "invalid vector extension")
        return "vector", lanes, 16 if ty.endswith("i16>") else 32
    if op == "G_VECREDUCE_ADD":
        require(kind == "vector" and ty == f"i{w}", "invalid reduction type")
        return "sum", lanes, w
    if op == "G_UADDLV":
        require(kind == "vector" and t in ("<16 x i8>", "<8 x i8>", "<4 x i16>", "<8 x i16>")
                and ty == "<4 x i32>", "unsupported UADDLV form")
        return "low", lanes, 32
    if op == "G_TRUNC":
        require(kind == "sum" and t == "i32" and ty == "i16", "unsupported partial sum")
        return "sum", lanes, 16
    require(op == "G_ZEXT" and kind == "sum" and t == "i16" and ty == "i32",
            "unsupported reduction operation")
    return "sum", lanes, w


def compare(left, right):
    n, a = summary(left)
    m, b = summary(right)
    require(n == m, "different reduction footprints")
    bound = n * 255
    info = dict(scope="unsigned sum of a common defined byte-vector load", lanes=n,
                maxSum=bound, sourceBits=a, targetBits=b)
    if left == right:
        return dict(status="NO_GMIR_CHANGE", boundary=info)

    def result(bits):
        if bits == 32:
            return "ret %sum\n"
        return "%low:_(i16) = G_TRUNC %sum\n%out:_(i32) = G_ZEXT %low\nret %out\n"

    # Every integer in [0, 255*n] occurs. Fill successive bytes with 255,
    # then one remainder and zeros. A counterexample is therefore realizable.
    text = f"inputs %sum:_(i32)\npre urange(%sum, 0, {bound})\n" + result(a) + "=>\n" + result(b)
    return dict(status="SLICE_PENDING", boundary=info, obligation=text)
