"""MIR pairs for each mandatory access form of Phase 2.8, in each address space and with each width.

Each form has a correct change and a wrong change: for each space and each width with the natural alignment, and for each width in space 1 with a weaker
alignment. The expectations are those of the registry, written before the first run. test_widths.py compares the table with the
registry, so a form, a space or a width without a proof or without a refutation is an error. The first run changed the store
before each bulk operation (ACCESS): with a store to the source of the copy, 16 correct pairs had no verdict. The pairs
`copy_known_source` and `move_known_source` of bulk_cases.py keep that shape.

A name is FORM_wWIDTH_pSPACE, with `weak` for the weaker alignment, and `_wrong` for the wrong change. The short forms are those of
store_cases.py and bulk_cases.py.

`module` writes kernels. The private memory of a kernel ends with it, so a difference in its final private memory only is OPEN. The
same pair with `_function` in its name is an ordinary function, and there the difference is an observation.
"""
import re

import bulk_cases
import store_cases
from flag_cases import OPEN, PROVED, REFUTED

# A pointer of each space: an input of the function.
POINTER = {1: "%p", 3: "%l", 4: "%c", 5: "%z"}
READ, WRITE = (1, 3, 4, 5), (1, 3, 5)
# An operation of length 0 is no access, and a function without an access has no observation. So each side has this store.
ACCESS = "store i32 %y, %l\n"
# The end of the name of a pair that is no kernel.
FUNCTION = "_function"


def cells(spaces, widths, weak="align 1"):
    """(part of the name, space, width, flags of the access)."""
    for space in spaces:
        for w in widths:
            yield f"w{w}_p{space}", space, w, ""
    if 1 in spaces:
        for w in widths:
            if w > 1:
                yield f"w{w}_p1_weak", 1, w, ", " + weak


def loads():
    found = {}

    def pair(name, old, new, wrong, ty):
        # `wrong` is a target for `old`, or a pair of its own.
        source, target = wrong if isinstance(wrong, tuple) else (old, wrong)
        found[name] = store_cases.lines(old, "%r", ty), store_cases.lines(new, "%r", ty), PROVED
        found[name + "_wrong"] = store_cases.lines(source, "%r", ty), store_cases.lines(target, "%r", ty), REFUTED

    for tag, space, w, flags in cells(READ, (1, 2, 4, 8)):
        p, ty = POINTER[space], f"i{8 * w}"
        two = f"%a = load {ty} {p}{flags}\n%b = load {ty} {p}{flags}\n%r:_({ty}) = G_AND %a, %b"
        pair("load_scalar_" + tag, two, f"%a = load {ty} {p}{flags}\n%r:_({ty}) = G_AND %a, %a",
             f"%g = {p} + {w}\n%a = load {ty} %g{flags}\n%r:_({ty}) = G_AND %a, %a", ty)
    for bits, widths in ((32, (1, 2)), (16, (1,)), (64, (1, 2, 4))):
        ty = f"i{bits}"
        for tag, space, w, flags in cells(READ, widths):
            p, small, name = POINTER[space], f"s{8 * w}", f"_s{bits}_{tag}"
            read = "%r = {0}load " + f"{ty} {small} {p}{flags}"
            # The high bits have no rule. A counterexample needs a reader that ignores them.
            low = f"%v = load {ty} {small} {p}{flags}\n%r = and {ty} %v, 255"
            other = f"%g = {p} + {w}\n%v = zload {ty} {small} %g{flags}\n%r = and {ty} %v, 255"
            target = read.format("z")
            if bits == 64:
                # A load of the complete memory type and an extension, or an extending load to s32 and an extension.
                load = "%a = " + (f"load i32 {p}" if w == 4 else "{0}load " + f"i32 {small} {p}") + flags + "\n"
                target = load.format("") + "%r = anyext i64 %a"
            pair("load_anyext" + name, read.format(""), target, (low, other), ty)
            for kind, back in (("z", f"%r = and {ty} %a, {(1 << 8 * w) - 1}"), ("s", f"%r = inreg {ty} %a, {8 * w}")):
                extended = read.format(kind).replace("%r", "%a") + "\n" + back
                new = read.format(kind)
                if bits == 64:
                    new = load.format(kind) + f"%r = {kind}ext i64 %a"
                pair(f"{kind}extload" + name, extended, new, read.format("s" if kind == "z" else "z"), ty)
    for shape in ("4 i32", "2 i64"):
        n, ty = shape.split()
        size = 16 // int(n)
        for tag, space, w, flags in cells(READ, (16,), "align 4"):
            p = POINTER[space]
            lane = "%v = vload {0} {1}{2}\n%k = {3} i32\n%r:_({4}) = G_EXTRACT_VECTOR_ELT %v(<{5} x {4}>), %k(i32)"
            old, wrong = (lane.format(shape, p, flags, k, ty, n) for k in (1, 0))
            pair(f"load_vector_{ty}_{tag}", old, f"%g = {p} + {size}\n%r = load {ty} %g{flags}", wrong, ty)
    return found


def stores():
    found = {}

    def pair(name, old, new, wrong):
        for more, target, expected in (("", new, PROVED), ("_wrong", wrong, REFUTED)):
            found[name + more] = store_cases.lines(old, None), store_cases.lines(target, None), expected

    def value(name, ty, start):
        return {"i32": f"{name}:_(i32) = COPY {start}\n", "i64": f"{name} = zext i64 {start}\n"}.get(ty, f"{name} = trunc {ty} {start}\n")
    for tag, space, w, flags in cells(WRITE, (1, 2, 4, 8)):
        p, ty = POINTER[space], f"i{8 * w}"
        both = value("%v", ty, "%x") + value("%w", ty, "%y")
        one = f"store {ty} %v, {p}{flags}"
        pair("store_scalar_" + tag, both + one + "\n" + one, both + one, both + one.replace("%v", "%w"))
        if space == 5:
            name = f"store_scalar_{tag}_wrong"
            source, target, _ = found[name]
            found[name], found[name + FUNCTION] = (source, target, OPEN), (source, target, REFUTED)
    for bits, widths in ((32, (1, 2)), (16, (1,)), (64, (1, 2, 4))):
        ty = f"i{bits}"
        for tag, space, w, flags in cells(WRITE, widths):
            start = value("%v", ty, "%x")
            narrow = f"tstore {ty} s{8 * w} {{0}}, {POINTER[space]}{flags}"
            masked = start + f"%m = and {ty} %v, {(1 << 8 * w) - 1}\n" + narrow.format("%m")
            # The complete register has more bytes than the old side can write.
            complete = start + f"store {ty} %v, {POINTER[space]}, align {w if not flags else 1}"
            pair(f"store_trunc_s{bits}_{tag}", masked, start + narrow.format("%v"), complete)
    for shape in ("4 i32", "2 i64"):
        n, ty = shape.split()
        for tag, space, w, flags in cells(WRITE, (16,), "align 4"):
            items = ["%d", "%e"] * (int(n) // 2)
            start = value("%d", ty, "%x") + value("%e", ty, "%y") + "%v = vec {0} {1}\n".format(ty, ", ".join(items))
            swap = "%w = vec {0} {1}\n".format(ty, ", ".join(items[::-1]))
            write = f"vstore {shape} {{0}}, {POINTER[space]}{flags}\n"
            again = f"%u = vload {shape} {POINTER[space]}{flags}\n" + write.format("%u")
            pair(f"store_vector_{ty}_{tag}", start + write.format("%v") + again, start + write.format("%v"), start + swap + write.format("%w"))
    return found


def bulk():
    found = {}

    def pair(name, old, new, wrong):
        for more, target, expected in (("", new, PROVED), ("_wrong", wrong, REFUTED)):
            found[name + more] = tuple(bulk_cases.lines(ACCESS + x, None) for x in (old, target)) + (expected,)

    for kind, spaces in (("copy", READ), ("move", READ), ("fill", WRITE)):
        for tag, space, n, flags in cells(spaces, (0, 1, 4, 8, 16)):
            # One pointer has the space of the row. The other one is global.
            dst, src = ("%p", POINTER[space]) if space == 4 else (POINTER[space], "%q")
            align = 1 if flags or n < 4 else 4
            if kind == "fill":
                head = "%b = 90 i8\n"
                op, long = (head + f"fill {k} %b, {dst}, align {align}" for k in (n, n + 1))
                parts = [f"store i8 %b, {dst}"] if n == 1 else ["%w = 1515870810"] * (n > 0)
                for k in range(n // 4):
                    parts += [f"%d{k} = {dst} + {4 * k}"] * (k > 0) + [f"store i32 %w, {f'%d{k}' if k else dst}, align {align}"]
                pair(f"fill_{tag}", op, head + "\n".join(parts), long)
                continue
            op, long = (f"{kind} {k} {dst}, {src}, align {align} {align}" for k in (n, n + 1))
            if n < 4:
                parts = f"%b = load i8 {src}\nstore i8 %b, {dst}" * n
            else:
                parts = bulk_cases.words(n // 4, dst, src, align)
                if kind == "move":
                    rows = parts.splitlines()
                    parts = "\n".join([x for x in rows if "store" not in x] + [x for x in rows if "store" in x])
            pair(f"{kind}_{tag}", op, parts, long)
    return found


def module(functions):
    """store_cases.module, where a function with the name end FUNCTION is no kernel."""
    text = store_cases.module(functions)
    for name in functions:
        if name.endswith(FUNCTION):
            head = f"  define amdgpu_kernel void @{name}() "
            assert text.count(head) == 1, name
            text = text.replace(head, head.replace("amdgpu_kernel ", ""))
    return text


def build():
    return {**loads(), **stores(), **bulk()}


ID = {"loads.scalar": ("load_scalar_*", "load_vector_*"), "loads.any": ("load_anyext_*",), "loads.zero": ("zextload_*",),
      "loads.sign": ("sextload_*",), "stores": ("store_*",), "copies": ("copy_*",), "moves": ("move_*",), "fills": ("fill_*",)}


# The registry row of an access. `PLAIN` has the opcodes without a type.
SCALAR = re.compile(r"(?:%\w+:_\(i(\d+)\) = )?(G_(?:ZEXT|SEXT)?LOAD|G_STORE) (?:%\w+\(i(\d+)\), )?%\w+\(p\d\) :: \(\w+ \(s(\d+)\)(.*)\)")
VECTOR = re.compile(r"(?:%\w+:_\((<\d x i\d+>)\) = )?(G_LOAD|G_STORE) (?:%\w+\((<\d x i\d+>)\), )?%\w+\(p\d\) :: \(\w+ \(<\d x s\d+>\)(.*)\)")
BULK = re.compile(r"(G_MEMCPY|G_MEMMOVE|G_MEMSET)(?:_INLINE)? .*?(%\w+)\(i\d+\)(?:, 0)? :: \((.*)\)")


def rows(lines):
    """Each (form of the registry, space, width, alignment is natural) that a function has. This reads the MIR text only."""
    lengths, found = {}, set()
    for x in lines:
        if m := re.fullmatch(r"(%\w+):_\(i\d+\) = G_CONSTANT i\d+ (\d+)", x):
            lengths[m[1]] = int(m[2])

    def place(text):
        space, align = re.search(r"addrspace (\d)", text), re.search(r"align (\d+)", text)
        return int(space[1]) if space else 0, int(align[1]) if align else None
    for x in lines:
        if m := SCALAR.fullmatch(x):
            bits, size, (space, align) = int(m[1] or m[3]), int(m[4]) // 8, place(m[5])
            kind = "store" if m[2] == "G_STORE" else "load" if m[2] == "G_LOAD" else "extload"
            more = {32: "", 16: "-s16", 64: "-s64"}
            name = kind + "-scalar" if bits == 8 * size else f"extload-s{bits}" if kind == "extload" else \
                dict(load="load-anyext", store="store-trunc")[kind] + more[bits]
            found.add((name, space, size, align in (None, size)))
        elif m := VECTOR.fullmatch(x):
            if (m[1] or m[3]) in ("<4 x i32>", "<2 x i64>"):
                space, align = place(m[4])
                found.add((("store" if m[2] == "G_STORE" else "load") + "-vector-16", space, 16, align in (None, 16)))
        elif m := BULK.match(x):
            # The bytes of the operation have no natural alignment. The registry counts 4 for each length that has a word.
            size = lengths.get(m[2])
            for part in m[3].split("), ("):
                space, align = place(part)
                found.add((dict(G_MEMCPY="bulk-copy", G_MEMMOVE="bulk-move", G_MEMSET="bulk-set")[m[1]], space, size,
                           size is None or size < 4 or (align or 1) >= 4))
    return found
