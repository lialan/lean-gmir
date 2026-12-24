"""MIR pairs for sequential memory (28A09 to 28A16).

Each entry is (source, target, expectation), and the expectations were written before the first run. OPEN means
that the function must get no verdict. `store: ...` lines and `load` lines are in the printed form of
MachineMemOperand::print, after `lines` replaced the short forms below. ID maps each acceptance ID to its pairs.

Short forms, with %p and %q in space 1, %s and %t for the frame objects 0 and 1, and %x, %y, %b as inputs:
    %r = load T %a [, flags]       G_LOAD of the type T
    store T %v, %a                 G_STORE
    %a = %p + 4                    G_PTR_ADD
    %v = 7                         G_CONSTANT i32
"""
import re

import legal_mir
import region_fixtures as fx
from flag_cases import OPEN, PROVED, REFUTED

# name: (type, location)
INPUTS = {"%p": ("p1", "$vgpr0_vgpr1"), "%q": ("p1", "$vgpr2_vgpr3"), "%x": ("i32", "$vgpr4"), "%y": ("i32", "$vgpr5"),
          "%n": ("i32", "$vgpr6"), "%c": ("p4", "$vgpr8_vgpr9"), "%f": ("p0", "$vgpr10_vgpr11"), "%l": ("p3", "$vgpr12"),
          "%z": ("p5", "$vgpr13")}
FRAME = {"%s": 0, "%t": 1}
INDEX = {"p0": "i64", "p1": "i64", "p3": "i32", "p4": "i64", "p5": "i32"}
# No input shares the result register here. The pairs `shared_*` of load_cases.py do.
PLACE = {"i32": "$vgpr16", "i16": "$vgpr16", "i8": "$vgpr16", "p5": "$vgpr16", "p1": "$vgpr16_vgpr17", "i64": "$vgpr16_vgpr17"}


def operand(kind, ty, space, more=""):
    align, *flags = more.split(", ") if more.startswith("align") else ("", *filter(None, more.split(", ")))
    flags = "".join(x + " " for x in flags)
    at = f", {align}" if align else ""
    at += f", addrspace {space}" if space else ""
    return f":: ({flags}{kind} (s{ty[1:]}){at})"


def lines(text, result="%r", ty="i32", framed=False):
    """One function. `result` is the returned register, or None for a function that returns nothing."""
    body = [x.strip() for x in text.strip().splitlines() if x.strip()]
    if not body or not body[0].startswith("bb."):
        body = ["bb.0:", *body]
    whole, types, out, count = "\n".join([*body, result or ""]), {}, [], 0
    entry = []
    for name, (t, place) in INPUTS.items():
        if re.search(re.escape(name) + r"\b", whole):
            types[name] = t
            entry.append(f"{name}:_({t}) = COPY {place}")
    for name, k in FRAME.items():
        if re.search(re.escape(name) + r"\b", whole):
            types[name] = "p5"
            entry.append(f"{name}:_(p5) = G_FRAME_INDEX %stack.{k}.s{k}")
    for line in body:
        if m := re.fullmatch(r"(%\w+) = load (\w+) (%\w+)(?:, (.*))?", line):
            types[m[1]] = m[2]
            out.append(f"{m[1]}:_({m[2]}) = G_LOAD {m[3]}({types[m[3]]}) "
                       + operand("load", m[2], int(types[m[3]][1:]), m[4] or ""))
        elif m := re.fullmatch(r"store (\w+) (%\w+), (%\w+)(?:, (.*))?", line):
            out.append(f"G_STORE {m[2]}({m[1]}), {m[3]}({types[m[3]]}) "
                       + operand("store", m[1], int(types[m[3]][1:]), m[4] or ""))
        elif m := re.fullmatch(r"(%\w+) = (%\w+) \+ (-?\d+|%\w+)", line):
            types[m[1]] = t = types[m[2]]
            step = m[3]
            if step[0] != "%":
                count += 1
                step = f"%k{count}"
                out.append(f"{step}:_({INDEX[t]}) = G_CONSTANT {INDEX[t]} {m[3]}")
            out.append(f"{m[1]}:_({t}) = G_PTR_ADD {m[2]}, {step}({INDEX[t]})")
        elif m := re.fullmatch(r"(%\w+) = (-?\d+)(?: (i\d+))?", line):
            types[m[1]] = m[3] or "i32"
            out.append(f"{m[1]}:_({types[m[1]]}) = G_CONSTANT {types[m[1]]} {m[2]}")
        elif line == "ret":
            out += returned(result, ty)
        else:
            # An instruction can have several results.
            types.update(re.findall(r"(%\w+):_\((\w+)\)(?=.* = )", line))
            out.append(line)
    if "ret" not in body:
        out += returned(result, ty)
    out[1:1] = entry
    ids = {}
    out = [re.sub(r"%(?!bb\b|stack\b|ir\b)\w+", lambda m: ids.setdefault(m[0], f"%{len(ids)}"), x) for x in out]
    return [f"stack: id: {k}, name: s{k}, type: default, offset: 0, size: {n}, alignment: 8" for k, n in
            enumerate((16, 8)) if framed] + out


def returned(result, ty):
    if result is None:
        return ["S_ENDPGM 0"]
    place, wide = PLACE[ty], []
    if ty in ("i8", "i16"):
        # A physical register has 32 bits.
        wide, result, ty = [f"%wide:_(i32) = G_ZEXT {result}({ty})"], "%wide", "i32"
    return [*wide, f"{place} = COPY {result}({ty})", f"S_ENDPGM 0, implicit {place}"]


def module(functions):
    """fx.module with the frame objects and the allocas of each function. A narrow result fills its register with
    zeros. G_ANYEXT would add a choice that these pairs do not test."""
    bodies = {n: legal_mir.wide([x for x in body if not x.startswith("stack: ")], "G_ZEXT") for n, body in functions.items()}
    text = fx.module(bodies)
    for name, body in functions.items():
        rows = [x.removeprefix("stack: ") for x in body if x.startswith("stack: ")]
        head = f"  define void @{name}() #0 {{\n"
        assert text.count(head) == 1, name
        slots = "".join(f"    %s{k} = alloca [{re.search(r'size: ([0-9]+)', x)[1]} x i8], align 8, addrspace(5)\n"
                        for k, x in enumerate(rows))
        text = text.replace(head, head.replace("define void", "define amdgpu_kernel void") + slots)
        if rows:
            start = text.index(f"\nname:            {name}\n")
            at = text.index("\nbody:", start) + 1
            text = text[:at] + "stack:\n" + "".join(f"  - {{ {x} }}\n" for x in rows) + text[at:]
    return text


BRANCH = """bb.0:
%o = 0
%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o
{before}
G_BRCOND %i(i1), %bb.1
G_BR %bb.2
bb.1:
{inside}
G_BR %bb.2
bb.2:
ret"""
LOOP = """bb.0:
%o = 0
%one = 1
%four = 3
G_BR %bb.1
bb.1:
%i:_(i32) = G_PHI %o(i32), %bb.0, %j(i32), %bb.1
{inside}
%j:_(i32) = G_ADD %i, %one
%e:_(i1) = G_ICMP intpred(ult), %j(i32), %four
G_BRCOND %e(i1), %bb.1
G_BR %bb.2
bb.2:
ret"""
CHOICE = "%u:_(i8) = G_IMPLICIT_DEF\n%r:_(i8) = G_FREEZE %u\n"
AGAIN = "%m:_(i8) = G_IMPLICIT_DEF\n%w:_(i8) = G_FREEZE %m\n"


def build():
    found = {}

    def pair(name, old, new, expected, result="%r", ty="i32"):
        # Both captures have the same stack table, also if one function does not use it.
        framed = any(re.search(r"%[st]\b", x) for x in (old, new, result or ""))
        found[name] = lines(old, result, ty, framed), lines(new, result, ty, framed), expected

    # 28A09: a store that no later load reads.
    pair("store_value", "%a = 1\nstore i32 %a, %p", "%a = 2\nstore i32 %a, %p", REFUTED, "%x")
    pair("store_deleted", "store i32 %x, %p", "", REFUTED, "%y")
    pair("store_same_value", "%a = 1\n%b = 2\n%v:_(i32) = G_ADD %a, %b\nstore i32 %v, %p", "%v = 3\nstore i32 %v, %p", PROVED, "%x")

    # The kernel calculates a value from constants. An addition of zero on the left has no name of its own.
    pair("fold_product", "%a = 3\n%b = 4\n%v:_(i32) = G_MUL %a, %b\nstore i32 %v, %p", "%v = 12\nstore i32 %v, %p", PROVED, "%x")
    pair("fold_product_wrong", "%a = 3\n%b = 4\n%v:_(i32) = G_MUL %a, %b\nstore i32 %v, %p", "%v = 13\nstore i32 %v, %p", REFUTED, "%x")
    pair("fold_left_zero", "%o = 0\n%v:_(i32) = G_ADD %o, %x\nstore i32 %v, %p", "store i32 %x, %p", PROVED, "%y")
    pair("fold_left_one", "%o = 1\n%v:_(i32) = G_ADD %o, %x\nstore i32 %v, %p", "store i32 %x, %p", REFUTED, "%y")

    # A changed calculation after a load, with the certificate of its region. The store is the same on both sides.
    masks = "%a = load i32 %p\n%b:_(i32) = G_AND %a, %x\n%d:_(i32) = G_AND %a, %y\n%r:_(i32) = G_OR %b, %d\nstore i32 %x, %p"
    pair("certified", masks, "%a = load i32 %p\n%b:_(i32) = G_OR %x, %y\n%r:_(i32) = G_AND %a, %b\nstore i32 %x, %p", PROVED)
    pair("certified_wrong", masks, "%a = load i32 %p\n%b:_(i32) = G_XOR %x, %y\n%r:_(i32) = G_AND %a, %b\nstore i32 %x, %p", REFUTED)
    pair("certified_constant", "%k = 240\n%m = 15\n" + masks.replace("%x\n%d", "%k\n%d").replace("G_AND %a, %y", "G_AND %a, %m"),
         "%m = 255\n%a = load i32 %p\n%r:_(i32) = G_AND %a, %m\nstore i32 %x, %p", PROVED)

    # 28A10: a temporary object that does not escape, and the same object after an escape.
    pair("frame_two_stores", "store i32 %x, %s\nstore i32 %y, %s", "store i32 %y, %s", PROVED, "%x")
    pair("frame_no_store", "store i32 %x, %s\nstore i32 %y, %s", "", PROVED, "%x")
    pair("frame_forward", "store i32 %x, %s\nstore i32 %y, %s\n%r = load i32 %s", "%r:_(i32) = COPY %y", PROVED)
    pair("frame_forward_wrong", "store i32 %x, %s\nstore i32 %y, %s\n%r = load i32 %s", "%r:_(i32) = COPY %x", REFUTED)
    pair("frame_two_objects", "store i32 %x, %s\nstore i32 %y, %t\n%r = load i32 %s", "%r:_(i32) = COPY %x", PROVED)
    pair("frame_apart", "%a = %s + 4\nstore i32 %x, %s\nstore i32 %y, %a\n%r = load i32 %s", "%r:_(i32) = COPY %x", PROVED)
    pair("frame_other_pointer", "store i32 %x, %s\nstore i32 %y, %z\n%r = load i32 %s", "store i32 %y, %z\n%r:_(i32) = COPY %x",
         PROVED)
    pair("frame_escaped_store", "store i32 %x, %s\nstore i32 %y, %s\n%v:_(i32) = G_PTRTOINT %s(p5)\nstore i32 %v, %p",
         "store i32 %y, %s\n%v:_(i32) = G_PTRTOINT %s(p5)\nstore i32 %v, %p", OPEN, "%x")
    pair("frame_escaped_return", "store i32 %x, %s\nstore i32 %y, %s", "store i32 %y, %s", OPEN, "%s", ty="p5")
    pair("frame_uninitialized", "%r = load i32 %s", "%r = 0", OPEN)
    # The steps of a proof exist. But the two loads of the source can have different values.
    pair("frame_uninitialized_twice", "%a = load i32 %s\n%b = load i32 %s\n%r:_(i32) = G_SUB %a, %b",
         "%a = load i32 %s\n%r:_(i32) = G_SUB %a, %a", OPEN)

    # 28A11: the byte after the written range.
    pair("adjacent_byte", "store i32 %x, %p", "%a = %p + 4\n%v = 0 i8\nstore i32 %x, %p\nstore i8 %v, %a", REFUTED, "%y")
    pair("adjacent_both", "%a = %p + 4\n%v = 0 i8\nstore i32 %x, %p\nstore i8 %v, %a",
         "%a = %p + 4\n%v = 1 i8\nstore i32 %x, %p\nstore i8 %v, %a", REFUTED, "%y")

    # 28A12: one choice in memory and in the result.
    pair("choice_one", CHOICE + "%a = %p + 0\nstore i8 %r, %a", CHOICE + "store i8 %r, %p", PROVED, ty="i8")
    pair("choice_split", CHOICE + "store i8 %r, %p", CHOICE + AGAIN + "store i8 %w, %p", REFUTED, ty="i8")
    pair("choice_joined", CHOICE + AGAIN + "store i8 %w, %p", CHOICE + "store i8 %r, %p", OPEN, ty="i8")

    # 28A15
    pair("forward", "store i32 %x, %p\n%r = load i32 %p", "store i32 %x, %p\n%r:_(i32) = COPY %x", PROVED)
    pair("forward_wrong", "store i32 %x, %p\n%r = load i32 %p", "store i32 %x, %p\n%r:_(i32) = COPY %y", REFUTED)
    pair("forward_alias", "store i32 %x, %p\nstore i32 %y, %q\n%r = load i32 %p",
         "store i32 %x, %p\nstore i32 %y, %q\n%r:_(i32) = COPY %x", REFUTED)
    pair("forward_apart", "%a = %p + 4\nstore i32 %x, %p\nstore i32 %y, %a\n%r = load i32 %p",
         "%a = %p + 4\nstore i32 %x, %p\nstore i32 %y, %a\n%r:_(i32) = COPY %x", PROVED)
    pair("load_twice", "%a = load i32 %p\n%b = load i32 %p\n%r:_(i32) = G_ADD %a, %b",
         "%a = load i32 %p\n%r:_(i32) = G_ADD %a, %a", PROVED)
    pair("load_twice_store", "%a = load i32 %p\nstore i32 %x, %q\n%b = load i32 %p\n%r:_(i32) = G_ADD %a, %b",
         "%a = load i32 %p\nstore i32 %x, %q\n%r:_(i32) = G_ADD %a, %a", REFUTED)
    pair("load_unused", "%a = load i32 %p", "", PROVED, "%x")
    pair("dead_store", "store i32 %x, %p\nstore i32 %y, %p", "store i32 %y, %p", PROVED, "%x")
    pair("dead_store_read", "store i32 %x, %p\n%r = load i32 %q\nstore i32 %y, %p", "%r = load i32 %q\nstore i32 %y, %p", REFUTED)
    pair("dead_store_partial", "store i32 %x, %p\n%v = 0 i8\nstore i8 %v, %p", "%v = 0 i8\nstore i8 %v, %p", REFUTED, "%x")
    pair("new_load", "%r = load i32 %p", "%a = load i32 %q\n%r = load i32 %p", REFUTED)
    pair("new_store_same", "%r = load i32 %p", "%r = load i32 %p\nstore i32 %r, %p", REFUTED)
    pair("new_alignment", "%r = load i32 %p, align 1", "%r = load i32 %p", REFUTED)
    pair("less_alignment", "%r = load i32 %p", "%r = load i32 %p, align 1", PROVED)

    # 28A16: no register result.
    pair("only_memory", "%a = %p + 4\n%b = %a + 8\nstore i32 %x, %b", "%b = %p + 12\nstore i32 %x, %b", PROVED, None)
    pair("only_memory_value", "store i32 %x, %p", "store i32 %y, %p", REFUTED, None)
    pair("only_memory_address", "%a = %p + 4\nstore i32 %x, %a", "%a = %p + 8\nstore i32 %x, %a", REFUTED, None)
    pair("only_memory_deleted", "store i32 %x, %p", "", REFUTED, None)
    pair("only_memory_wide", "store i32 %x, %p", "%w:_(i64) = G_ZEXT %x(i32)\nstore i64 %w, %p, align 4", REFUTED, None)
    pair("only_memory_volatile", "store i32 %x, %p, volatile", "%a = %p + 0\nstore i32 %x, %a, volatile", OPEN, None)
    pair("only_memory_moved", "store i32 %x, %p", "store i32 %x, %s", REFUTED, None)
    pair("only_memory_hidden", "store i32 %x, %p", "store i32 %x, %p, volatile", OPEN, None)
    pair("nothing", "%a:_(i32) = G_ADD %x, %y", "%a:_(i32) = G_ADD %y, %x", OPEN, None)

    # 28A13, 28A14: each other space, a condition and a loop, and each effect that has no model here.
    pair("space_flat", "store i32 %x, %f\n%r = load i32 %f", "store i32 %x, %f\n%r:_(i32) = COPY %x", PROVED)
    pair("space_local", "store i32 %x, %l\n%r = load i32 %l", "store i32 %x, %l\n%r:_(i32) = COPY %x", PROVED)
    pair("space_private", "store i32 %x, %z\n%r = load i32 %z", "store i32 %x, %z\n%r:_(i32) = COPY %x", PROVED)
    pair("space_constant", "%a = load i32 %c\n%b = load i32 %c\n%r:_(i32) = G_SUB %a, %b",
         "%a = load i32 %c\n%r:_(i32) = G_SUB %a, %a", PROVED)
    pair("space_constant_store", "store i32 %x, %c", "", OPEN, None)
    pair("space_flat_global", "store i32 %x, %p\nstore i32 %y, %f\n%r = load i32 %p",
         "store i32 %x, %p\nstore i32 %y, %f\n%r:_(i32) = COPY %x", REFUTED)
    pair("space_flat_local", "store i32 %x, %l\nstore i32 %y, %f\n%r = load i32 %l",
         "store i32 %x, %l\nstore i32 %y, %f\n%r:_(i32) = COPY %x", OPEN)
    pair("space_local_global", "store i32 %x, %l\nstore i32 %y, %p\n%r = load i32 %l",
         "store i32 %x, %l\nstore i32 %y, %p\n%r:_(i32) = COPY %x", PROVED)
    inside = "%a = %p + 4\n%b = %a + 8\nstore i32 %x, %b"
    pair("branch", BRANCH.format(before="", inside=inside), BRANCH.format(before="", inside="%b = %p + 12\nstore i32 %x, %b"),
         PROVED, None)
    pair("branch_used", BRANCH.format(before="", inside="store i32 %x, %p\n%v = load i32 %p\nstore i32 %v, %q"),
         BRANCH.format(before="", inside="store i32 %x, %p\nstore i32 %x, %q"), PROVED, None)
    pair("branch_speculated", BRANCH.format(before="", inside="store i32 %x, %p"),
         BRANCH.format(before="store i32 %x, %p", inside=""), REFUTED, None)
    pair("branch_deleted", BRANCH.format(before="", inside="store i32 %x, %p"), BRANCH.format(before="", inside=""), REFUTED, None)
    pair("loop", LOOP.format(inside=inside), LOOP.format(inside="%b = %p + 12\nstore i32 %x, %b"), PROVED, None)
    pair("loop_value", LOOP.format(inside="store i32 %i, %p"), LOOP.format(inside="%w:_(i32) = G_ADD %i, %one\nstore i32 %w, %p"), REFUTED, None)
    more = "%r:_(i32) = COPY %x"
    for name, text in dict(
            volatile_load="%a = load i32 %p, volatile",
            atomic_load="%a:_(i32) = G_LOAD %p(p1) :: (load monotonic (s32), addrspace 1)",
            atomic_store="G_STORE %x(i32), %p(p1) :: (store syncscope(\"agent\") release (s32), addrspace 1)",
            atomic_rmw="%a:_(i32) = G_ATOMICRMW_ADD %p(p1), %x :: (load store monotonic (s32), addrspace 1)",
            fence="G_FENCE 4, 1",
            invariant="%a = load i32 %p, invariant",
            nontemporal="%a = load i32 %p, non-temporal",
            no_operand="%a:_(i32) = G_LOAD %p(p1)",
            vector_load="%a:_(<2 x p1>) = G_LOAD %p(p1) :: (load (<2 x p1>), addrspace 1)",
            vector_store="%v:_(<2 x p1>) = G_BUILD_VECTOR %p(p1), %q(p1)\nG_STORE %v(<2 x p1>), %p(p1) :: (store (<2 x p1>), addrspace 1)",
            ).items():
        # Truncating and indexed stores and vectors of integers have a model: `narrow_*`, `index_*` and `vector_*` of store_cases.py.
        # Indexed loads have one in form_cases.py, and copies and fills of a fixed length in bulk_cases.py.
        # With a register result, a dropped effect would give PROVED here: the results are equal.
        pair("effect_" + name, text + "\n" + more, more, OPEN)
        pair("effect_" + name + "_new", more, text + "\n" + more, OPEN)
    # A copy of a fixed length has a model since the batch D: bulk_cases.py.
    # A vector store has a model since the batch C: vector_store_cases.py.
    # A vector load and an indexed load have a model since the batch B. form_cases.py has the pairs, for example
    # `vector_unused`, `vector_unused_new`, `index_unused` and `index_new`.

    # Removing the zero offset preserves the store. Both sides can choose the same NaN result of G_FPEXT.
    convert = "%w:_(i64) = G_FPEXT %x(i32)\n"
    pair("choice_conversion", convert + "%a = %p + 0\nstore i64 %w, %a", convert + "store i64 %w, %p", PROVED, "%y")
    # The flag check and the addition would have to share one choice for both reads of %u.
    flagged = "%u:_(i32) = IMPLICIT_DEF\n%w:_(i32) = nnan G_FADD %u, %u\n"
    pair("choice_undef_flag", flagged + "%a = %p + 0\nstore i32 %w, %a", flagged + "store i32 %w, %p", OPEN, "%y")
    # The PHI reads a register that IMPLICIT_DEF leaves without a value on only one path.
    join = BRANCH.format(before="%u:_(i32) = IMPLICIT_DEF", inside="").replace(
        "bb.2:\n", "bb.2:\n%r:_(i32) = G_PHI %u(i32), %bb.0, %x(i32), %bb.1\n{}\n")
    pair("choice_undef_phi", join.format("%a = %p + 0\nstore i32 %y, %a"), join.format("store i32 %y, %p"), OPEN)
    return found


ID = {
    "28A09": ("store_value", "store_deleted", "store_same_value", "fold_*"),
    "28A10": ("frame_two_stores", "frame_no_store", "frame_forward", "frame_forward_wrong", "frame_two_objects", "frame_apart",
              "frame_other_pointer", "frame_escaped_store", "frame_escaped_return", "frame_uninitialized",
              "frame_uninitialized_twice"),
    "28A11": ("adjacent_byte", "adjacent_both"),
    "28A12": ("choice_one", "choice_split", "choice_joined"),
    "28A13": ("certified*", "space_flat", "space_local", "space_private", "space_constant", "space_constant_store", "space_flat_global",
              "space_flat_local", "space_local_global"),
    "28A14": ("branch", "branch_used", "branch_speculated", "branch_deleted", "loop", "loop_value", "effect_*",
              "choice_conversion", "choice_undef_flag", "choice_undef_phi"),
    "28A15.1": ("forward", "forward_wrong", "forward_alias", "forward_apart"),
    "28A15.2": ("load_twice", "load_twice_store", "load_unused"),
    "28A15.3": ("dead_store", "dead_store_read", "dead_store_partial"),
    "28A15.4": ("store_deleted",),
    "28A15.5": ("new_load", "new_store_same", "new_alignment", "less_alignment"),
    "28A16.1": ("only_memory",), "28A16.2": ("only_memory_value",), "28A16.3": ("only_memory_address",),
    "28A16.4": ("only_memory_deleted",), "28A16.5": ("only_memory_wide",), "28A16.6": ("only_memory_volatile", "nothing"),
    "28A16.7": ("only_memory_moved", "only_memory_hidden")}


def word_witness(inputs):
    """One writable, initially zero word at 4096. Both straight-line executions return."""
    ends = dict(old=dict(kind="returns"), new=dict(kind="returns"))
    witness = dict(rows=[[0, 4096, 4, 2]], cells=[], coins=[[]], probes=[[0, 4096]], fuel=1)
    return inputs, ends, witness
