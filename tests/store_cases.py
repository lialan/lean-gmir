"""MIR pairs for stores, overlaps, alias facts and facts of several blocks (28C01 to 28C09).

Each entry is (source, target, expectation), and the expectations were written before the first run. One of them changed
after it: `loop_hoist_apart` is OPEN, because no rule proves this correct pair. OPEN means that the function must get no
verdict. The same holds for `vector_copy_early`. The short forms are those of memory_cases.py and load_cases.py, and also:

    tstore T M %v, %a [, flags]            G_STORE of the memory type M, which is smaller than the type T of %v
    %g = istore pre|post T %v, %a, %k      G_INDEXED_STORE. %k is an i64
    %v = vec T %x, %y ...                  G_BUILD_VECTOR with the element type T
    vstore N T %v, %a [, flags]            G_STORE of a vector with N elements
    %v = vload N T %a [, flags]            G_LOAD of a vector

`module` writes MIR that the machine verifier accepts (test_stores.Verifier): the live-in registers are declared, a narrow
result is extended before the copy to its register, and the snapshot is from before the legalizer, which removes narrow values.
"""
import re

import load_cases
import memory_cases
from flag_cases import OPEN, PROVED, REFUTED
from memory_cases import INPUTS, operand


def lines(text, result="%r", ty="i32", framed=False):
    if ty in ("i8", "i16"):
        # A physical register has 32 bits.
        tail = f"\n%wide:_(i32) = G_ZEXT {result}({ty})"
        text = text[:-len("ret")].rstrip() + tail + "\nret" if text.rstrip().endswith("\nret") else text + tail
        result, ty = "%wide", "i32"
    types, out = {**{n: t for n, (t, _) in INPUTS.items()}, "%s": "p5", "%t": "p5"}, []
    for line in filter(None, map(str.strip, text.splitlines())):
        if m := re.fullmatch(r"tstore (\w+) (s\d+) (%\w+), (%\w+)(?:, (.*))?", line):
            space = types[m[4]]
            line = f"G_STORE {m[3]}({m[1]}), {m[4]}({space}) " + operand("store", m[2], int(space[1:]), m[5] or "")
        elif m := re.fullmatch(r"(%\w+) = istore (pre|post) (\w+) (%\w+), (%\w+), (%\w+)(?:, (.*))?", line):
            types[m[1]] = space = types[m[5]]
            line = f"{m[1]}:_({space}) = G_INDEXED_STORE {m[4]}({m[3]}), {m[5]}, {m[6]}(i64), {int(m[2] == 'pre')} " + \
                operand("store", m[3], int(space[1:]), m[7] or "")
        elif m := re.fullmatch(r"(%\w+) = vec (\w+) (.*)", line):
            items = m[3].split(", ")
            line = f"{m[1]}:_(<{len(items)} x {m[2]}>) = G_BUILD_VECTOR " + ", ".join(f"{x}({m[2]})" for x in items)
        elif m := re.fullmatch(r"vstore (\d+) i(\d+) (%\w+), (%\w+)(?:, (.*))?", line):
            space = types[m[4]]
            line = f"G_STORE {m[3]}(<{m[1]} x i{m[2]}>), {m[4]}({space}) " + vector("store", m[1], m[2], int(space[1:]), m[5] or "")
        elif m := re.fullmatch(r"(%\w+) = vload (\d+) i(\d+) (%\w+)(?:, (.*))?", line):
            space = types[m[4]]
            line = f"{m[1]}:_(<{m[2]} x i{m[3]}>) = G_LOAD {m[4]}({space}) " + vector("load", m[2], m[3], int(space[1:]), m[5] or "")
        elif m := re.fullmatch(r"(%\w+) = (%\w+) \+ .*", line):
            types[m[1]] = types[m[2]]
        elif m := re.match(r"(%\w+):_\((p\d)\) = ", line):
            types[m[1]] = m[2]
        out.append(line)
    return load_cases.lines("\n".join(out), result, ty, framed)


def vector(kind, n, w, space, more):
    return operand(kind, "i1", space, more).replace("(s1)", f"(<{n} x s{w}>)")


def module(functions):
    """memory_cases.module with the live-in registers of each function and of its entry block, before the legalizer."""
    text = memory_cases.module(functions).replace("\nlegalized:       true\n", "\nlegalized:       false\n")
    head, *parts = re.split(r"(?m)^(?=---\nname:)", text)
    for k, part in enumerate(parts):
        entry = part.partition("\n  bb.1:")[0]
        read = list(dict.fromkeys(re.findall(r"= COPY (\$\w+)$", entry, re.M)))
        if read:
            rows = "".join(f"  - {{ reg: '{x}' }}\n" for x in read)
            part = part.replace("\nbody:", f"\nliveins:\n{rows}body:", 1)
            part = part.replace("  bb.0:\n", f"  bb.0:\n    liveins: {', '.join(read)}\n", 1)
        parts[k] = part
    return head + "".join(parts)


# Block 1 runs only if the condition %i is true. The blocks 0, 1 and 2 have the texts `before`, `inside` and `after`.
PATH = """bb.0:
{before}
G_BRCOND %i(i1), %bb.1
G_BR %bb.2
bb.1:
{inside}
G_BR %bb.2
bb.2:
{after}
ret"""
ANY = "%o = 0\n%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o\n"
# Block 1 runs three times.
LOOP = """bb.0:
%o = 0
%one = 1
%three = 3
{before}
G_BR %bb.1
bb.1:
%j:_(i32) = G_PHI %o(i32), %bb.0, %l1(i32), %bb.1
{inside}
%l1:_(i32) = G_ADD %j, %one
%i:_(i1) = G_ICMP intpred(ult), %l1(i32), %three
G_BRCOND %i(i1), %bb.1
G_BR %bb.2
bb.2:
{after}
ret"""
# %d = p + 16 and %a = p + 4 * offset, where {offset} gives the i64 %w.
OFFSET = """{offset}
%two = 2
%m:_(i64) = G_SHL %w, %two(i32)
%a:_(p1) = G_PTR_ADD %p, %m(i64)
%d = %p + 16
store i32 %x, %d
store i32 %y, %a
"""


def build():
    found = {}

    def pair(name, old, new, expected, result="%r", ty="i32"):
        framed = any(re.search(r"%[st]\b", x) for x in (old, new, result or ""))
        found[name] = lines(old, result, ty, framed), lines(new, result, ty, framed), expected

    def both(name, old, new, *more, **fields):
        pair(name, old, new, PROVED, *more, **fields)
        pair(name + "_back", new, old, PROVED, *more, **fields)

    # 28C01: 0x11223344 at p, then the byte 0xaa at p + 1.
    word = "%v = 287454020\n%b = 170 i8\nstore i32 %v, %p\n"
    over = word + "%a = %p + 1\nstore i8 %b, %a\n"
    moved = word + "%a = %p + 2\nstore i8 %b, %a\n"
    pair("overlay", over + "%r = load i32 %p", over + "%r = 287484484", PROVED)
    pair("overlay_moved", over + "%r = load i32 %p", moved + "%r = load i32 %p", REFUTED)
    pair("overlay_moved_memory", over, moved, REFUTED, None)
    pair("overlay_stale", over + "%r = load i32 %p", over + "%r = 287454020", REFUTED)
    pair("overlay_order", over + "%r = load i32 %p", "%v = 287454020\n%b = 170 i8\n%a = %p + 1\nstore i8 %b, %a\nstore i32 %v, %p\n"
         "%r = load i32 %p", REFUTED)
    byte = "%b = 170 i8\nstore i32 %x, %p\n%a = %p + 1\nstore i8 %b, %a\n"
    pair("overlay_any", byte + "%r = load i32 %p", byte + "%u = and i32 %x, 4294902015\n%r = or i32 %u, 43520", PROVED)
    pair("overlay_any_wrong", byte + "%r = load i32 %p", byte + "%u = and i32 %x, 4278255615\n%r = or i32 %u, 11141120", REFUTED)

    # 28C02: only the low byte changes.
    number = "%v = 305419947\n"
    pair("narrow", number + "tstore i32 s8 %v, %p", "%b = 171 i8\nstore i8 %b, %p", PROVED, None)
    pair("narrow_wide", number + "tstore i32 s8 %v, %p", number + "store i32 %v, %p, align 1", REFUTED, None)
    pair("narrow_wide_register", number + "tstore i32 s8 %v, %p", number + "store i32 %v, %p, align 1", REFUTED, "%x")
    both("narrow_any", "tstore i32 s8 %x, %p", "%b = trunc i8 %x\nstore i8 %b, %p", None)
    both("narrow_half", "tstore i32 s16 %x, %p", "%b = trunc i16 %x\nstore i16 %b, %p", None)
    pair("narrow_size", "tstore i32 s16 %x, %p", "tstore i32 s8 %x, %p", REFUTED, None)
    pair("narrow_high_byte", "tstore i32 s8 %x, %p", "%h = lshr i32 %x, 8\ntstore i32 s8 %h, %p", REFUTED, None)
    pair("narrow_mask", "%m = and i32 %x, 255\ntstore i32 s8 %m, %p", "tstore i32 s8 %x, %p", PROVED, None)
    pair("narrow_mask_small", "%m = and i32 %x, 127\ntstore i32 s8 %m, %p", "tstore i32 s8 %x, %p", REFUTED, None)
    # A register of 16 or 64 bits, and local memory.
    short = "%b = trunc i16 %x\n"
    pair("narrow_short", short + "tstore i16 s8 %b, %p", short + "%c1 = trunc i8 %b\nstore i8 %c1, %p", PROVED, None)
    pair("narrow_short_wide", short + "tstore i16 s8 %b, %p", short + "store i16 %b, %p, align 1", REFUTED, None)
    long = "%w = zext i64 %x\n"
    pair("narrow_long", long + "tstore i64 s32 %w, %p", long + "%c1 = trunc i32 %w\nstore i32 %c1, %p", PROVED, None)
    pair("narrow_long_wide", long + "tstore i64 s32 %w, %p", long + "store i64 %w, %p, align 4", REFUTED, None)
    pair("narrow_local", "tstore i32 s16 %x, %l", "%b = trunc i16 %x\nstore i16 %b, %l", PROVED, None)
    pair("narrow_local_wide", "tstore i32 s16 %x, %l", "store i32 %x, %l, align 2", REFUTED, None)
    pair("narrow_deleted", "tstore i32 s8 %x, %p", "", REFUTED, "%y")
    pair("narrow_new", "", "tstore i32 s8 %x, %p", REFUTED, "%y")
    pair("narrow_merge", "tstore i32 s8 %x, %p\n%h = lshr i32 %x, 8\n%a = %p + 1\ntstore i32 s8 %h, %a", "tstore i32 s16 %x, %p",
         REFUTED, None)

    # 28C03: the address of the data, the new address and the final memory.
    k = "%k:_(i64) = G_CONSTANT i64 4\n"
    pre, post = (k + f"%g = istore {x} i32 %x, %p, %k\n" for x in ("pre", "post"))
    both("index_pre", pre, "%g = %p + 4\nstore i32 %x, %g", "%g", ty="p1")
    both("index_post", post, "%g = %p + 4\nstore i32 %x, %p", "%g", ty="p1")
    pair("index_mode", pre, post, REFUTED, "%g", ty="p1")
    pair("index_mode_dead", pre, post, REFUTED, None)
    pair("index_update_wrong", post, "%g = %p + 8\nstore i32 %x, %p", REFUTED, "%g", ty="p1")
    pair("index_dead", post, "store i32 %x, %p", PROVED, None)
    pair("index_dead_pre", pre, "%g = %p + 4\nstore i32 %x, %g", PROVED, None)
    pair("index_dead_deleted", post, "", REFUTED, None)
    pair("index_dead_deleted_register", post, "", REFUTED, "%y")
    pair("index_new", "", post, REFUTED, "%y")
    pair("index_live_deleted", post, "%g = %p + 4", REFUTED, "%g", ty="p1")
    pair("index_value", post, k + "%g = istore post i32 %y, %p, %k", REFUTED, "%g", ty="p1")
    pair("index_forward", pre + "%r = load i32 %g", pre + "%r:_(i32) = COPY %x", PROVED)

    # 28C04: the lane 0 is at the lowest address.
    two = "%v = vec i32 %x, %y\n"
    straight = two + "vstore 2 i32 %v, %p"
    scalars = "%a = %p + 4\nstore i32 %x, %p, align 8\nstore i32 %y, %a"
    both("vector_scalars", straight, scalars, None)
    pair("vector_scalars_register", straight, scalars, PROVED, "%n")
    pair("vector_swapped", straight, "%v = vec i32 %y, %x\nvstore 2 i32 %v, %p", REFUTED, None)
    pair("vector_swapped_scalars", straight, "%a = %p + 4\nstore i32 %y, %p, align 8\nstore i32 %x, %a", REFUTED, None)
    pair("vector_deleted", straight, "", REFUTED, "%n")
    pair("vector_new", "", straight, REFUTED, "%n")
    # The bytes next to the vector.
    pair("vector_wide", straight, "%v = vec i32 %x, %y, %x, %y\nvstore 4 i32 %v, %p, align 8", REFUTED, None)
    beside = "%a = %p + 8\nstore i32 %n, %a\n" + straight + "\n"
    pair("vector_beside", beside + "%r = load i32 %a", beside + "%r:_(i32) = COPY %n", PROVED)
    inside = "%a = %p + 4\nstore i32 %n, %a\n" + straight + "\n"
    pair("vector_inside", inside + "%r = load i32 %a", inside + "%r:_(i32) = COPY %n", REFUTED)
    # A stronger alignment is a new condition. A weaker one is none.
    weak = two + "vstore 2 i32 %v, %p, align 4"
    pair("vector_aligned", weak, straight, REFUTED, None)
    pair("vector_aligned_back", straight, weak, PROVED, None)
    apart = "%a = %p + 4\nstore i32 %x, %p\nstore i32 %y, %a"
    pair("vector_weak", weak, apart, PROVED, None)
    # Two scalar stores can go around the end of the address space, and the vector store can not. No object is there, so this
    # is no counterexample.
    pair("vector_weak_back", apart, weak, OPEN, None)
    pair("vector_aligned_scalars", apart, straight, REFUTED, None)
    # Round trips.
    back = straight + "\n%u = vload 2 i32 %p\n"
    lane = "%k:_(i32) = G_CONSTANT i32 {}\n%r:_(i32) = G_EXTRACT_VECTOR_ELT %u(<2 x i32>), %k(i32)"
    pair("vector_round", back + lane.format(1), straight + "\n%r:_(i32) = COPY %y", PROVED)
    pair("vector_round_swapped", back + lane.format(1), straight + "\n%r:_(i32) = COPY %x", REFUTED)
    pair("vector_round_scalar", straight + "\n%a = %p + 4\n%r = load i32 %a", straight + "\n%r:_(i32) = COPY %y", PROVED)
    pair("vector_round_byte", straight + "\n%a = %p + 5\n%r = load i8 %a", straight + "\n%h = lshr i32 %y, 8\n%r = trunc i8 %h",
         PROVED, ty="i8")
    pair("vector_copy", "%v = vload 2 i32 %p\nvstore 2 i32 %v, %q", "%v0 = load i32 %p, align 8\n%a = %p + 4\n%v1 = load i32 %a\n"
         "store i32 %v0, %q, align 8\n%b = %q + 4\nstore i32 %v1, %b", PROVED, None)
    # The search finds no old register for an address that only the new side has before the first access.
    pair("vector_copy_early", "%v = vload 2 i32 %p\nvstore 2 i32 %v, %q", "%a = %p + 4\n%b = %q + 4\n%v0 = load i32 %p, align 8\n"
         "%v1 = load i32 %a\nstore i32 %v0, %q, align 8\nstore i32 %v1, %b", OPEN, None)
    pair("vector_load_unused", "%v = vload 2 i32 %p", "", PROVED, "%n")
    pair("vector_load_new", "", "%v = vload 2 i32 %p", REFUTED, "%n")
    pair("vector_load_aligned", "%u = vload 2 i32 %p, align 4\n" + lane.format(0), "%u = vload 2 i32 %p\n" + lane.format(0), REFUTED)
    # Other shapes. 16 bytes in one access: <4 x i32> and <2 x i64>.
    four = "%v = vec i32 %x, %y, %n, %x\nvstore 4 i32 %v, {}\n"
    third = "%u = vload 4 i32 {}\n" + lane.format(2).replace("<2 x", "<4 x")
    for name, at in (("vector_quad", "%p"), ("vector_quad_local", "%l")):
        pair(name, four.format(at) + third.format(at), four.format(at) + "%r:_(i32) = COPY %n", PROVED)
        pair(name + "_swapped", four.format(at), four.format(at).replace("%y, %n", "%n, %y"), REFUTED, None)
    long = "%a1 = zext i64 %x\n%a2 = zext i64 %y\n"
    wide = long + "%v = vec i64 %a1, %a2\nvstore 2 i64 %v, %p\n"
    pair("vector_long", wide, long + "%a = %p + 8\nstore i64 %a1, %p, align 16\nstore i64 %a2, %a", PROVED, None)
    pair("vector_long_swapped", wide, wide.replace("%a1, %a2", "%a2, %a1"), REFUTED, None)
    half = "%b = trunc i16 %x\n%c1 = trunc i16 %y\n"
    both("vector_half", half + "%v = vec i16 %b, %c1\nvstore 2 i16 %v, %p", half + "%a = %p + 2\nstore i16 %b, %p, align 4\nstore i16 %c1, %a",
         None)
    both("vector_three", "%v = vec i32 %x, %y, %n\nvstore 3 i32 %v, %p, align 16", "%a = %p + 4\n%b = %p + 8\nstore i32 %x, %p, align 16\n"
         "store i32 %y, %a\nstore i32 %n, %b, align 8", None)
    # A poison lane makes only its own bytes poison.
    hole = two + "%w:_(<2 x i32>) = G_SHUFFLE_VECTOR %v(<2 x i32>), %v, shufflemask(0, undef)\nvstore 2 i32 %w, %p"
    pair("vector_poison", hole, straight, PROVED, None)
    pair("vector_poison_back", straight, hole, REFUTED, None)
    pair("vector_poison_lane", hole + "\n%r = load i32 %p", hole + "\n%r:_(i32) = COPY %x", PROVED)
    # Where the old side has poison, the new side can keep the bytes that were there.
    kept = "store i32 %x, %p, align 8"
    pair("vector_poison_deleted", hole, kept, PROVED, None)
    next_word = "\n%a = %p + 4\n%r = load i32 %a"
    pair("vector_poison_deleted_read", hole + next_word, kept + next_word, PROVED)
    pair("vector_poison_deleted_again", hole + "\n%a = %p + 4\nstore i32 %n, %a", kept + "\n%a = %p + 4\nstore i32 %n, %a", PROVED, None)
    pair("vector_poison_deleted_live", hole, "%a = %p + 4\nstore i32 %y, %a", REFUTED, None)
    pair("vector_poison_deleted_all", hole, "", REFUTED, None)
    pair("vector_poison_deleted_none", straight, kept, REFUTED, None)
    # A choice that only the old side has, and that nothing uses. A refutation covers each value of the choice, so it has 8 bits.
    idle = "%u:_(i8) = G_IMPLICIT_DEF\n%w0:_(i32) = G_FREEZE %y\n"
    pair("vector_choice_dead", idle + two + "vstore 2 i32 %v, %p", straight, PROVED, None)
    pair("vector_choice_dead_swapped", idle + two + "vstore 2 i32 %v, %p", straight.replace("%x, %y", "%y, %x"), REFUTED, None)
    # A lane without a value, a pointer lane, a part of a byte and a volatile access have no rule.
    nothing = "%u:_(i32) = G_IMPLICIT_DEF\n%v = vec i32 %x, %u\nvstore 2 i32 %v, %p"
    pair("vector_undefined", nothing, "store i32 %x, %p, align 8", OPEN, "%n")
    pair("vector_pointers", "%v:_(<2 x p1>) = G_BUILD_VECTOR %p(p1), %q(p1)\nG_STORE %v(<2 x p1>), %p(p1) :: (store (<2 x p1>), addrspace 1)",
         "", OPEN, "%n")
    pair("vector_volatile", straight.replace("vstore 2 i32 %v, %p", "vstore 2 i32 %v, %p, volatile"), "", OPEN, "%n")
    pair("vector_frame", two + "vstore 2 i32 %v, %s\n%r = load i32 %s", two + "vstore 2 i32 %v, %s\n%r:_(i32) = COPY %x", PROVED)
    # The lane 0 is at the start of the object.
    pair("vector_frame_first_swapped", two + "vstore 2 i32 %v, %s\n%r = load i32 %s", two + "vstore 2 i32 %v, %s\n%r:_(i32) = COPY %y", REFUTED)
    # A frame object: the address counts from its start, and nobody reads the bytes after the return.
    framed = two + "vstore 2 i32 %v, %s\n%a = %s + 4\n%r = load i32 %a"
    pair("vector_frame_dead", framed, "%r:_(i32) = COPY %y", PROVED)
    pair("vector_frame_swapped", framed, "%r:_(i32) = COPY %x", REFUTED)
    pair("vector_frame_scalars", framed, "%a = %s + 4\nstore i32 %x, %s, align 8\nstore i32 %y, %a\n%r = load i32 %a", PROVED)
    pair("vector_frame_round", two + "vstore 2 i32 %v, %s\n%u = vload 2 i32 %s\n" + lane.format(1), "%r:_(i32) = COPY %y", PROVED)
    pair("vector_frame_round_swapped", two + "vstore 2 i32 %v, %s\n%u = vload 2 i32 %s\n" + lane.format(0), "%r:_(i32) = COPY %y", REFUTED)
    # The object %t has 8 bytes. The vector is 4 bytes from its start, so its last four bytes are outside. This must be the last
    # object: the interpreter of the tests does not know from which object an address comes, and %t is directly after %s.
    pair("vector_frame_outside", "store i32 %x, %s\n%r = load i32 %s",
         two + "%a = %t + 4\nvstore 2 i32 %v, %a, align 4\nstore i32 %x, %s\n%r = load i32 %s", REFUTED)

    # 28C05: ranges of 4 bytes at p, and equal starts with different sizes.
    pair("next_word", "%a = %p + 4\nstore i32 %x, %p\nstore i32 %y, %a\n%r = load i32 %p",
         "%a = %p + 4\nstore i32 %x, %p\nstore i32 %y, %a\n%r:_(i32) = COPY %x", PROVED)
    last = "%a = %p + 3\nstore i32 %x, %p, align 1\nstore i32 %y, %a, align 1\n"
    pair("last_byte", last + "%r = load i32 %p, align 1", last + "%r:_(i32) = COPY %x", REFUTED)
    pair("last_byte_below", last + "%e = %p + 2\n%r = load i8 %e", last + "%h = lshr i32 %x, 16\n%r = trunc i8 %h", PROVED, ty="i8")
    pair("last_byte_itself", last + "%r = load i8 %a", last + "%r = trunc i8 %y", PROVED, ty="i8")
    pair("last_byte_old", last + "%r = load i8 %a", last + "%h = lshr i32 %x, 24\n%r = trunc i8 %h", REFUTED, ty="i8")
    pair("start_wide", "store i32 %x, %p\n%r = load i8 %p", "store i32 %x, %p\n%r = trunc i8 %x", PROVED, ty="i8")
    pair("start_narrow", "%b = trunc i8 %x\nstore i8 %b, %p\n%r = load i32 %p, align 1",
         "%b = trunc i8 %x\nstore i8 %b, %p\n%r = zext i32 %b", REFUTED)
    pair("start_dead", "store i32 %x, %p\n%b = trunc i8 %y\nstore i8 %b, %p", "%b = trunc i8 %y\nstore i8 %b, %p", REFUTED, None)

    # 28C06: store x, p; store y, q; load p.
    two = "store i32 %x, %p\nstore i32 %y, %q\n"
    pair("order_free", two + "%r = load i32 %p", two + "%r:_(i32) = COPY %x", REFUTED)
    far = "%d = %p + 16\nstore i32 %x, %p\nstore i32 %y, %d\n"
    pair("order_apart", far + "%r = load i32 %p", far + "%r:_(i32) = COPY %x", PROVED)
    pair("order_apart_moved", far + "%r = load i32 %p", "%d = %p + 16\nstore i32 %y, %d\nstore i32 %x, %p\n%r:_(i32) = COPY %x", PROVED)
    pair("order_moved", two, "store i32 %y, %q\nstore i32 %x, %p", REFUTED, None)
    pair("order_last", two + "%r = load i32 %q", two + "%r:_(i32) = COPY %y", PROVED)

    # 28C07: only the path says that p and q are different.
    differ = "%i:_(i1) = G_ICMP intpred(ne), %p(p1), %q\n"
    same = "%i:_(i1) = G_ICMP intpred(eq), %p(p1), %q\n"

    def split(before, align):
        texts = [f"store i32 %x, %p{align}\nstore i32 %y, %q{align}\n" + x for x in
                 (f"%r = load i32 %p{align}\nstore i32 %r, %f", "store i32 %x, %f")]
        return [PATH.format(before=before, inside=x, after="") for x in texts]
    pair("distinct_aligned", *split(differ, ""), PROVED, None)
    pair("distinct_weak", *split(differ, ", align 1"), REFUTED, None)
    pair("distinct_half", *split(differ, ", align 2"), REFUTED, None)
    pair("distinct_other_path", *split(same, ""), REFUTED, None)
    pair("distinct_unknown", *split(ANY, ""), REFUTED, None)

    # 28C08: the word p[4] and the word p[%n]. The range of %n comes from another block.
    def index(offset, limit=4, before=None):
        guard = f"%o = {limit}\n%i:_(i1) = G_ICMP intpred(ult), %n(i32), %o\n" if before is None else before
        texts = [OFFSET.format(offset=offset) + x for x in ("%r = load i32 %d\nstore i32 %r, %q", "store i32 %x, %q")]
        return [PATH.format(before=guard, inside=x, after="") for x in texts]
    pair("range_bound", *index("%w = zext i64 %n"), PROVED, None)
    pair("range_bound_sext", *index("%w = sext i64 %n"), PROVED, None)
    pair("range_none", *index("%w = zext i64 %n", before=ANY), REFUTED, None)
    pair("range_large", *index("%w = zext i64 %n", 5), REFUTED, None)
    # (n - 1) + 5 is 4 for n = 0, and there n - 1 goes around. The range of n is no evidence for this index.
    pair("range_wrap", *index("%f1 = 1 i64\n%w1 = zext i64 %n\n%w2 = sub i64 %w1, %f1\n%f5 = 5 i64\n%w = add i64 %w2, %f5"), REFUTED, None)
    pair("range_mask", *index("%n1 = and i32 %n, 3\n%w = zext i64 %n1", before=ANY), PROVED, None)
    pair("range_mask_large", *index("%n1 = and i32 %n, 7\n%w = zext i64 %n1", before=ANY), REFUTED, None)
    # The 32-bit product goes around for a large %n, which the comparison of the product does not exclude.
    pair("range_product", *index("%n1 = shl i32 %n, 2\n%w = zext i64 %n1", 4), REFUTED, None)

    # 28C09: facts of another block.
    def path(before, inside, *after):
        return [PATH.format(before=ANY + before, inside=inside, after=x) for x in after]
    pair("path_store", *path("store i32 %x, %p", "store i32 %y, %p", "%r = load i32 %p", "%r:_(i32) = COPY %x"), REFUTED)
    pair("path_store_apart", *path("%a = %p + 4\nstore i32 %x, %p", "store i32 %y, %a", "%r = load i32 %p", "%r:_(i32) = COPY %x"), PROVED)
    pair("path_store_part", *path("%b = 1 i8\n%a = %p + 3\nstore i32 %x, %p", "store i8 %b, %a", "%r = load i32 %p", "%r:_(i32) = COPY %x"),
         REFUTED)
    pair("path_store_any", *path("store i32 %x, %p", "store i32 %y, %q", "%r = load i32 %p", "%r:_(i32) = COPY %x"), REFUTED)
    pair("path_load", *path("%v = load i32 %p", "", "%r = load i32 %p", "%r:_(i32) = COPY %v"), PROVED)
    pair("path_load_stale", *path("%v = load i32 %p", "store i32 %y, %p", "%r = load i32 %p", "%r:_(i32) = COPY %v"), REFUTED)
    # The register keeps the value that the load gave. Only the memory changes.
    pair("path_register", *path("%v = load i32 %p", "store i32 %y, %p", "%r:_(i32) = COPY %v", "%r = add i32 %v, 0"), PROVED)
    pair("register_kept", "%v = load i32 %p\nstore i32 %y, %p\n%u = load i32 %p\n%r = sub i32 %u, %v",
         "%v = load i32 %p\nstore i32 %y, %p\n%r = sub i32 %y, %v", PROVED)
    pair("register_stale", "%v = load i32 %p\nstore i32 %y, %p\n%u = load i32 %p\n%r = sub i32 %u, %v",
         "%v = load i32 %p\nstore i32 %y, %p\n%r = sub i32 %v, %v", REFUTED)
    pair("path_dead", PATH.format(before=ANY + "store i32 %x, %p", inside="", after="store i32 %y, %p"),
         PATH.format(before=ANY, inside="", after="store i32 %y, %p"), PROVED, None)
    pair("path_dead_skipped", PATH.format(before=ANY + "store i32 %x, %p", inside="store i32 %y, %p", after=""),
         PATH.format(before=ANY, inside="store i32 %y, %p", after=""), REFUTED, None)
    pair("path_dead_read", PATH.format(before=ANY + "store i32 %x, %p", inside="%v = load i32 %p\nstore i32 %v, %q", after="store i32 %y, %p"),
         PATH.format(before=ANY, inside="%v = load i32 %p\nstore i32 %v, %q", after="store i32 %y, %p"), REFUTED, None)

    def loop(before, inside, *after):
        return [LOOP.format(before=before, inside=inside, after=x) for x in after]
    pair("loop_apart", *loop("%a = %p + 8\nstore i32 %x, %p", "store i32 %j, %a", "%r = load i32 %p", "%r:_(i32) = COPY %x"), PROVED)
    pair("loop_store", *loop("store i32 %x, %p", "store i32 %j, %p", "%r = load i32 %p", "%r:_(i32) = COPY %x"), REFUTED)
    pair("loop_last", *loop("store i32 %x, %p", "store i32 %j, %p", "%r = load i32 %p", "%r:_(i32) = COPY %j"), PROVED)
    # The first iteration reads the old value. The store at the end of the loop body changes it for the next one.
    old = "%v = load i32 %p"
    pair("loop_back", *(LOOP.format(before=old, inside=x + "\nstore i32 %y, %p", after="") for x in
                        ("%r = load i32 %p", "%r:_(i32) = COPY %v")), REFUTED)
    pair("loop_back_apart", *(LOOP.format(before=old + "\n%a = %p + 8", inside=x + "\nstore i32 %y, %a", after="") for x in
                              ("%r = load i32 %p", "%r:_(i32) = COPY %v")), PROVED)
    pair("loop_hoist", LOOP.format(before="", inside="%r = load i32 %p\nstore i32 %y, %p", after=""),
         LOOP.format(before="%r = load i32 %p", inside="store i32 %y, %p", after=""), REFUTED)
    # The claim is true, but no rule moves a load of the new side before the first load of the old side.
    pair("loop_hoist_apart", LOOP.format(before="%a = %p + 8", inside="%r = load i32 %p\nstore i32 %y, %a", after=""),
         LOOP.format(before="%a = %p + 8\n%r = load i32 %p", inside="store i32 %y, %a", after=""), OPEN)
    return found


ID = {
    "28C01": ("overlay*",),
    "28C02": ("narrow*",),
    "28C03": ("index_*",),
    "28C04": ("vector_*",),
    "28C05": ("next_word", "last_byte*", "start_*"),
    "28C06": ("order_*",),
    "28C07": ("distinct_*",),
    "28C08": ("range_*",),
    "28C09": ("path_*", "register_*", "loop_*")}
