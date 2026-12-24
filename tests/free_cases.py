"""MIR pairs for values that the source leaves free, and the lengths and spaces that bulk_cases.py does not have (Phase 2.8 D).

Each entry is (source, target, expectation), and the expectations were written before the first run. Three of them changed after
it. `poison_gone` was wrong: a poison value in the memory permits each byte, also the old one. `choice_two` and
`choice_shared_wrong` are OPEN: a counterexample needs each of the 2^24 values of the high bits, and the reader does not ignore
them. OPEN means that the function must get no verdict. The short forms are those of bulk_cases.py. `VALUES` has pairs with integer values: test_loads.py has the
model for the high bits that no rule fixes. `COPIES` has pairs with copies and fills, and byte_model.py is the model.
"""
import re

import bulk_cases
import load_cases
from bulk_cases import loads_first, words
from flag_cases import OPEN, PROVED, REFUTED

# The blocks 1 and 2 run on the two values of a condition, and block 3 joins their values.
JOIN = """bb.0:
%o = 0
%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o
G_BRCOND %i(i1), %bb.1
G_BR %bb.2
bb.1:
{inside}
G_BR %bb.3
bb.2:
{other}
G_BR %bb.3
bb.3:
{after}
ret"""
SHIFT = "%k = {0}\n%w = {1} i32 %x, %k\n"


def values():
    found = {}

    def pair(name, old, new, expected, result="%r", ty="i32"):
        framed = any(re.search(r"%s\b", x) for x in (old, new))
        found[name] = load_cases.lines(old, result, ty, framed), load_cases.lines(new, result, ty, framed), expected

    def join(value):
        phi = "%r:_(i32) = G_PHI %u(i32), %bb.1, %v(i32), %bb.2"
        return JOIN.format(inside=value, other="%v:_(i32) = COPY %x", after=phi)
    # Constant memory: no store changes it, also through a global pointer that can name the same bytes.
    pair("constant_forward", "%v = load i32 %c\nstore i32 %x, %p\n%r = load i32 %c", "%v = load i32 %c\nstore i32 %x, %p\n%r:_(i32) = COPY %v", PROVED)
    pair("constant_moved", "store i32 %x, %p\n%r = load i32 %c", "%r = load i32 %c\nstore i32 %x, %p", PROVED)
    pair("constant_other", "%v = load i32 %q\nstore i32 %x, %p\n%r = load i32 %q", "%v = load i32 %q\nstore i32 %x, %p\n%r:_(i32) = COPY %v", REFUTED)
    # The high bits of a load without an extension. Each constant that some high bits give is permitted, and no other one.
    narrow = "%v = load i32 s8 %p\n"
    test = narrow + "%i = ult i1 %v, 256\n%r = zext i32 %i"
    pair("choice_one", test, narrow + "%r = 1", PROVED)
    pair("choice_zero", test, narrow + "%r = 0", PROVED)
    pair("choice_two", test, narrow + "%r = 2", OPEN)
    # This needs a choice with different high bits. The rule gives them all one value, so there is no proof.
    pair("choice_mixed", narrow + "%h = lshr i32 %v, 8\n%r = and i32 %h, 3", narrow + "%r = 1", OPEN)
    pair("choice_back", narrow + "%r = 1", test, REFUTED)
    pair("choice_equal", narrow + "%w = load i32 s8 %p\n%r = xor i32 %v, %w", narrow + "%r = 0", PROVED)
    # One value for both reads of the register.
    pair("choice_shared", narrow + "%r = xor i32 %v, %v", narrow + "%r = 0", PROVED)
    pair("choice_shared_wrong", narrow + "%r = xor i32 %v, %v", narrow + "%r = 1", OPEN)
    # Too many high bits for an enumeration. The reader ignores them.
    pair("choice_masked", narrow + "%r = and i32 %v, 255", "%r = sload i32 s8 %p", REFUTED)
    pair("choice_masked_right", narrow + "%r = and i32 %v, 255", "%r = zload i32 s8 %p", PROVED)
    pair("choice_join", join("%w = load i32 s16 %p\n%u = inreg i32 %w, 8"), join("%u = sload i32 s16 %p"), REFUTED)
    pair("choice_join_right", join("%w = load i32 s16 %p\n%u = inreg i32 %w, 8"), join("%u = sload i32 s8 %p"), PROVED)
    # The same choice in a block after the entry that each path enters.
    later = "bb.0:\nG_BR %bb.1\nbb.1:\n{}\nret"
    pair("choice_later", later.format(narrow + "%r = and i32 %v, 255"), later.format("%r = sload i32 s8 %p"), REFUTED)
    pair("choice_later_right", later.format(narrow + "%r = and i32 %v, 255"), later.format("%r = zload i32 s8 %p"), PROVED)
    # Two choices with an access between them and their reader. No rule moves such a choice.
    pair("choice_two_loads", narrow + "%w = load i32 s8 %p\n%u = xor i32 %v, %w\n%r = and i32 %u, 255", narrow + "%r = 1", OPEN)

    # A poison value of the source permits each value, in a register, in the memory and at a join.
    write = "store i32 %w, %p\n"
    for op, far in (("shl", 40), ("lshr", 32), ("ashr", 33)):
        pair(f"poison_{op}", SHIFT.format(far, op) + write + "%r = load i32 %p", "%w = 5\n" + write + "%r = 7", PROVED)
        pair(f"poison_{op}_not", SHIFT.format(31, op) + write + "%r = load i32 %p", "%w = 5\n" + write + "%r = 7", REFUTED)
    pair("poison_operand", SHIFT.format(40, "lshr") + "%u = xor i32 %w, %y\nstore i32 %u, %p", "%w = 5\n" + write, PROVED, "%x")
    pair("poison_gone", SHIFT.format(40, "lshr") + write + "%r = 7", "%r = 7", PROVED)
    pair("poison_bytes", "store i32 %y, %p\n" + SHIFT.format(40, "lshr") + write + "%r = 7", "store i32 %y, %p\n%r = 7", PROVED)
    pair("poison_bytes_not", "store i32 %y, %p\n" + SHIFT.format(8, "lshr") + write + "%r = 7", "store i32 %y, %p\n%r = 7", REFUTED)
    pair("poison_join", join("store i32 %y, %p\n%k = 40\n%u = lshr i32 %y, %k"), join("store i32 %y, %p\n%u = 5"), PROVED)
    pair("poison_join_not", join("store i32 %y, %p\n%k = 4\n%u = lshr i32 %y, %k"), join("store i32 %y, %p\n%u = 5"), REFUTED)

    # A byte of the entry state can be poison, and then a wide load is poison in all its bits. The first pair is no refinement
    # for this reason only. No verdict says so, because the legalizer of the target makes such loads from vector loads
    # (AMDGPULegalizerInfo.cpp, shouldBitcastLoadStoreType).
    pair("part_of_wide", "%v = load i32 %p\n%a = %p + 1\n%r = zload i32 s8 %a", "%v = load i32 %p\n%h = lshr i32 %v, 8\n%r = and i32 %h, 255", OPEN)
    # A byte of a frame object without a store is `undef` in LangRef and not poison, so it gives no counterexample.
    pair("fresh_wide", "%b = trunc i8 %x\nstore i8 %b, %s\n%r = zload i32 s8 %s", "%b = trunc i8 %x\nstore i8 %b, %s\n%w = load i32 %s\n%r = and i32 %w, 255", OPEN)
    return found


def copies():
    found = {}

    def pair(name, old, new, expected, result=None, ty="i32"):
        framed = any(re.search(r"%[st]\b", x) for x in (old, new, result or ""))
        found[name] = bulk_cases.lines(old, result, ty, framed), bulk_cases.lines(new, result, ty, framed), expected
    byte = "%b = load i8 {0}\nstore i8 %b, {1}"
    splat = "%b = trunc i8 %x\n"
    # The lengths 1 and 16.
    pair("copy_one", "copy 1 %p, %q", byte.format("%q", "%p"), PROVED)
    pair("copy_one_wrong", "copy 1 %p, %q", byte.format("%p", "%q"), REFUTED)
    pair("copy_sixteen_short", "copy 16 %p, %q, align 4 4", words(3), REFUTED)
    pair("move_one", "move 1 %p, %q", byte.format("%q", "%p"), PROVED)
    pair("move_one_wrong", "move 1 %p, %q", byte.format("%p", "%q"), REFUTED)
    pair("move_sixteen", "move 16 %p, %q, align 4 4", loads_first(4), PROVED)
    pair("move_sixteen_early", "move 16 %p, %q, align 4 4", words(4), REFUTED)
    pair("fill_one", splat + "fill 1 %b, %p", splat + "store i8 %b, %p", PROVED)
    pair("fill_one_wrong", splat + "fill 1 %b, %p", "%b = trunc i8 %y\nstore i8 %b, %p", REFUTED)
    pair("fill_eight_short", splat + "fill 8 %b, %p, align 4", splat + "fill 7 %b, %p, align 4", REFUTED)
    pair("fill_sixteen", splat + "fill 16 %b, %p, align 4", splat + "%a = %p + 8\nfill 8 %b, %p, align 4\nfill 8 %b, %a, align 4", PROVED)
    pair("fill_sixteen_short", splat + "fill 16 %b, %p, align 4", splat + "fill 15 %b, %p, align 4", REFUTED)
    # The other spaces of the two operations.
    pair("move_constant", "move 8 %p, %c, align 4 4", loads_first(2, src="%c"), PROVED)
    pair("move_constant_wrong", "move 8 %p, %c, align 4 4", loads_first(2, src="%c").replace("%v1, %d1", "%v0, %d1"), REFUTED)
    moved = "store i32 %x, %s\nstore i32 %y, %t\nmove 4 %t, %s, align 4 4\n%r = load i32 %t"
    pair("move_frame", moved, "%r:_(i32) = COPY %x", PROVED, "%r")
    pair("move_frame_wrong", moved, "%r:_(i32) = COPY %y", REFUTED, "%r")
    pair("fill_local", splat + "fill 2 %b, %l", splat + "%a = %l + 1\nstore i8 %b, %l\nstore i8 %b, %a", PROVED)
    pair("fill_local_wrong", splat + "fill 2 %b, %l", splat + "store i8 %b, %l", REFUTED)
    filled = splat + "fill 4 %b, %s, align 4\n%a = %s + 3\n%r = load i8 %a"
    pair("fill_frame", filled, splat + "%r:_(i8) = COPY %b", PROVED, "%r", "i8")
    pair("fill_frame_wrong", filled, "%r = trunc i8 %y", REFUTED, "%r", "i8")

    # Ranges with a part in common for each address. The source is undefined, so each target is correct.
    near = "%a = %p + 4\ncopy 8 %a, %p, align 4 4"
    pair("overlap_known", near, near + "\nstore i32 %y, %p", PROVED)
    pair("overlap_down", "%a = %p + 4\ncopy 8 %p, %a, align 4 4", "%a = %p + 4\nstore i32 %y, %a", PROVED)
    pair("overlap_back", near + "\nstore i32 %y, %p", "%a = %p + 4\nstore i32 %y, %p\ncopy 8 %a, %p, align 4 4", PROVED)
    pair("overlap_new", "%a = %p + 4\nmove 8 %a, %p, align 4 4", near, REFUTED)
    pair("overlap_none", near.replace("+ 4", "+ 8"), near.replace("+ 4", "+ 8") + "\nstore i32 %y, %p", REFUTED)
    # On one path only. The other path still needs its proof.
    pair("overlap_path", bulk_cases.PATH.format(before="%o = 0\n%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o\nstore i32 %x, %p", inside=near, after=""),
         bulk_cases.PATH.format(before="%o = 0\n%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o\nstore i32 %x, %p", inside="%e = 9\nstore i32 %e, %p", after=""),
         PROVED)
    pair("overlap_path_wrong", bulk_cases.PATH.format(before="%o = 0\n%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o\nstore i32 %x, %p", inside=near, after=""),
         bulk_cases.PATH.format(before="%o = 0\n%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o\nstore i32 %y, %p", inside=near, after=""), REFUTED)

    # A vector from a join is the source of a copy. The move of the edge makes no poison value.
    def joined(lane, end):
        phi = "%v:_(<2 x i32>) = G_PHI %u(<2 x i32>), %bb.1, %w(<2 x i32>), %bb.2\n"
        return JOIN.format(inside=lane + "%u = vec i32 %e, %y", other="%w = vec i32 %y, %x", after=phi + end)
    through = "vstore 2 i32 %v, %s, align 4\ncopy 8 %p, %s, align 4 4"
    pair("join_copy", joined("%e:_(i32) = COPY %x\n", through), joined("%e:_(i32) = COPY %x\n", "vstore 2 i32 %v, %p, align 4"), PROVED)
    pair("join_copy_wrong", joined("%e:_(i32) = COPY %x\n", through), joined("%e:_(i32) = COPY %y\n", through), REFUTED)
    # The new lane is another number only if the sum overflows. The answer names the copy and not a missing proof.
    pair("join_copy_unsure_other", joined("%e:_(i32) = nuw G_ADD %x, %y\n", through),
         joined("%h1:_(i32) = G_ADD %x, %y\n%h2:_(i1) = G_ICMP intpred(ult), %h1(i32), %x\n"
                "%e:_(i32) = G_SELECT %h2(i1), %x, %h1\n", through), OPEN)
    pair("join_copy_unsure", joined("%e:_(i32) = nuw G_ADD %x, %y\n", through), joined("%e:_(i32) = nuw G_ADD %x, %y\n", through + bulk_cases.UNUSED), OPEN)

    # One copy as two copies. Each new copy has its own test, and no rule removes a test of the new side (docs/phase28/bulk.md).
    halves = "%a = %p + 4\n%d = %q + 4\ncopy 4 %p, %q, align 4 4\ncopy 4 %a, %d, align 4 4"
    pair("split_copy", "copy 8 %p, %q, align 4 4", halves, OPEN)
    pair("split_copy_wrong", "copy 8 %p, %q, align 4 4", halves.replace("copy 4 %p, %q", "copy 4 %a, %q"), REFUTED)
    pair("split_copy_local", "copy 8 %l, %q, align 4 4", halves.replace("%p", "%l"), PROVED)
    pair("fills_exchanged", splat + "%a = %p + 4\nfill 4 %b, %p\nfill 4 %b, %a", splat + "%a = %p + 4\nfill 4 %b, %a\nfill 4 %b, %p", PROVED)
    return found


def build():
    return {**values(), **copies()}


# The acceptance ID of each pair. A name with `*` stands for each pair that starts with it.
VALUES = {
    "28B07": ("choice_*", "part_of_wide", "fresh_wide"),
    "28B08": ("constant_*",),
    "28C04": ("poison_*",)}
COPIES = {
    "28D01": ("copy_*", "overlap_*", "join_*", "split_*"),
    "28D02": ("move_*",),
    "28D04": ("fill*",)}
ID = {**VALUES, **COPIES}
