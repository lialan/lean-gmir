"""MIR pairs for forwarding, dead stores and accesses with other sizes (28C10 to 28C13).

Each entry is (source, target, expectation), and the expectations were written before the first run. OPEN means that the
function must get no verdict. The short forms are those of store_cases.py.

The demonstrations of the assignment are `forward*` (28C10), `part_word*` (28C11), `dead_*` (28C12) and `merge_*` (28C13).
"""
import re

import store_cases
from flag_cases import OPEN, PROVED, REFUTED
from store_cases import ANY, LOOP, PATH

# The four bytes of %x, the first one at %p.
BYTES = "%b0 = trunc i8 %x\n%h1 = lshr i32 %x, 8\n%b1 = trunc i8 %h1\n%h2 = lshr i32 %x, 16\n%b2 = trunc i8 %h2\n" \
        "%h3 = lshr i32 %x, 24\n%b3 = trunc i8 %h3\n%a1 = %p + 1\n%a2 = %p + 2\n%a3 = %p + 3\n"
HALVES = "%lo = trunc i16 %x\n%sh = lshr i32 %x, 16\n%hi = trunc i16 %sh\n%a2 = %p + 2\n"


def build():
    found = {}

    def pair(name, old, new, expected, result="%r", ty="i32"):
        framed = any(re.search(r"%[st]\b", x) for x in (old, new, result or ""))
        found[name] = store_cases.lines(old, result, ty, framed), store_cases.lines(new, result, ty, framed), expected

    # 28C10: the load of a stored value. The store stays, because the caller can read the memory.
    kept = "store i32 %x, %p\n"
    pair("forward", kept + "%r = load i32 %p", kept + "%r:_(i32) = COPY %x", PROVED)
    pair("forward_back", kept + "%r:_(i32) = COPY %x", kept + "%r = load i32 %p", PROVED)
    pair("forward_deleted", kept + "%r = load i32 %p", "%r:_(i32) = COPY %x", REFUTED)
    pair("forward_wrong", kept + "%r = load i32 %p", kept + "%r:_(i32) = COPY %y", REFUTED)
    pair("forward_frame", "store i32 %x, %s\n%r = load i32 %s", "%r:_(i32) = COPY %x", PROVED)
    pair("forward_local", "store i32 %x, %l\n%r = load i32 %l", "store i32 %x, %l\n%r:_(i32) = COPY %x", PROVED)
    pair("forward_path", PATH.format(before=ANY + kept, inside="%u = add i32 %x, 1", after="%r = load i32 %p"),
         PATH.format(before=ANY + kept, inside="%u = add i32 %x, 1", after="%r:_(i32) = COPY %x"), PROVED)

    # 28C11: a part of a stored value. The bytes at p + 1 and p + 2 of 0x11223344 are 0x33 and 0x22.
    word = "%v = 287454020\nstore i32 %v, %p, align 1\n%a = %p + 1\n"
    pair("part_word", word + "%r = load i16 %a, align 1", word + "%r = 8755 i16", PROVED, ty="i16")
    pair("part_word_swapped", word + "%r = load i16 %a, align 1", word + "%r = 13090 i16", REFUTED, ty="i16")
    pair("part_word_deleted", word + "%r = load i16 %a, align 1", "%r = 8755 i16", REFUTED, ty="i16")
    free = "store i32 %x, %p, align 1\n%a = %p + 1\n"
    pair("part_any", free + "%r = load i16 %a, align 1", free + "%h = lshr i32 %x, 8\n%r = trunc i16 %h", PROVED, ty="i16")
    pair("part_any_high", free + "%r = load i16 %a, align 1", free + "%h = lshr i32 %x, 16\n%r = trunc i16 %h", REFUTED, ty="i16")
    # Each execution of the source is undefined, because p and p + 1 are both even. No rule shows it.
    pair("part_aligned", "store i32 %x, %p\n%a = %p + 1\n%r = load i16 %a", "store i32 %x, %p\n%r = 8755 i16", OPEN, ty="i16")
    mix = HALVES.replace("%hi = trunc i16 %sh\n", "%hi = trunc i16 %y\n")
    two = mix + "store i16 %lo, %p, align 4\nstore i16 %hi, %a2\n"
    pair("part_two", two + "%r = load i32 %p", two + "%zl = zext i32 %lo\n%zh = zext i32 %hi\n%sl = shl i32 %zh, 16\n%r = or i32 %zl, %sl",
         PROVED)
    pair("part_two_swapped", two + "%r = load i32 %p",
         two + "%zl = zext i32 %lo\n%zh = zext i32 %hi\n%sl = shl i32 %zl, 16\n%r = or i32 %zh, %sl", REFUTED)
    over = "%b = trunc i8 %y\nstore i32 %x, %p\n%a = %p + 1\nstore i8 %b, %a\n"
    mixed = "%m = and i32 %x, 4294902015\n%zb = zext i32 %b\n%zs = shl i32 %zb, 8\n%r = or i32 %m, %zs"
    pair("part_over", over + "%r = load i32 %p", over + mixed, PROVED)
    pair("part_over_stale", over + "%r = load i32 %p", over + "%r:_(i32) = COPY %x", REFUTED)
    pair("part_over_place", over + "%r = load i32 %p", over + mixed.replace("%zb, 8", "%zb, 16"), REFUTED)
    # A narrow load of a value that a wide load already gave, and the reverse. The first expectation of `part_load` was
    # PROVED. It is wrong: if the byte at %p is poison, %v is poison, but the byte at %p + 1 can have a value.
    pair("part_load", "%v = load i32 %p\n%a = %p + 1\n%r = load i8 %a", "%v = load i32 %p\n%h = lshr i32 %v, 8\n%r = trunc i8 %h",
         OPEN, ty="i8")
    pair("part_load_offset", "%v = load i32 %p\n%a = %p + 1\n%r = load i8 %a", "%v = load i32 %p\n%h = lshr i32 %v, 16\n%r = trunc i8 %h",
         REFUTED, ty="i8")
    narrow = "%lv = load i16 %p, align 4\n%a2 = %p + 2\n%hv = load i16 %a2\n"
    joined = "%zl = zext i32 %lv\n%zh = zext i32 %hv\n%sl = shl i32 %zh, 16\n%r = or i32 %zl, %sl"
    pair("part_load_join", narrow + joined, "%r = load i32 %p", PROVED)
    pair("part_load_join_swapped", narrow + joined.replace("%lv", "%t0").replace("%hv", "%lv").replace("%t0", "%hv"), "%r = load i32 %p",
         REFUTED)
    pair("part_load_join_stale", narrow + "store i32 %y, %p\n" + joined, "store i32 %y, %p\n%r = load i32 %p", REFUTED)
    pair("part_load_split", "%r = load i32 %p", narrow + joined, PROVED)
    pair("part_load_split_wrong", "%r = load i32 %p", narrow.replace("+ 2", "+ 4") + joined, REFUTED)

    # 28C12: the second store writes every byte of the first one, and nothing reads the memory between them.
    pair("dead_full", "store i32 %x, %p\nstore i32 %y, %p", "store i32 %y, %p", PROVED, None)
    pair("dead_wide", "%a2 = %p + 2\n%h = trunc i16 %x\nstore i16 %h, %a2\nstore i32 %y, %p", "store i32 %y, %p", PROVED, None)
    pair("dead_two", "store i32 %y, %p\n" + HALVES + "store i16 %lo, %p, align 4\nstore i16 %hi, %a2",
         HALVES + "store i16 %lo, %p, align 4\nstore i16 %hi, %a2", PROVED, None)
    pair("dead_two_order", "store i32 %y, %p\n" + HALVES + "store i16 %hi, %a2\nstore i16 %lo, %p, align 4",
         HALVES + "store i16 %lo, %p, align 4\nstore i16 %hi, %a2", PROVED, None)
    # The first store and the second one have two common bytes, and each of them has two others.
    over = "%a2 = %p + 2\n%h = trunc i16 %y\n", "store i32 %x, %p\n", "store i32 %y, %a2, align 2\n", "store i16 %h, %p, align 4"
    pair("dead_over", "".join(over), over[0] + over[2] + over[3], PROVED, None)
    pair("dead_over_part", "".join(over[:3]), over[0] + over[2], REFUTED, None)
    pair("dead_part", "store i32 %x, %p\n%h = trunc i16 %y\nstore i16 %h, %p", "%h = trunc i16 %y\nstore i16 %h, %p", REFUTED, None)
    pair("dead_first_kept", "store i32 %x, %p\nstore i32 %y, %p", "store i32 %x, %p", REFUTED, None)
    pair("dead_read", "store i32 %x, %p\n%r = load i32 %p\nstore i32 %y, %p", "%r = load i32 %p\nstore i32 %y, %p", REFUTED)
    pair("dead_read_forward", "store i32 %x, %p\n%r = load i32 %p\nstore i32 %y, %p", "%r:_(i32) = COPY %x\nstore i32 %y, %p", PROVED)
    pair("dead_read_apart", "store i32 %x, %p\n%a = %p + 4\n%r = load i32 %a\nstore i32 %y, %p", "%a = %p + 4\n%r = load i32 %a\nstore i32 %y, %p",
         PROVED)
    pair("dead_read_any", "store i32 %x, %p\n%r = load i32 %q\nstore i32 %y, %p", "%r = load i32 %q\nstore i32 %y, %p", REFUTED)
    # Block 1 runs only for n != 0. Block 2 runs always.
    pair("dead_paths", PATH.format(before=ANY + "store i32 %x, %p", inside="%u = add i32 %x, 1", after="store i32 %y, %p"),
         PATH.format(before=ANY, inside="%u = add i32 %x, 1", after="store i32 %y, %p"), PROVED, None)
    pair("dead_paths_skipped", PATH.format(before=ANY + "store i32 %x, %p", inside="store i32 %y, %p", after=""),
         PATH.format(before=ANY, inside="store i32 %y, %p", after=""), REFUTED, None)
    pair("dead_paths_part", PATH.format(before=ANY + "%h = trunc i16 %y\nstore i32 %x, %p", inside="", after="store i16 %h, %p"),
         PATH.format(before=ANY + "%h = trunc i16 %y", inside="", after="store i16 %h, %p"), REFUTED, None)
    pair("dead_loop", LOOP.format(before="store i32 %x, %p", inside="store i32 %y, %p", after=""),
         LOOP.format(before="", inside="store i32 %y, %p", after=""), PROVED, None)
    pair("dead_loop_part", LOOP.format(before="%h = trunc i16 %y\nstore i32 %x, %p", inside="store i16 %h, %p", after=""),
         LOOP.format(before="%h = trunc i16 %y", inside="store i16 %h, %p", after=""), REFUTED, None)

    # 28C13: neighbors become one access. The alignment 4 of the first store shows that the range has an end in the space.
    halves = HALVES + "store i16 %lo, %p, align 4\nstore i16 %hi, %a2\n"
    pair("merge_halves", halves, "store i32 %x, %p", PROVED, None)
    pair("merge_halves_order", HALVES + "store i16 %hi, %a2\nstore i16 %lo, %p, align 4\n", "store i32 %x, %p", PROVED, None)
    pair("merge_halves_back", "store i32 %x, %p", halves, PROVED, None)
    pair("merge_halves_swapped", HALVES + "store i16 %hi, %p, align 4\nstore i16 %lo, %a2\n", "store i32 %x, %p", REFUTED, None)
    four = "store i8 %b0, %p, align 4\nstore i8 %b1, %a1\nstore i8 %b2, %a2\nstore i8 %b3, %a3\n"
    pair("merge_bytes", BYTES + four, "store i32 %x, %p", PROVED, None)
    pair("merge_bytes_back", "store i32 %x, %p", BYTES + four, PROVED, None)
    pair("merge_bytes_two", BYTES + four, HALVES + "store i16 %lo, %p, align 4\nstore i16 %hi, %a2", PROVED, None)
    pair("merge_constants", "%u = 4386 i16\n%v = 13124 i16\n%a2 = %p + 2\nstore i16 %v, %p, align 4\nstore i16 %u, %a2\n",
         "%w = 287454020\nstore i32 %w, %p", PROVED, None)
    pair("merge_constants_order", "%u = 4386 i16\n%v = 13124 i16\n%a2 = %p + 2\nstore i16 %v, %p, align 4\nstore i16 %u, %a2\n",
         "%w = 860098850\nstore i32 %w, %p", REFUTED, None)
    pair("merge_local", halves.replace("%p", "%l"), "store i32 %x, %l", PROVED, None)
    packed = "%zl = zext i32 %lo\n%zh = zext i32 %hi\n%sl = shl i32 %zh, 16\n%v = or i32 %zl, %sl\nstore i32 %v, %p"
    # Both physical inputs are defined at entry, so packing preserves both halves.
    pair("merge_values_defined", two, mix + packed, OPEN, None)
    # With defined inputs, a shift by at least 32 poisons only the high half before packing.
    parts = HALVES.replace("lshr i32 %x, 16", "lshr i32 %y, %x")
    pair("merge_values", parts + "store i16 %lo, %p, align 4\nstore i16 %hi, %a2", parts + packed, REFUTED, None)
    # Only 2-byte alignment: a range with the last and the first bytes of the space is an entry state of the claim.
    pair("merge_weak", HALVES + "store i16 %lo, %p\nstore i16 %hi, %a2\n", "store i32 %x, %p, align 2", OPEN, None)
    pair("merge_weak_local", (HALVES + "store i16 %lo, %p\nstore i16 %hi, %a2\n").replace("%p", "%l"),
         "store i32 %x, %l, align 2", OPEN, None)
    pair("merge_weak_aligned", HALVES + "store i16 %lo, %p\nstore i16 %hi, %a2\n", "store i32 %x, %p", REFUTED, None)
    # A hole: the bytes 2 and 3 are not written by the source.
    pair("merge_hole", "%b0 = trunc i16 %x\n%a4 = %p + 4\nstore i16 %b0, %p, align 8\nstore i32 %y, %a4\n",
         "%zx = zext i64 %x\n%w = zext i64 %y\n%t2 = 32\n%h:_(i64) = G_SHL %w, %t2(i32)\n%v = or i64 %zx, %h\nstore i64 %v, %p", REFUTED, None)
    pair("merge_two_objects", "%lo = trunc i16 %x\n%sh = lshr i32 %x, 16\n%hi = trunc i16 %sh\nstore i16 %lo, %p, align 4\nstore i16 %hi, %q\n",
         "store i32 %x, %p", REFUTED, None)
    # AMDGPU can read through the source alignment. Keep the same alignment on both sides of each shorter-range control.
    beyond = "%lv = load i16 %p, align {}\n%r = zext i32 %lv"
    hole = ("%b = load i8 %p, align {}\n%a3 = %p + 3\n%d = load i8 %a3\n%zb = zext i32 %b\n%zc = zext i32 %d\n"
            "%s3 = shl i32 %zc, 24\n%r = or i32 %zb, %s3")
    pair("merge_load_beyond", beyond.format(4), "%v = load i32 %p\n%r = and i32 %v, 65535", "UNKNOWN")
    pair("merge_load_hole", hole.format(4), "%v = load i32 %p\n%r = and i32 %v, 4278190335", "UNKNOWN")
    pair("merge_load_beyond_short", beyond.format(2), "%v = load i32 %p, align 2\n%r = and i32 %v, 65535", REFUTED)
    # The bytes between two accesses of one pointer are in one object, so the new side can read them (grantsSpans).
    pair("merge_load_hole_short", hole.format(1), "%v = load i32 %p, align 1\n%r = and i32 %v, 4278190335", "UNKNOWN")
    pair("merge_between", HALVES + "store i16 %lo, %p, align 4\n%r = load i16 %a2\nstore i16 %hi, %a2",
         "store i32 %x, %p\n%a2 = %p + 2\n%r = load i16 %a2", REFUTED, ty="i16")
    pair("merge_between_apart", HALVES + "store i16 %lo, %p, align 4\n%a8 = %p + 8\n%r = load i16 %a8\nstore i16 %hi, %a2",
         "%a8 = %p + 8\n%r = load i16 %a8\nstore i32 %x, %p", PROVED, ty="i16")
    pair("merge_paths", PATH.format(before=ANY + HALVES + "store i16 %lo, %p, align 4", inside="", after="store i16 %hi, %a2"),
         PATH.format(before=ANY, inside="", after="store i32 %x, %p"), PROVED, None)
    pair("merge_paths_skipped", PATH.format(before=ANY + HALVES + "store i16 %lo, %p, align 4", inside="store i16 %hi, %a2", after=""),
         PATH.format(before=ANY, inside="store i32 %x, %p", after=""), REFUTED, None)
    return found


ID = {
    "28C10": ("forward*",),
    "28C11": ("part_*",),
    "28C12": ("dead_*",),
    "28C13": ("merge_*",)}
