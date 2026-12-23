"""MIR pairs for the summary of the memory effects of a region (28C14 and 28C15).

Each entry is (source, target, expectation), and the expectations were written before the first run. OPEN means that the
function must get no verdict. The short forms are those of store_cases.py. The blocks 0, 1 and 2 of `PATH` are three
regions. Block 1 runs only for n != 0. The block 1 of `LOOP` runs three times.
"""
import re

import store_cases
from flag_cases import PROVED, REFUTED
from store_cases import ANY, LOOP, PATH

# An address that needs a loaded value: %a = p + 4 * (the byte at q).
CELL = "%i8 = load i8 %q\n%w8 = zext i64 %i8\n%t2 = 2\n%m8:_(i64) = G_SHL %w8, %t2(i32)\n%a = %p + %m8\n"
NEXT = CELL.replace("%i8", "%j8").replace("%w8", "%k8").replace("%t2", "%t3").replace("%m8", "%o8").replace("%a ", "%c2 ")


def build():
    found = {}

    def pair(name, old, new, expected, result="%r", ty="i32"):
        framed = any(re.search(r"%[st]\b", x) for x in (old, new, result or ""))
        found[name] = store_cases.lines(old, result, ty, framed), store_cases.lines(new, result, ty, framed), expected

    def path(name, blocks, changed, expected, *more, **fields):
        old, new = (PATH.format(before=ANY + b[0], inside=b[1], after=b[2]) for b in (blocks, changed))
        pair(name, old, new, expected, *more, **fields)

    def loop(name, blocks, changed, expected, *more, **fields):
        old, new = (LOOP.format(before=b[0], inside=b[1], after=b[2]) for b in (blocks, changed))
        pair(name, old, new, expected, *more, **fields)

    # 28C14: a complete region goes away. Its reads change nothing, and its writes stay visible.
    reads = "%v = load i32 %p\n%u = add i32 %v, 1\n%v2 = load i32 %q"
    path("region_reads", ("", reads, ""), ("", "", ""), PROVED, None)
    path("region_reads_new", ("", "", ""), ("", reads, ""), REFUTED, None)
    path("region_writes", ("", "%v = load i32 %p\nstore i32 %x, %q", ""), ("", "", ""), REFUTED, None)
    path("region_frame", ("", "store i32 %x, %s\n%v = load i32 %s\nstore i32 %v, %t", ""), ("", "", ""), PROVED, None)
    # The region writes only the frame objects, so the value at %p stays known (frame condition).
    first = "%v = load i32 %p"
    path("region_keeps", (first, "store i32 %y, %s\n%z2 = load i32 %s\nstore i32 %z2, %t", "%r = load i32 %p"),
         (first, "", "%r:_(i32) = COPY %v"), PROVED)
    path("region_changes", (first, "%z2 = load i32 %q\nstore i32 %y, %p", "%r = load i32 %p"), (first, "", "%r:_(i32) = COPY %v"), REFUTED)
    # Later stores cover each write of the region.
    path("region_covered", ("", "%v = load i32 %q\nstore i32 %x, %p", "store i32 %y, %p"), ("", "", "store i32 %y, %p"), PROVED, None)
    path("region_covered_part", ("%h = trunc i16 %y", "%v = load i32 %q\nstore i32 %x, %p", "store i16 %h, %p"),
         ("%h = trunc i16 %y", "", "store i16 %h, %p"), REFUTED, None)
    # The address of the store comes from a load in the region. The summary has the complete store.
    path("region_unknown", ("", CELL + "store i32 %x, %a", "store i32 %y, %p"), ("", "", "store i32 %y, %p"), REFUTED, None)
    # The guard of an access.
    path("guard_kept", ("", "store i32 %y, %p", "%r:_(i32) = COPY %x"), ("", "store i32 %y, %p", "%r = add i32 %x, 0"), PROVED)
    path("guard_removed", ("", "store i32 %y, %p", ""), ("", "", "store i32 %y, %p"), REFUTED, None)
    path("guard_added", ("", "", "store i32 %y, %p"), ("", "store i32 %y, %p", ""), REFUTED, None)
    # An address that another region computed from the memory.
    path("address_forward", (CELL + "store i32 %x, %a", "", "%r = load i32 %a"), (CELL + "store i32 %x, %a", "", "%r:_(i32) = COPY %x"),
         PROVED)
    path("address_stale", (CELL + "store i32 %x, %a", "%b1 = trunc i8 %y\nstore i8 %b1, %q", NEXT + "%r = load i32 %c2"),
         (CELL + "store i32 %x, %a", "%b1 = trunc i8 %y\nstore i8 %b1, %q", "%r:_(i32) = COPY %x"), REFUTED)
    # One address register and two states of the memory.
    path("state_new", (first, "store i32 %y, %p", "%r = load i32 %p"), (first, "store i32 %y, %p", "%r:_(i32) = COPY %v"), REFUTED)
    path("state_same", (first, "%v2 = load i32 %q", "%r = load i32 %p"), (first, "%v2 = load i32 %q", "%r:_(i32) = COPY %v"), PROVED)
    # Nothing shows that %p and %q are apart.
    path("alias_unknown", ("store i32 %x, %p", "%v = load i32 %n0\nstore i32 %y, %q".replace("%n0", "%q"), "%r = load i32 %p"),
         ("store i32 %x, %p", "store i32 %y, %q", "%r:_(i32) = COPY %x"), REFUTED)

    # 28C15: the order of the accesses, and the condition of each one.
    read_write = "%v = load i32 %p\n%u = add i32 %v, %x\nstore i32 %u, %p\n"
    pair("order_read_write", read_write + "%r:_(i32) = COPY %v", read_write + "%r = add i32 %v, 0", PROVED)
    pair("order_read_write_swapped", "%v = load i32 %p\nstore i32 %x, %p\n%r:_(i32) = COPY %v",
         "store i32 %x, %p\n%v = load i32 %p\n%r:_(i32) = COPY %v", REFUTED)
    write_read = "store i32 %x, %p\n%v = load i32 %q\n"
    pair("order_write_read", write_read + "%r:_(i32) = COPY %v", write_read + "%r = add i32 %v, 0", PROVED)
    pair("order_write_read_swapped", write_read + "%r:_(i32) = COPY %v", "%v = load i32 %q\nstore i32 %x, %p\n%r:_(i32) = COPY %v", REFUTED)
    apart = "store i32 %x, %p\n%a = %p + 4\n%v = load i32 %a\n"
    pair("order_apart_swapped", apart + "%r:_(i32) = COPY %v", "%a = %p + 4\n%v = load i32 %a\nstore i32 %x, %p\n%r:_(i32) = COPY %v", PROVED)
    branch = "%v = load i32 %p\n%u = add i32 %v, 1\nstore i32 %u, %p"
    path("order_branch", ("", branch, "%r:_(i32) = COPY %x"), ("", branch, "%r = add i32 %x, 0"), PROVED)
    path("order_branch_moved", ("", branch, "%r = load i32 %p"), ("%r = load i32 %p", branch, ""), REFUTED)
    loop("order_loop", ("", branch, "%r:_(i32) = COPY %x"), ("", branch, "%r = add i32 %x, 0"), PROVED)
    loop("order_loop_moved", ("", branch, ""), ("%v = load i32 %p", "%u = add i32 %v, 1\nstore i32 %u, %p", ""), REFUTED, None)
    # Two regions use one object.
    path("order_shared", ("store i32 %x, %p", "%v = load i32 %p\nstore i32 %v, %q", "%r:_(i32) = COPY %x"),
         ("store i32 %x, %p", "store i32 %x, %q", "%r = add i32 %x, 0"), PROVED)
    path("order_shared_moved", ("store i32 %x, %p", "%v = load i32 %q\nstore i32 %v, %p", "%r = load i32 %p"),
         ("", "%v = load i32 %q\nstore i32 %v, %p", "store i32 %x, %p\n%r:_(i32) = COPY %x"), REFUTED)
    return found


ID = {
    "28C14": ("region_*", "guard_*", "address_*", "state_*", "alias_*"),
    "28C15": ("order_*",)}
