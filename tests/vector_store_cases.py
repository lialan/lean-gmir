"""MIR pairs for stores of fixed-length vectors (28C04, and the rows for vector stores of 28A13 to 28A15).

Each entry is (source, target, expectation), and the expectations were written before the first run. OPEN means that the
function must get no verdict. The short forms are those of form_cases.py, and also:

    %v = vec N T %a, %b            G_BUILD_VECTOR
    vstore N T %v, %p [, flags]    G_STORE of <N x T>
"""
import re

import form_cases
import memory_cases
from flag_cases import OPEN, PROVED, REFUTED

TWO = "%v = vec 2 i32 %x, %y\n"
HIGH = "%a = %p + 4\n"
SMALL = "%b0 = trunc i8 %x\n%b1 = trunc i8 %y\n"
# A shift by the width is poison.
POISON = "%g = shl i32 %x, 32\n"


def expand(text):
    out = []
    for line in filter(None, map(str.strip, text.splitlines())):
        if m := re.fullmatch(r"(%\w+) = vec (\d+) (i\d+) (.*)", line):
            values = ", ".join(f"{x}({m[3]})" for x in m[4].split(", "))
            line = f"{m[1]}:_(<{m[2]} x {m[3]}>) = G_BUILD_VECTOR {values}"
        elif m := re.fullmatch(r"vstore (\d+) (\w+) (%\w+), (%\w+)(?:, (.*))?", line):
            space = "p5" if m[4] in memory_cases.FRAME else memory_cases.INPUTS.get(m[4], ("p1",))[0]
            kind = f"<{m[1]} x {m[2].replace('i', 's')}>"
            more = memory_cases.operand("store", "i1", int(space[1:]), m[5] or "").replace("(s1)", f"({kind})")
            line = f"G_STORE {m[3]}(<{m[1]} x {m[2]}>), {m[4]}({space}) {more}"
        out.append(line)
    return "\n".join(out)


def build():
    found = {}

    def pair(name, old, new, expected, result="%r", ty="i32"):
        framed = any(re.search(r"%[st]\b", x) for x in (old, new, result or ""))
        found[name] = (*(form_cases.lines(expand(x), result, ty, framed) for x in (old, new)), expected)

    # The layout: lane 0 is at the lowest address.
    kept = TWO + "vstore 2 i32 %v, %p\n"
    pair("round_low", kept + "%r = load i32 %p", kept + "%r:_(i32) = COPY %x", PROVED)
    pair("round_high", kept + HIGH + "%r = load i32 %a", kept + "%r:_(i32) = COPY %y", PROVED)
    pair("round_high_wrong", kept + HIGH + "%r = load i32 %a", kept + "%r:_(i32) = COPY %x", REFUTED)
    pair("round_vector", kept + "%u = vload 2 i32 %p\n%r = lane 2 i32 %u, 1", kept + "%r:_(i32) = COPY %y", PROVED)
    pair("round_deleted", kept + "%r = load i32 %p", "%r:_(i32) = COPY %x", REFUTED)

    # One vector store and the stores of its lanes.
    split = "store i32 %x, %p, align 8\n" + HIGH + "store i32 %y, %a\n"
    pair("merged", split, kept, PROVED, None)
    pair("split", kept, split, PROVED, None)
    crossed = "%v = vec 2 i32 %y, %x\nvstore 2 i32 %v, %p\n"
    pair("swapped", kept, crossed, REFUTED, None)
    pair("merged_swapped", split, crossed, REFUTED, None)
    pair("split_missing", kept, "store i32 %x, %p, align 8\n", REFUTED, None)

    # The bytes next to the vector.
    pair("neighbour", SMALL + "%v = vec 2 i8 %b0, %b1\nvstore 2 i8 %v, %p, align 4\n",
         SMALL + "%v = vec 4 i8 %b0, %b1, %b0, %b1\nvstore 4 i8 %v, %p, align 4\n", REFUTED, None)
    pair("neighbour_kept", SMALL + "%v = vec 2 i8 %b0, %b1\n%a = %p + 2\n%r = load i16 %a, align 2\nvstore 2 i8 %v, %p, align 4\n",
         SMALL + "%v = vec 2 i8 %b0, %b1\n%a = %p + 2\nvstore 2 i8 %v, %p, align 4\n%r = load i16 %a, align 2\n", PROVED, ty="i16")

    # A poison lane makes only its own bytes poison. A poison i64 makes all of them poison.
    half = POISON + "%v = vec 2 i32 %g, %y\nvstore 2 i32 %v, %p\n"
    pair("poison_other", half + HIGH + "%r = load i32 %a", half + "%r:_(i32) = COPY %y", PROVED)
    # The rule `poison`: a poison lane of the old side stands for each value of the new side.
    pair("poison_filled", half, kept, PROVED, None)
    pair("poison_made", kept, half, REFUTED, None)
    whole = POISON + "%zl = zext i64 %g\n%zy = zext i64 %y\n%h = shl i64 %zy, 32\n%w = or i64 %h, %zl\nstore i64 %w, %p\n"
    pair("poison_whole", half, whole, REFUTED, None)

    # The alignment is a promise about the complete range.
    weak = TWO + "vstore 2 i32 %v, %p, align 4\n"
    pair("align_weaker", kept, weak, PROVED, None)
    pair("align_stronger", weak, kept, REFUTED, None)

    # A dead vector store, other address spaces and a store on one path only.
    pair("dead", crossed.replace("%v", "%g") + kept, kept, PROVED, None)
    pair("dead_part", crossed.replace("%v", "%g") + "store i32 %x, %p\n", "store i32 %x, %p, align 8\n", REFUTED, None)
    pair("local", TWO + "vstore 2 i32 %v, %l\n%r = load i32 %l", TWO + "vstore 2 i32 %v, %l\n%r:_(i32) = COPY %x", PROVED)
    pair("frame", TWO + "vstore 2 i32 %v, %s, align 4\n%r = load i32 %s", "%r:_(i32) = COPY %x", PROVED)
    path = form_cases.DIAMOND.replace("{phi}\n", "")
    pair("path", path.format(before=TWO, one="vstore 2 i32 %v, %p", two="", after=""),
         path.format(before=TWO, one="store i32 %x, %p, align 8\n" + HIGH + "store i32 %y, %a", two="", after=""), PROVED, None)
    pair("path_always", path.format(before=TWO, one="vstore 2 i32 %v, %p", two="", after=""),
         path.format(before=TWO + "vstore 2 i32 %v, %p", one="", two="", after=""), REFUTED, None)

    # 28A14: a new vector store, also if only its complete range needs more than the source.
    pair("new_store", "", kept, REFUTED, "%x")
    pair("new_range", "store i32 %x, %p, align 8\n", kept, REFUTED, None)

    # 28A14: no verdict, and the answer names the reason. With a register result, a dropped effect would give PROVED.
    more = "%r:_(i32) = COPY %x"
    store = TWO + "G_STORE %v(<2 x i32>), %p(p1) :: "
    for name, text in dict(
            volatile=store + "(volatile store (<2 x s32>), addrspace 1)",
            atomic=store + "(store release (<2 x s32>), addrspace 1)",
            nontemporal=store + "(non-temporal store (<2 x s32>), addrspace 1)",
            other_shape=store + "(store (s64), addrspace 1)",
            narrow=store + "(store (<2 x s16>), addrspace 1)",
            two=store + "(store (<2 x s32>), addrspace 1), (store (<2 x s32>), addrspace 1)",
            bits="%k = trunc i1 %x\n%v:_(<8 x i1>) = G_BUILD_VECTOR " + ", ".join(["%k(i1)"] * 8) + "\nvstore 8 i1 %v, %p",
            odd_alignment="%v = vec 3 i32 %x, %y, %x\nvstore 3 i32 %v, %p",
            pointers="%v:_(<2 x p1>) = G_BUILD_VECTOR %p(p1), %q(p1)\nG_STORE %v(<2 x p1>), %p(p1) :: (store (<2 x p1>), addrspace 1)",
            ).items():
        verdict = REFUTED if name == "odd_alignment" else OPEN
        pair("gap_" + name, text + "\n" + more, more, verdict)
        pair("gap_" + name + "_new", more, text + "\n" + more, verdict)
    return found


ID = {
    "28C04": ("round_*", "merged*", "split*", "swapped", "neighbour*", "poison_*", "align_*", "dead*", "local", "frame", "path*"),
    "28A14.store": ("new_*", "gap_*")}
