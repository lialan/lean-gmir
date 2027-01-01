"""MIR pairs for copies and fills of a fixed length (28D01 to 28D04).

Each entry is (source, target, expectation), and the expectations were written before the first run. Three of them changed after
it. `words_to_copy` was wrong: ranges of 4 bytes with the alignment 4 are equal or have no common byte, so the pair is correct.
The pair with the alignment 1 is the incorrect one. `move_*_bytes` and `words_to_copy` are OPEN, because no rule proves these
correct pairs. OPEN means that the function must get no verdict. The short forms are those of store_cases.py, and also:

    copy N %d, %s [, align A B] [, volatile]     G_MEMCPY. A and B are the alignments of %d and %s, 1 by default
    move N %d, %s [, align A B]                  G_MEMMOVE
    inline N %d, %s [, align A B]                G_MEMCPY_INLINE
    fill N %b, %d [, align A] [, volatile]       G_MEMSET. %b is an i8
    set N %b, %d [, align A]                     G_MEMSET_INLINE
    zero N %d [, align A]                        G_BZERO
N is a number, or a register with the length.
"""
import re

import store_cases
from flag_cases import OPEN, PROVED, REFUTED
from memory_cases import INDEX, INPUTS
from store_cases import PATH

BULK = re.compile(r"(copy|move|inline|fill|set|zero) (\d+|%\w+) (?:(%\w+), )?(%\w+)((?:, .*)?)")
OPCODE = dict(copy="G_MEMCPY", move="G_MEMMOVE", inline="G_MEMCPY_INLINE", fill="G_MEMSET", set="G_MEMSET_INLINE", zero="G_BZERO")


def lines(text, result="%r", ty="i32", framed=False):
    types, out, count = {**{n: t for n, (t, _) in INPUTS.items()}, "%s": "p5", "%t": "p5"}, [], 0

    def operand(kind, space, align, flag):
        where = (f", align {align}" if align != "1" else "") + (f", addrspace {space[1:]}" if space != "p0" else "")
        return f"({flag}{kind} (s8){where})"
    for line in filter(None, map(str.strip, text.splitlines())):
        if m := re.fullmatch(r"(%\w+) = (%\w+) \+ .*", line):
            types[m[1]] = types[m[2]]
        elif m := re.match(r"(%\w+):_\((p\d)\) = ", line):
            types[m[1]] = m[2]
        elif m := BULK.fullmatch(line):
            kind, n, one, two, more = m.groups()
            copied = kind in ("copy", "move", "inline")
            dst = one if copied else two
            aligns = (re.search(r"align (\d+(?: \d+)?)", more) or [0, "1 1"])[1].split() + ["1"]
            flag = "volatile " if "volatile" in more else ""
            index = min((INDEX[types[p]] for p in (dst, two)), key=lambda t: int(t[1:]))
            if n[0] != "%":
                count += 1
                out.append(f"%n{count}:_({index}) = G_CONSTANT {index} {n}")
                n = f"%n{count}"
            args = [f"{dst}({types[dst]})", *([f"{two}({types[two]})"] if copied else [f"{one}(i8)"] if one else []), f"{n}({index})",
                    *(["0"] if kind not in ("inline", "set") else [])]
            operands = [operand("store", types[dst], aligns[0], flag), *([operand("load", types[two], aligns[1], flag)] if copied else [])]
            line = f"{OPCODE[kind]} {', '.join(args)} :: {', '.join(operands)}"
        out.append(line)
    return store_cases.lines("\n".join(out), result, ty, framed)


def words(count, dst="%p", src="%q", align=4, first=0):
    """The expansion of LLVM for a copy: load, store, load, store."""
    out = []
    for k in range(first, count):
        d, s = (f"%d{k}", f"%s{k}") if k else (dst, src)
        out += ([f"{s} = {src} + {4 * k}"] if k else []) + [f"%v{k} = load i32 {s}, align {align}"] + \
            ([f"{d} = {dst} + {4 * k}"] if k else []) + [f"store i32 %v{k}, {d}, align {align}"]
    return "\n".join(out) + "\n"


def loads_first(count, dst="%p", src="%q"):
    """The expansion of LLVM for a move: each load, then each store."""
    rows = words(count, dst, src).splitlines()
    return "\n".join([x for x in rows if "store" not in x] + [x for x in rows if "store" in x])


# The bytes `numbers` at %p, %p + 1, ...
def put(*numbers):
    return "".join((f"%m{k} = %p + {k}\n" if k else "") + f"%w{k} = {x} i8\nstore i8 %w{k}, {f'%m{k}' if k else '%p'}\n"
                   for k, x in enumerate(numbers))


BYTES = "%v = load i8 %q\nstore i8 %v, %p\n%a = %q + 1\n%b = %p + 1\n%w = load i8 %a\nstore i8 %w, %b"
TAIL = "%d4 = %p + 4\n%s4 = %q + 4\n"
# %x and %y become defined bytes and a value that is poison for some inputs.
# One unused constant. Without it both functions are the same text, and the tool reports NO_GMIR_CHANGE and no claim.
UNUSED = "\n%idle = 0 i32"
UNSURE = "%v:_(i32) = nuw G_ADD %x, %y\nstore i32 %v, %p\n%a = %p + 4\nstore i32 %y, %a\n"


def build():
    found = {}

    def pair(name, old, new, expected, result=None, ty="i32"):
        framed = any(re.search(r"%[st]\b", x) for x in (old, new, result or ""))
        found[name] = lines(old, result, ty, framed), lines(new, result, ty, framed), expected

    flip = "%one = 1 i8\n%w = load i8 {0}\n%c1:_(i8) = G_XOR %w, %one\nstore i8 %c1, {0}\n"
    # 28D01: a copy between ranges without a common byte, and its expansions.
    pair("copy_word", "copy 4 %p, %q, align 4 4", words(1), PROVED)
    pair("copy_two", "copy 8 %p, %q, align 4 4", words(2), PROVED)
    pair("copy_four", "copy 16 %p, %q, align 4 4", words(4), PROVED)
    pair("copy_vector", "copy 16 %p, %q, align 4 4",
         "%v:_(<4 x i32>) = G_LOAD %q(p1) :: (load (<4 x s32>), align 4, addrspace 1)\n"
         "G_STORE %v(<4 x i32>), %p(p1) :: (store (<4 x s32>), align 4, addrspace 1)", PROVED)
    pair("copy_five", "copy 5 %p, %q", words(1, align=1) + TAIL + "%b = load i8 %s4\nstore i8 %b, %d4", PROVED)
    # LLVM writes the last bytes with a store that overlaps the one before it.
    pair("copy_seven", "copy 7 %p, %q", words(1, align=1) + "%s3 = %q + 3\n%w = load i32 %s3, align 1\n%d3 = %p + 3\nstore i32 %w, %d3, align 1",
         PROVED)
    pair("copy_inline", "inline 8 %p, %q, align 4 4", words(2), PROVED)
    pair("copy_inline_byte", "inline 8 %p, %q, align 4 4", words(2) + flip.format("%p"), REFUTED)
    pair("copy_inline_local", "copy 8 %l, %q, align 4 4", "inline 8 %l, %q, align 4 4", PROVED)
    pair("copy_inline_plain", "inline 8 %p, %q, align 4 4", "copy 8 %p, %q, align 4 4", PROVED)
    # LangRef has two answers for equal ranges of an inline copy, and these pairs depend on them.
    pair("copy_inline_new", "copy 8 %p, %q, align 4 4", "inline 8 %p, %q, align 4 4", OPEN)
    pair("copy_inline_equal", "inline 4 %p, %q, align 4 4", "%v = load i32 %q\n%i:_(i1) = G_ICMP intpred(eq), %p(p1), %q\n"
         "%w:_(i32) = G_SELECT %i(i1), %x, %v\nstore i32 %w, %p", OPEN)
    pair("copy_inline_itself", "inline 8 %p, %p, align 4 4", "", OPEN, "%x")
    pair("copy_local", "copy 8 %l, %q, align 4 4", words(2, dst="%l"), PROVED)
    pair("copy_constant", "copy 8 %p, %c, align 4 4", words(2, src="%c"), PROVED)
    pair("copy_same", "copy 8 %p, %q, align 4 4", "copy 8 %p, %q, align 4 4" + UNUSED, PROVED)
    # The same address is permitted, and then the copy changes nothing.
    pair("copy_itself", "copy 8 %p, %p, align 4 4", "", PROVED, "%x")
    pair("copy_loaded", "copy 4 %p, %q, align 4 4\n%r = load i32 %p", "copy 4 %p, %q, align 4 4\n%r = load i32 %q", PROVED, "%r")
    pair("copy_loaded_wrong", "copy 8 %p, %q, align 4 4\n%r = load i32 %p", "copy 8 %p, %q, align 4 4\n%a = %q + 4\n%r = load i32 %a",
         REFUTED, "%r")
    # The first byte, the last byte, the length and the bytes behind the range.
    pair("copy_first_byte", "copy 8 %p, %q, align 4 4", words(2) + flip.format("%p"), REFUTED)
    pair("copy_last_byte", "copy 8 %p, %q, align 4 4", words(2) + "%d7 = %p + 7\n" + flip.format("%d7"), REFUTED)
    pair("copy_short", "copy 8 %p, %q, align 4 4", "copy 7 %p, %q, align 4 4", REFUTED)
    pair("copy_long", "copy 8 %p, %q, align 4 4", "copy 9 %p, %q, align 4 4", REFUTED)
    pair("copy_behind", "copy 4 %p, %q, align 4 4", words(1) + TAIL + "%b = 0 i8\nstore i8 %b, %d4", REFUTED)
    # The source writes this byte too, so both sides return and the memory is different.
    pair("copy_behind_written", TAIL + "%o = 1 i8\nstore i8 %o, %d4\ncopy 4 %p, %q, align 4 4",
         TAIL + "%o = 0 i8\nstore i8 %o, %d4\ncopy 4 %p, %q, align 4 4", REFUTED)
    pair("copy_moved", "copy 4 %p, %q, align 4 4", "%a = %p + 1\ncopy 4 %a, %q", REFUTED)
    pair("copy_deleted", "copy 4 %p, %q, align 4 4", "", REFUTED, "%x")
    pair("copy_aligned", "copy 4 %p, %q", words(1), REFUTED)

    # A frame object. No test is needed: no other pointer reaches it.
    pair("copy_frame", "copy 8 %s, %q, align 4 4\n%r = load i32 %s", "%r = load i32 %q", PROVED, "%r")
    pair("copy_frame_wrong", "copy 8 %s, %q, align 4 4\n%r = load i32 %s", "%a = %q + 4\n%r = load i32 %a", REFUTED, "%r")
    pair("copy_frames", "store i32 %x, %s\ncopy 4 %t, %s, align 4 4\n%r = load i32 %t", "%r:_(i32) = COPY %x", PROVED, "%r")
    pair("copy_frame_parts", "store i32 %x, %s\n%a = %s + 4\ncopy 4 %a, %s, align 4 4\n%r = load i32 %a", "%r:_(i32) = COPY %x", PROVED, "%r")
    pair("copy_frame_overlap", "store i32 %x, %s\n%a = %s + 2\ncopy 4 %a, %s\n%r = load i32 %s", "%r:_(i32) = COPY %x", OPEN, "%r")
    pair("copy_frame_undefined", "store i32 %x, %s\ncopy 8 %p, %s\n", "store i32 %x, %s\ncopy 8 %p, %s" + UNUSED, OPEN)

    # 28D02: the example of the assignment, in both directions.
    five = put(1, 2, 3, 4, 5)
    pair("move_up", five + "%a = %p + 1\nmove 4 %a, %p", put(1, 1, 2, 3, 4), PROVED)
    pair("move_down", five + "%a = %p + 1\nmove 4 %p, %a", put(2, 3, 4, 5, 5), PROVED)
    pair("move_up_wrong", five + "%a = %p + 1\nmove 4 %a, %p", put(1, 1, 1, 1, 1), REFUTED)
    pair("move_down_wrong", five + "%a = %p + 1\nmove 4 %p, %a", put(2, 3, 4, 5, 4), REFUTED)
    each = "".join(f"%m{k} = %p + {k}\n" for k in range(1, 5)).replace("%m0", "%p")

    def bytewise(order, step):
        name = ["%p", "%m1", "%m2", "%m3", "%m4"]
        return each + "".join(f"%b{k} = load i8 {name[k]}\nstore i8 %b{k}, {name[k + step]}\n" for k in order)
    pair("move_up_bytes", "%a = %p + 1\nmove 4 %a, %p", bytewise((3, 2, 1, 0), 1), OPEN)
    pair("move_up_bytes_wrong", "%a = %p + 1\nmove 4 %a, %p", bytewise((0, 1, 2, 3), 1), REFUTED)
    pair("move_down_bytes", "%a = %p + 1\nmove 4 %p, %a", bytewise((1, 2, 3, 4), -1), OPEN)
    pair("move_down_bytes_wrong", "%a = %p + 1\nmove 4 %p, %a", bytewise((4, 3, 2, 1), -1), REFUTED)
    pair("move_words", "move 8 %p, %q, align 4 4", loads_first(2), PROVED)
    pair("move_words_early", "move 8 %p, %q, align 4 4", words(2), REFUTED)

    # Two bytes one after the other. With p = q + 1 the second load reads the byte of the first store.
    pair("move_two_early", "move 2 %p, %q", BYTES, REFUTED)
    # The same at a constant distance from the pointer.
    pair("move_two_early_behind", "%g = %p + 4\nmove 2 %g, %q", "%g = %p + 4\n" + BYTES.replace("%p", "%g"), REFUTED)

    # 28D03: a copy permits fewer entry states than a move.
    pair("copy_to_move", "copy 8 %p, %q, align 4 4", "move 8 %p, %q, align 4 4", PROVED)
    pair("move_to_copy", "move 8 %p, %q, align 4 4", "copy 8 %p, %q, align 4 4", REFUTED)
    pair("move_to_copy_known", "%a = %p + 8\nmove 8 %a, %p, align 4 4", "%a = %p + 8\ncopy 8 %a, %p, align 4 4", PROVED)
    pair("move_to_copy_local", "move 8 %l, %q, align 4 4", "copy 8 %l, %q, align 4 4", PROVED)
    pair("words_to_copy", words(1), "copy 4 %p, %q, align 4 4", OPEN)
    pair("words_to_copy_overlap", words(1, align=1), "copy 4 %p, %q", REFUTED)

    # 28D04: a fill, its neighbors and the length 0.
    splat = "%b = trunc i8 %x\n"
    wide = "%e1 = zext i32 %b\n%i = 16843009\n%v:_(i32) = G_MUL %e1, %i\n"
    pair("fill_word", splat + "fill 4 %b, %p, align 4", splat + wide + "store i32 %v, %p", PROVED)
    pair("fill_five", splat + "fill 5 %b, %p", splat + wide + "%a = %p + 4\nstore i32 %v, %p, align 1\nstore i8 %b, %a", PROVED)
    pair("fill_bytes", splat + "fill 3 %b, %p", splat + "%a = %p + 1\n%d = %p + 2\nstore i8 %b, %p\nstore i8 %b, %a\nstore i8 %b, %d", PROVED)
    pair("fill_known", "%b = 90 i8\nfill 8 %b, %p, align 4", "%v = 1515870810\n%a = %p + 4\nstore i32 %v, %p\nstore i32 %v, %a", PROVED)
    pair("fill_zero", "%b = 0 i8\nfill 6 %b, %p, align 4", "%v = 0\n%u = 0 i16\n%a = %p + 4\nstore i32 %v, %p\nstore i16 %u, %a", PROVED)
    pair("fill_loaded", splat + "fill 8 %b, %p, align 4\n%a = %p + 5\n%r = load i8 %a", splat + "fill 8 %b, %p, align 4\n%r:_(i8) = COPY %b",
         PROVED, "%r", "i8")
    pair("fill_inline", splat + "set 4 %b, %p, align 4", splat + wide + "store i32 %v, %p", PROVED)
    pair("fill_inline_long", splat + "set 4 %b, %p", splat + "set 5 %b, %p", REFUTED)
    pair("fill_value", splat + "fill 4 %b, %p, align 4", splat + wide.replace("16843009", "16843008") + "store i32 %v, %p", REFUTED)
    pair("fill_short", splat + "fill 5 %b, %p", splat + "fill 4 %b, %p", REFUTED)
    pair("fill_long", splat + "fill 4 %b, %p", splat + "fill 5 %b, %p", REFUTED)
    pair("fill_before", splat + "fill 4 %b, %p", splat + "%a = %p + -1\nfill 5 %b, %a", REFUTED)
    # Nothing is read, so the pointers have no duty. An access of the target is new. The first store gives both sides a
    # memory contract: without an access, a function has the contract of the integer functions (test_bulk.py).
    any_access = "store i32 %y, %l\n"
    for name, text in dict(copy="copy 0 %p, %q, align 4 4", move="move 0 %p, %q", fill=splat + "fill 0 %b, %p").items():
        pair(f"nothing_{name}", any_access + text, any_access, PROVED, "%x")
        pair(f"nothing_{name}_new", any_access, any_access + text, PROVED, "%x")
    null = "%u:_(p0) = G_CONSTANT i64 0\ncopy 0 %u, %u"
    pair("nothing_null", any_access + null, any_access, PROVED, "%x")
    pair("nothing_null_new", any_access, any_access + null, PROVED, "%x")
    pair("nothing_read", any_access + "copy 0 %p, %q", any_access + "%b = load i8 %q", REFUTED, "%x")
    pair("nothing_one", any_access + "copy 0 %p, %q", any_access + "copy 1 %p, %q", REFUTED, "%x")

    # On one path only.
    test = "%o = 0\n%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o\n"
    pair("copy_path", PATH.format(before=test, inside="copy 8 %p, %q, align 4 4", after=""),
         PATH.format(before=test, inside=words(2), after=""), PROVED)
    pair("copy_path_always", PATH.format(before=test, inside="copy 8 %p, %q, align 4 4", after=""),
         PATH.format(before=test + words(2), inside="", after=""), REFUTED)

    # Correct pairs without a verdict: a store before the operation gives a part of its source, and the new side reads it in words.
    known = "store i32 %y, %q\n"
    pair("copy_known_source", known + "copy 8 %p, %q, align 4 4", known + words(2), OPEN)
    pair("move_known_source", known + "move 8 %p, %q, align 4 4", known + loads_first(2), OPEN)

    # The source of the copy can be poison in four of its bytes, and the program knows when.
    pair("unsure_copy", UNSURE + "copy 8 %q, %p", UNSURE + "copy 8 %q, %p" + UNUSED, OPEN)
    pair("unsure_copy_other", UNSURE + "copy 8 %q, %p", UNSURE + "copy 8 %q, %p\n%h1:_(i32) = G_ADD %x, %y\n"
         "%i:_(i1) = G_ICMP intpred(ult), %h1(i32), %x\n%w:_(i32) = G_SELECT %i(i1), %x, %y\n%d = %q + 4\nstore i32 %w, %d, align 1", OPEN)
    # The same with a vector access: only the last lane, or only the first lane, can be poison.
    lanes = ("%g:_(i32) = nuw G_ADD %x, %y\n%v:_(<2 x i32>) = G_BUILD_VECTOR %y(i32), %g(i32)\n"
             "G_STORE %v(<2 x i32>), %p(p1) :: (store (<2 x s32>), align 4, addrspace 1)\n")
    first = lanes.replace("%y(i32), %g(i32)", "%g(i32), %y(i32)")
    pair("unsure_copy_lane", lanes + "copy 8 %q, %p", lanes + "copy 8 %q, %p" + UNUSED, OPEN)
    pair("unsure_copy_first_lane", first + "copy 8 %q, %p", first + "copy 8 %q, %p" + UNUSED, OPEN)
    loaded = lanes + ("%w:_(<2 x i32>) = G_LOAD %p(p1) :: (load (<2 x s32>), align 4, addrspace 1)\n"
                      "%w0:_(i32), %w1:_(i32) = G_UNMERGE_VALUES %w(<2 x i32>)\n"
                      "store i32 %x, %l\n%b = %l + 4\nstore i32 %w1, %b\ncopy 8 %q, %l")
    pair("unsure_copy_loaded_lane", loaded, loaded + UNUSED, OPEN)
    loaded = loaded.replace(lanes, first).replace("store i32 %w1, %b", "store i32 %w0, %b")
    pair("unsure_copy_loaded_first_lane", loaded, loaded + UNUSED, OPEN)
    pair("sure_copy", UNSURE.replace("nuw ", "") + "copy 8 %q, %p", UNSURE.replace("nuw ", "") + "copy 8 %q, %p" + UNUSED, PROVED)

    # No meaning here: the length, the size and the attributes. G_BZERO has one, so without it the memory is different.
    for name, text in dict(length="%n1:_(i64) = G_ZEXT %x(i32)\ncopy %n1 %p, %q", size="copy 129 %p, %q", volatile="copy 8 %p, %q, volatile",
                           zero="zero 4 %p, align 4",
                           fill_volatile=splat + "fill 8 %b, %p, volatile").items():
        pair(f"unknown_{name}", text, text, OPEN, "%x")
        pair(f"unknown_{name}_deleted", text, "", REFUTED if name == "zero" else OPEN, "%x")
    return found


ID = {
    "28D01": ("copy_word", "copy_two", "copy_four", "copy_vector", "copy_five", "copy_seven", "copy_inline*", "copy_local", "copy_constant",
              "copy_same", "copy_itself", "copy_loaded*", "copy_first_byte", "copy_last_byte", "copy_short", "copy_long", "copy_behind*",
              "copy_moved", "copy_deleted", "copy_aligned", "copy_frame*", "copy_path*", "sure_copy", "unsure_*",
              "copy_known_source"),
    "28D02": ("move_up*", "move_down*", "move_words*", "move_two*", "move_known_source"),
    "28D03": ("copy_to_move", "move_to_copy*", "words_to_copy*"),
    "28D04": ("fill_*", "nothing_*", "unknown_*")}
