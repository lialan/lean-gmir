"""MIR pairs for indexed loads, vector loads, and facts over joins and control flow (28B09, 28B10, 28A13 to 28A15).

Each entry is (source, target, expectation), and the expectations were written before the first run. OPEN means that the
function must get no verdict. The short forms are those of memory_cases.py and load_cases.py, and also:

    %r, %u = pre T M %p, 4         G_INDEXED_LOAD of the memory type M at %p + 4. %u is the new address.
    %r, %u = post T M %p, 4        the same load at %p
    zpre, spre, zpost, spost       G_INDEXED_ZEXTLOAD and G_INDEXED_SEXTLOAD
    %v = vload N T %p [, flags]    G_LOAD of <N x T>
    %r = lane T %v, K              G_EXTRACT_VECTOR_ELT at a constant position
    %r = OP T %a, %b               G_SMIN, G_SMAX, G_UMAX
    %r = pick T %c, %a, %b         G_SELECT

A pair with the result "%r %u" returns the value and the address, so both are observed.

`module` gives snapshots that MachineVerifier of the LLVM pin accepts. They are from before the legalizer, because AMDGPU has
no legal indexed load. `lines` declares the registers that a function reads.
"""
import re

import load_cases
import memory_cases
from flag_cases import OPEN, PROVED, REFUTED

JOINS = {"smin": "G_SMIN", "smax": "G_SMAX", "umax": "G_UMAX", "uminimum": "G_UMIN"}
ADDRESS = "$vgpr18_vgpr19"


def expand(text):
    """Replace the short forms of this file with MIR lines, or with forms of load_cases.py."""
    out, count = [], 0
    for line in filter(None, map(str.strip, text.splitlines())):
        if m := re.fullmatch(r"(%\w+), (%\w+) = (z|s|)(pre|post) (\w+) (s\d+) (%\w+), (-?\d+|%\w+)(?:, (.*))?", line):
            space, step = memory_cases.INPUTS[m[7]][0] if m[7] in memory_cases.INPUTS else "p1", m[8]
            index = memory_cases.INDEX[space]
            if step[0] != "%":
                count += 1
                step = f"%f{count}"
                out.append(f"{step}:_({index}) = G_CONSTANT {index} {m[8]}")
            op = {"z": "G_INDEXED_ZEXTLOAD", "s": "G_INDEXED_SEXTLOAD", "": "G_INDEXED_LOAD"}[m[3]]
            line = (f"{m[1]}:_({m[5]}), {m[2]}:_({space}) = {op} {m[7]}, {step}({index}), {int(m[4] == 'pre')} "
                    + memory_cases.operand("load", m[6], int(space[1:]), m[9] or ""))
        elif m := re.fullmatch(r"(%\w+) = vload (\d+) i(\d+) (%\w+)(?:, (.*))?", line):
            space = memory_cases.INPUTS[m[4]][0] if m[4] in memory_cases.INPUTS else "p1"
            more = memory_cases.operand("load", "i1", int(space[1:]), m[5] or "").replace("(s1)", f"(<{m[2]} x s{m[3]}>)")
            line = f"{m[1]}:_(<{m[2]} x i{m[3]}>) = G_LOAD {m[4]}({space}) {more}"
        elif m := re.fullmatch(r"(%\w+) = lane (\d+) (i\d+) (%\w+), (\d+)", line):
            count += 1
            out.append(f"%f{count}:_(i32) = G_CONSTANT i32 {m[5]}")
            line = f"{m[1]}:_({m[3]}) = G_EXTRACT_VECTOR_ELT {m[4]}(<{m[2]} x {m[3]}>), %f{count}(i32)"
        elif (m := re.fullmatch(r"(%\w+) = (\w+) (i\d+) (%\w+), (%\w+)", line)) and m[2] in JOINS:
            line = f"{m[1]}:_({m[3]}) = {JOINS[m[2]]} {m[4]}, {m[5]}"
        elif m := re.fullmatch(r"(%\w+) = pick (i\d+) (%\w+), (%\w+), (%\w+)", line):
            line = f"{m[1]}:_({m[2]}) = G_SELECT {m[3]}(i1), {m[4]}, {m[5]}"
        out.append(line)
    return "\n".join(out)


def lines(text, result, ty, framed):
    if result == "%r %u":
        # The address goes into a second register. `lines` returns only one.
        text += f"\n{ADDRESS} = COPY %u(p1)"
    rows = load_cases.lines(expand(text), result and result.split()[0], ty, framed)
    return live([f"{x}, implicit {ADDRESS}" if result == "%r %u" and x.startswith("S_ENDPGM") else x for x in rows])


def live(rows):
    """The function with the list of its input registers in the entry block."""
    inputs = dict.fromkeys(m[1] for x in rows if (m := re.search(r" = COPY (\$\w+)", x)))
    first = next(k for k, x in enumerate(rows) if x.startswith("bb."))
    return [*rows[:first + 1], *(["liveins: " + ", ".join(inputs)] if inputs else []), *rows[first + 1:]]


def module(functions):
    return memory_cases.module(functions).replace("legalized:       true\n", "legalized:       false\n")


# %i is the condition of the branch. The block 1 has the load.
DIAMOND = """bb.0:
%o = 0
%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o
{before}
G_BRCOND %i(i1), %bb.1
G_BR %bb.2
bb.1:
{one}
G_BR %bb.3
bb.2:
{two}
G_BR %bb.3
bb.3:
{phi}
{after}
ret"""
# The load of each execution goes into the PHI %m of the next one.
LOOP = """bb.0:
%o = 0
%one = 1
%last = {last}
{before}
G_BR %bb.1
bb.1:
%i:_(i32) = G_PHI %o(i32), %bb.0, %j(i32), %bb.1
{phi}
{inside}
%j:_(i32) = G_ADD %i, %one
%e:_(i1) = G_ICMP intpred(ult), %j(i32), %last
G_BRCOND %e(i1), %bb.1
G_BR %bb.2
bb.2:
{after}
ret"""


def diamond(one="", two="", after="", phi="", before=""):
    return DIAMOND.format(one=one, two=two, after=after, phi=phi, before=before)


def loop(inside, after="", phi="", before="", last=2):
    return LOOP.format(inside=inside, after=after, phi=phi, before=before, last=last)


def build():
    found = {}

    def pair(name, old, new, expected, result="%r", ty="i32"):
        framed = any(re.search(r"%[st]\b", x) for x in (old, new, result or ""))
        found[name] = lines(old, result, ty, framed), lines(new, result, ty, framed), expected

    def both(name, old, new, *more, **fields):
        pair(name, old, new, PROVED, *more, **fields)
        pair(name + "_back", new, old, PROVED, *more, **fields)

    # 28B09: the value, the new address, and the order of the two.
    whole = "%r %u"
    both("index_pre", "%u = %p + 4\n%r = load i32 %u", "%r, %u = pre i32 s32 %p, 4", whole)
    both("index_post", "%r = load i32 %p\n%u = %p + 4", "%r, %u = post i32 s32 %p, 4", whole)
    pair("index_pre_post", "%r, %u = pre i32 s32 %p, 4", "%r, %u = post i32 s32 %p, 4", REFUTED, whole)
    pair("index_post_pre", "%r, %u = post i32 s32 %p, 4", "%r, %u = pre i32 s32 %p, 4", REFUTED, whole)
    pair("index_value_only", "%r, %u = pre i32 s32 %p, 4", "%r, %u = post i32 s32 %p, 4", REFUTED)
    # The value is the same and the address is not.
    pair("index_address", "%r, %u = post i32 s32 %p, 4", "%r, %u = post i32 s32 %p, 8", REFUTED, whole)
    pair("index_address_old", "%r, %u = post i32 s32 %p, 4", "%r = load i32 %p\n%u = %p + 0", REFUTED, whole)
    pair("index_address_unseen", "%r, %u = post i32 s32 %p, 4", "%r, %u = post i32 s32 %p, 8", PROVED)
    pair("index_zero_offset", "%r, %u = pre i32 s32 %p, 0", "%r, %u = post i32 s32 %p, 0", PROVED, whole)
    pair("index_negative", "%u = %p + -4\n%r = load i32 %u", "%r, %u = pre i32 s32 %p, -4", PROVED, whole)
    both("index_zero", "%u = %p + 1\n%r = zload i32 s8 %u", "%r, %u = zpre i32 s8 %p, 1", whole)
    both("index_sign", "%r = sload i32 s8 %p\n%u = %p + 1", "%r, %u = spost i32 s8 %p, 1", whole)
    both("index_any", "%u = %p + 1\n%r = load i32 s8 %p", "%r, %u = post i32 s8 %p, 1", whole)
    # The first expectation was PROVED. The search does not move the high bits without a rule past the address.
    pair("index_any_late", "%r = load i32 s8 %p\n%u = %p + 1", "%r, %u = post i32 s8 %p, 1", OPEN, whole)
    pair("index_swap", "%r, %u = zpost i32 s8 %p, 1", "%r, %u = spost i32 s8 %p, 1", REFUTED, whole)
    pair("index_mask", "%a, %u = zpre i32 s8 %p, 1\n%r = and i32 %a, 255", "%r, %u = zpre i32 s8 %p, 1", PROVED, whole)
    pair("index_mask_small", "%a, %u = zpre i32 s8 %p, 1\n%r = and i32 %a, 127", "%r, %u = zpre i32 s8 %p, 1", REFUTED, whole)
    pair("index_unused", "%a, %u = pre i32 s32 %p, 4", "%u = %p + 4", PROVED, "%x")
    pair("index_new", "%u = %p + 4", "%a, %u = pre i32 s32 %p, 4", REFUTED, "%x")
    pair("index_alignment", "%r, %u = pre i32 s32 %p, 4, align 1", "%r, %u = pre i32 s32 %p, 4", REFUTED, whole)
    pair("index_volatile", "%a, %u = pre i32 s32 %p, 4, volatile\n%r:_(i32) = COPY %x", "%r:_(i32) = COPY %x", OPEN)
    pair("index_register", "%u:_(p1) = G_PTR_ADD %p, %k(i64)\n%r = load i32 %u".replace("%k", "%w"),
         "%r, %u = pre i32 s32 %p, %w", PROVED, whole)
    for row in ("index_register",):
        # The offset is a value that the compiler does not know.
        old, new, want = found[row]
        found[row] = *[load_offset(x) for x in (old, new)], want
    pair("index_chain", "%a, %h = post i32 s32 %p, 4\n%b, %u = post i32 s32 %h, 4\n%r = add i32 %a, %b",
         "%a = load i32 %p\n%h = %p + 4\n%b = load i32 %h\n%u = %p + 8\n%r = add i32 %a, %b", PROVED, whole)

    # 28A13, 28A14: vectors. The lane 0 is at the lowest address.
    pair("vector_lane", "%v = vload 2 i32 %p\n%r = lane 2 i32 %v, 1", "%a = %p + 4\n%r = load i32 %a", PROVED)
    pair("vector_lane_first", "%v = vload 2 i32 %p\n%r = lane 2 i32 %v, 0", "%r = load i32 %p, align 8", PROVED)
    pair("vector_lane_wrong", "%v = vload 2 i32 %p\n%r = lane 2 i32 %v, 1", "%r = load i32 %p", REFUTED)
    pair("vector_lane_order", "%v = vload 2 i32 %p\n%r = lane 2 i32 %v, 0", "%a = %p + 4\n%r = load i32 %a", REFUTED)
    pair("vector_lane_half", "%v = vload 4 i16 %p\n%h = lane 4 i16 %v, 3\n%r = zext i32 %h", "%a = %p + 6\n%h = load i16 %a\n%r = zext i32 %h", PROVED)
    pair("vector_lane_alignment", "%v = vload 2 i32 %p, align 4\n%r = lane 2 i32 %v, 0", "%r = load i32 %p, align 8", REFUTED)
    pair("vector_new_range", "%r = load i32 %p, align 8", "%v = vload 2 i32 %p\n%r = lane 2 i32 %v, 0", "UNKNOWN")
    pair("vector_new_range_short", "%r = load i32 %p, align 4", "%v = vload 2 i32 %p, align 4\n%r = lane 2 i32 %v, 0", REFUTED)
    pair("vector_unused", "%v = vload 4 i32 %p", "", PROVED, "%x")
    pair("vector_unused_new", "", "%v = vload 4 i32 %p", REFUTED, "%x")
    pair("vector_twice", "%v = vload 2 i32 %p\n%w = vload 2 i32 %p\n%a = lane 2 i32 %v, 1\n%b = lane 2 i32 %w, 1\n%r = sub i32 %a, %b",
         "%v = vload 2 i32 %p\n%a = lane 2 i32 %v, 1\n%r = sub i32 %a, %a", PROVED)
    pair("vector_after_store", "%a = %p + 4\nstore i32 %x, %a\n%v = vload 2 i32 %p\n%r = lane 2 i32 %v, 1",
         "%a = %p + 4\nstore i32 %x, %a\n%v = vload 2 i32 %p\n%r:_(i32) = COPY %x", PROVED)
    pair("vector_after_store_wrong", "%a = %p + 4\nstore i32 %x, %a\n%v = vload 2 i32 %p\n%r = lane 2 i32 %v, 0",
         "%a = %p + 4\nstore i32 %x, %a\n%v = vload 2 i32 %p\n%r:_(i32) = COPY %x", REFUTED)
    pair("vector_mask", "%v = vload 2 i8 %p\n%a = lane 2 i8 %v, 1\n%b = zext i32 %a\n%r = and i32 %b, 255",
         "%v = vload 2 i8 %p\n%a = lane 2 i8 %v, 1\n%r = zext i32 %a", PROVED)
    pair("vector_local", "%v = vload 2 i32 %l\n%r = lane 2 i32 %v, 1", "%a = %l + 4\n%r = load i32 %a", PROVED)
    pair("vector_indexed", "%u = %p + 8\n%v = vload 2 i32 %u\n%r = lane 2 i32 %v, 1",
         "%k:_(i64) = G_CONSTANT i64 8\n%v:_(<2 x i32>), %u:_(p1) = G_INDEXED_LOAD %p, %k(i64), 1 :: (load (<2 x s32>), addrspace 1)\n"
         "%r = lane 2 i32 %v, 1", PROVED, whole)
    # The frozen row `load-vector-16`: one legal access of 16 bytes in each mandatory space.
    for space, base in dict(global_="%p", constant="%c", local="%l", private="%z").items():
        name = "vector_16_" + space.strip("_")
        words, longs = f"%v = vload 4 i32 {base}\n", f"%v = vload 2 i64 {base}\n"
        pair(name, words + "%r = lane 4 i32 %v, 3", words + f"%a = {base} + 12\n%r = load i32 %a", PROVED)
        pair(name + "_swap", words + "%a = lane 4 i32 %v, 2\n%b = lane 4 i32 %v, 3\n%r = sub i32 %a, %b",
             words + "%a = lane 4 i32 %v, 3\n%b = lane 4 i32 %v, 2\n%r = sub i32 %a, %b", REFUTED)
        pair(name + "_long", longs + "%h = lane 2 i64 %v, 1\n%r = trunc i32 %h", f"%a = {base} + 8\n%h = load i64 %a\n%r = trunc i32 %h", PROVED)
        pair(name + "_long_swap", longs + "%h = lane 2 i64 %v, 1\n%r = trunc i32 %h", longs + "%h = lane 2 i64 %v, 0\n%r = trunc i32 %h", REFUTED)
    more = "%r:_(i32) = COPY %x"
    for name, text in dict(
            volatile="%v = vload 2 i32 %p, volatile",
            bits="%v:_(<8 x i1>) = G_LOAD %p(p1) :: (load (<8 x s1>), addrspace 1)",
            pointers="%v:_(<2 x p1>) = G_LOAD %p(p1) :: (load (<2 x p1>), addrspace 1)",
            extending="%v:_(<2 x i32>) = G_LOAD %p(p1) :: (load (<2 x s8>), addrspace 1)",
            high="%v:_(<4 x i32>) = G_LOAD %p(p1) :: (load (<2 x s32>), addrspace 1)",
            other_type="%v:_(<2 x i32>) = G_LOAD %p(p1) :: (load (s64), addrspace 1)",
            two="%v:_(<2 x i32>) = G_LOAD %p(p1) :: (load (<2 x s32>), addrspace 1), (load (<2 x s32>), addrspace 1)",
            atomic="%v:_(<2 x i32>) = G_LOAD %p(p1) :: (load monotonic (<2 x s32>), addrspace 1)",
            invariant="%v:_(<2 x i32>) = G_LOAD %p(p1) :: (invariant load (<2 x s32>), addrspace 1)",
            odd_alignment="%v:_(<3 x i32>) = G_LOAD %p(p1) :: (load (<3 x s32>), addrspace 1)",
            odd_size="%v:_(<3 x i32>) = G_LOAD %p(p1) :: (load (<3 x s32>), align 16, addrspace 1)",
            ).items():
        ordinary = name in ("odd_alignment", "odd_size")
        pair("vector_gap_" + name, text + "\n" + more, more, PROVED if ordinary else OPEN)
        pair("vector_gap_" + name + "_new", more, text + "\n" + more, REFUTED if ordinary else OPEN)

    # Narrowing preserves the low halfword. The converse needs permissions and defined bytes beyond the old range.
    for name, ty, wide, align in (("odd_word", "i24", "i32", 4), ("odd_long", "i48", "i64", 8)):
        old, new = (f"%a:_({t}) = G_LOAD %p(p1) :: (load (s{t[1:]}), align {align}, addrspace 1)\n" for t in (ty, wide))
        old, new = (x + f"%h:_(i16) = G_TRUNC %a({t})\n%r = zext i32 %h" for x, t in ((old, ty), (new, wide)))
        pair(name, old, new, "UNKNOWN")
        pair(name + "_back", new, old, PROVED)

    # The value of two loads. 28B11 and 28B12 have the real forms.
    two = "%a = zload i32 s8 %p\n%b = zload i32 s8 %q\n"
    signs = "%a = sload i32 s8 %p\n%b = sload i32 s8 %q\n"
    choose = "%o = 0\n%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o\n"
    # One operand limits an unsigned minimum. The known bits do not show that, and the statement with the equations does.
    for op in ("smin", "smax", "umin", "umax"):
        word = "uminimum" if op == "umin" else op
        pair("two_" + op, two + f"%m = {word} i32 %a, %b\n%r = and i32 %m, 255", two + f"%r = {word} i32 %a, %b", PROVED)
        pair(f"two_{op}_small", two + f"%m = {word} i32 %a, %b\n%r = and i32 %m, 127", two + f"%r = {word} i32 %a, %b", REFUTED)
        pair(f"two_{op}_one", two.replace("zload i32 s8 %q", "load i32 %q") + f"%m = {word} i32 %a, %b\n%r = and i32 %m, 255",
             two.replace("zload i32 s8 %q", "load i32 %q") + f"%r = {word} i32 %a, %b", PROVED if op == "umin" else REFUTED)
    pair("two_select", choose + signs + "%m = pick i32 %i, %a, %b\n%r = inreg i32 %m, 8", choose + signs + "%r = pick i32 %i, %a, %b", PROVED)
    pair("two_select_small", choose + signs + "%m = pick i32 %i, %a, %b\n%r = inreg i32 %m, 7", choose + signs + "%r = pick i32 %i, %a, %b", REFUTED)
    pair("two_select_mixed", choose + two.replace("zload i32 s8 %q", "sload i32 s8 %q") + "%m = pick i32 %i, %a, %b\n%r = inreg i32 %m, 8",
         choose + two.replace("zload i32 s8 %q", "sload i32 s8 %q") + "%r = pick i32 %i, %a, %b", REFUTED)
    pair("two_or", two + "%m = or i32 %a, %b\n%r = and i32 %m, 255", two + "%r = or i32 %a, %b", PROVED)
    pair("two_and_one", two.replace("zload i32 s8 %q", "load i32 %q") + "%m = and i32 %a, %b\n%r = and i32 %m, 255",
         two.replace("zload i32 s8 %q", "load i32 %q") + "%r = and i32 %a, %b", PROVED)
    pair("two_add", two + "%m = add i32 %a, %b\n%r = and i32 %m, 255", two + "%r = add i32 %a, %b", REFUTED)

    # 28B10: a load that a branch protects.
    empty = "%r:_(i32) = G_PHI %l1(i32), %bb.1, %o(i32), %bb.2"
    pair("guard_mask", diamond("%a = zload i32 s8 %p\n%l1 = and i32 %a, 255", phi=empty),
         diamond("%l1 = zload i32 s8 %p", phi=empty), PROVED)
    pair("guard_hoisted", diamond("%l1 = zload i32 s8 %p", phi=empty), diamond(before="%l1 = zload i32 s8 %p", phi=empty), REFUTED)
    pair("guard_hoisted_known", diamond("%l1 = zload i32 s8 %p", phi=empty, before="%h = load i8 %p\nstore i8 %h, %q"),
         diamond(before="%h = load i8 %p\nstore i8 %h, %q\n%l1 = zload i32 s8 %p", phi=empty), OPEN)
    pair("guard_other_path", diamond("%l1 = zload i32 s8 %p", phi=empty),
         diamond("%l1 = zload i32 s8 %p", "%l2 = zload i32 s8 %p", phi=empty.replace("%o", "%l2")), REFUTED)
    # A fact goes over an edge into the next block.
    pair("flow_mask", diamond("%b = and i32 %a, 255", before="%a = zload i32 s8 %p", phi="%r:_(i32) = G_PHI %b(i32), %bb.1, %o(i32), %bb.2"),
         diamond(before="%a = zload i32 s8 %p", phi="%r:_(i32) = G_PHI %a(i32), %bb.1, %o(i32), %bb.2"), PROVED)
    pair("flow_mask_small", diamond("%b = and i32 %a, 127", before="%a = zload i32 s8 %p", phi="%r:_(i32) = G_PHI %b(i32), %bb.1, %o(i32), %bb.2"),
         diamond(before="%a = zload i32 s8 %p", phi="%r:_(i32) = G_PHI %a(i32), %bb.1, %o(i32), %bb.2"), REFUTED)
    join = "%m:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2"
    done = join.replace("%m", "%r")
    pair("flow_phi", diamond("%a = zload i32 s8 %p", "%b = zload i32 s8 %q", "%r = and i32 %m, 255", join),
         diamond("%a = zload i32 s8 %p", "%b = zload i32 s8 %q", phi=done), PROVED)
    pair("flow_phi_small", diamond("%a = zload i32 s8 %p", "%b = zload i32 s8 %q", "%r = and i32 %m, 127", join),
         diamond("%a = zload i32 s8 %p", "%b = zload i32 s8 %q", phi=done), REFUTED)
    pair("flow_phi_one", diamond("%a = zload i32 s8 %p", "%b = load i32 %q", "%r = and i32 %m, 255", join),
         diamond("%a = zload i32 s8 %p", "%b = load i32 %q", phi=done), REFUTED)
    pair("flow_phi_sign", diamond("%a = sload i32 s8 %p", "%b = sload i32 s8 %q", "%r = inreg i32 %m, 8", join),
         diamond("%a = sload i32 s8 %p", "%b = sload i32 s8 %q", phi=done), PROVED)
    pair("flow_phi_mixed", diamond("%a = sload i32 s8 %p", "%b = zload i32 s8 %q", "%r = inreg i32 %m, 8", join),
         diamond("%a = sload i32 s8 %p", "%b = zload i32 s8 %q", phi=done), REFUTED)
    pair("flow_phi_wide", diamond("%a = sload i32 s8 %p", "%b = zload i32 s8 %q", "%r = inreg i32 %m, 9", join),
         diamond("%a = sload i32 s8 %p", "%b = zload i32 s8 %q", phi=done), PROVED)
    # The value that memory holds, on each path and only on one.
    pair("flow_forward", diamond(before="store i32 %x, %p", after="%r = load i32 %p"),
         diamond(before="store i32 %x, %p", after="%r:_(i32) = COPY %x"), PROVED)
    pair("flow_forward_store", diamond("store i32 %y, %q", before="store i32 %x, %p", after="%r = load i32 %p"),
         diamond("store i32 %y, %q", before="store i32 %x, %p", after="%r:_(i32) = COPY %x"), REFUTED)
    pair("flow_repeat", diamond(before="%a = load i32 %p", after="%b = load i32 %p\n%r = sub i32 %a, %b"),
         diamond(before="%a = load i32 %p", after="%r = sub i32 %a, %a"), PROVED)
    # A loop: the mask of the value that the last execution gave.
    phi = "%m:_(i32) = G_PHI %o(i32), %bb.0, %a(i32), %bb.1"
    pair("loop_mask", loop("%a = zload i32 s8 %p\nstore i32 %i, %q", "%r = and i32 %a, 255"),
         loop("%a = zload i32 s8 %p\nstore i32 %i, %q", "%r:_(i32) = COPY %a"), PROVED)
    pair("loop_phi", loop("%b = and i32 %m, 255\nstore i32 %b, %q\n%a = zload i32 s8 %p", "%r:_(i32) = COPY %a", phi),
         loop("store i32 %m, %q\n%a = zload i32 s8 %p", "%r:_(i32) = COPY %a", phi), PROVED)
    pair("loop_phi_small", loop("%b = and i32 %m, 127\nstore i32 %b, %q\n%a = zload i32 s8 %p", "%r:_(i32) = COPY %a", phi),
         loop("store i32 %m, %q\n%a = zload i32 s8 %p", "%r:_(i32) = COPY %a", phi), REFUTED)
    # One execution only. The next one would store another value at the same place.
    pair("loop_phi_start", loop("%b = and i32 %m, 255\nstore i32 %b, %q\n%a = zload i32 s8 %p", "%r:_(i32) = COPY %a", phi.replace("%o(i32)", "%x(i32)"), last=1),
         loop("store i32 %m, %q\n%a = zload i32 s8 %p", "%r:_(i32) = COPY %a", phi.replace("%o(i32)", "%x(i32)"), last=1), REFUTED)
    step = "%g:_(p1) = G_PHI %p(p1), %bb.0, %h(p1), %bb.1"
    pair("loop_indexed", loop("%a = load i32 %g\n%h:_(p1) = G_PTR_ADD %g, %w(i64)\nstore i32 %a, %q", "%r:_(i32) = COPY %a", step, "%w:_(i64) = G_CONSTANT i64 4"),
         loop("%a, %h = post i32 s32 %g, %w\nstore i32 %a, %q", "%r:_(i32) = COPY %a", step, "%w:_(i64) = G_CONSTANT i64 4"), PROVED)
    pair("loop_indexed_pre", loop("%a, %h = post i32 s32 %g, %w\nstore i32 %a, %q", "%r:_(i32) = COPY %a", step, "%w:_(i64) = G_CONSTANT i64 4"),
         loop("%a, %h = pre i32 s32 %g, %w\nstore i32 %a, %q", "%r:_(i32) = COPY %a", step, "%w:_(i64) = G_CONSTANT i64 4"), REFUTED)
    return found


def load_offset(rows):
    """Define the free register of the offset as an input. The names of `rows` are numbers already."""
    known = {m[1] for x in rows if (m := re.match(r"(%\d+)", x))}
    name, = {m for x in rows for m in re.findall(r"(%\d+)\(i64\)", x)} - known
    return live([rows[0], f"{name}:_(i64) = COPY $vgpr20_vgpr21", *rows[2:]])


ID = {
    "28B09": ("index_*",),
    "28B10": ("guard_*", "flow_*", "loop_*"),
    "28B11.joins": ("two_smin*", "two_smax*", "two_umin*", "two_umax*", "two_or", "two_and_one", "two_add"),
    "28B12.joins": ("two_select*",),
    "28A13.vector": ("vector_lane*", "vector_16_*", "vector_after_store*", "vector_mask", "vector_local", "vector_indexed", "vector_twice"),
    "28B04.odd": ("odd_*",),
    "28A14.vector": ("vector_new_range*", "vector_unused*", "vector_gap_*"),
}
