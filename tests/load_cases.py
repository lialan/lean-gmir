"""MIR pairs for loads, extensions and memory operands (28B01 to 28B08).

Each entry is (source, target, expectation), and the expectations were written before the first run. OPEN means that the
function must get no verdict. The short forms are those of memory_cases.py, and also:

    %r = load T M %a [, flags]     G_LOAD of the memory type M, which is smaller than T: the high bits have no rule
    %r = zload T M %a [, flags]    G_ZEXTLOAD
    %r = sload T M %a [, flags]    G_SEXTLOAD
    %r = OP T %a [, %b | number]   an operation of OPS on operands of the types that `lines` knows
"""
import re

import memory_cases
from flag_cases import OPEN, PROVED, REFUTED
from memory_cases import INPUTS, operand

OPCODES = {"load": "G_LOAD", "zload": "G_ZEXTLOAD", "sload": "G_SEXTLOAD"}
OPS = {"zext": "G_ZEXT", "sext": "G_SEXT", "anyext": "G_ANYEXT", "trunc": "G_TRUNC", "and": "G_AND", "or": "G_OR", "xor": "G_XOR",
       "add": "G_ADD", "sub": "G_SUB", "shl": "G_SHL", "lshr": "G_LSHR", "ashr": "G_ASHR", "umin": "G_UMIN",
       "inreg": "G_SEXT_INREG", "ult": "G_ICMP"}


def lines(text, result="%r", ty="i32", framed=False):
    types, out, count = {**{n: t for n, (t, _) in INPUTS.items()}, "%s": "p5", "%t": "p5"}, [], 0
    for line in filter(None, map(str.strip, text.splitlines())):
        if m := re.fullmatch(r"(%\w+) = (z|s|)load (\w+) (s\d+) (%\w+)(?:, (.*))?", line):
            space = types[m[5]]
            types[m[1]] = m[3]
            line = f"{m[1]}:_({m[3]}) = {OPCODES[m[2] + 'load']} {m[5]}({space}) " + operand("load", m[4], int(space[1:]), m[6] or "")
        elif (m := re.fullmatch(r"(%\w+) = (\w+) (i\d+) (%\w+)(?:, (%\w+|\d+))?", line)) and m[2] in OPS:
            types[m[1]] = m[3]
            second = m[5]
            if second and second[0] != "%" and m[2] != "inreg":
                count += 1
                out.append(f"%c{count}:_({types[m[4]]}) = G_CONSTANT {types[m[4]]} {second}")
                second = f"%c{count}"
            if m[2] in ("zext", "sext", "anyext", "trunc"):
                args = f"{m[4]}({types[m[4]]})"
            elif m[2] in ("shl", "lshr", "ashr"):
                args = f"{m[4]}, {second}({types[m[4]]})"
            elif m[2] == "ult":
                args = f"intpred(ult), {m[4]}({types[m[4]]}), {second}"
            else:
                args = f"{m[4]}, {second}"
            line = f"{m[1]}:_({m[3]}) = {OPS[m[2]]} {args}"
        elif m := re.fullmatch(r"(%\w+) = (?:load (\w+) |(%\w+) \+ |-?\d+(?: (i\d+))?$).*", line):
            types[m[1]] = m[2] or types.get(m[3]) or m[4] or "i32"
        else:
            types.update(re.findall(r"(%\w+):_\((\w+)\)(?=.* = )", line))
        out.append(line)
    return memory_cases.lines("\n".join(out), result, ty, framed)


BYTES = "%a = 1 i8\n%b = 35 i8\n%d = 69 i8\n%e = 103 i8\n%g = %p + 1\n%h = %p + 2\n%i = %p + 3\n" \
        "store i8 %a, %p\nstore i8 %b, %g\nstore i8 %d, %h\nstore i8 %e, %i\n"


# The register $vgpr0_vgpr1 of %p is the first operand of each function, and `ret` writes $vgpr0.
BRANCH = """bb.0:
%o = 0
%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o
G_BRCOND %i(i1), %bb.1
G_BR %bb.2
bb.1:
{inside}
G_BR %bb.3
bb.2:
%v:_(i32) = COPY %x
G_BR %bb.3
bb.3:
%r:_(i32) = G_PHI %u(i32), %bb.1, %v(i32), %bb.2
ret"""
EXITS = """bb.0:
%o = 0
%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o
G_BRCOND %i(i1), %bb.1
G_BR %bb.2
bb.1:
{inside}
$vgpr0 = COPY %u(i32)
S_ENDPGM 0, implicit $vgpr0
bb.2:
%r:_(i32) = COPY %x
ret"""
LOOP = """bb.0:
%o = 0
%one = 1
%three = 3
G_BR %bb.1
bb.1:
%i:_(i32) = G_PHI %o(i32), %bb.0, %j(i32), %bb.1
%s1:_(i32) = G_PHI %o(i32), %bb.0, %r(i32), %bb.1
{inside}
%r:_(i32) = G_ADD %s1, %u
%j:_(i32) = G_ADD %i, %one
%e:_(i1) = G_ICMP intpred(ult), %j(i32), %three
G_BRCOND %e(i1), %bb.1
G_BR %bb.2
bb.2:
ret"""
# One path does not write $vgpr0, so the function returns a half of its pointer there. `stop` ends the text.
STALE = """bb.0:
%o = 0
%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o
{inside}
G_BRCOND %i(i1), %bb.1
G_BR %bb.2
bb.1:
$vgpr0 = COPY %u(i32)
G_BR %bb.2
bb.2:
liveins: $vgpr0
S_ENDPGM 0, implicit $vgpr0
stop"""

# Each path writes $vgpr0, and the join returns it.
WRITTEN = """bb.0:
%o = 0
%i:_(i1) = G_ICMP intpred(ne), %n(i32), %o
{inside}
G_BRCOND %i(i1), %bb.1
G_BR %bb.2
bb.1:
$vgpr0 = COPY %u(i32)
G_BR %bb.3
bb.2:
$vgpr0 = COPY %x(i32)
G_BR %bb.3
bb.3:
liveins: $vgpr0
S_ENDPGM 0, implicit $vgpr0
stop"""


def build():
    found = {}

    def pair(name, old, new, expected, result="%r", ty="i32"):
        framed = any(re.search(r"%[st]\b", x) for x in (old, new, result or ""))
        found[name] = lines(old, result, ty, framed), lines(new, result, ty, framed), expected

    def both(name, old, new, *more, **fields):
        pair(name, old, new, PROVED, *more, **fields)
        pair(name + "_back", new, old, PROVED, *more, **fields)

    # 28B01: the bytes 01 23 45 67. The value for the other byte order is wrong.
    pair("endian_big", BYTES + "%r = load i32 %p", BYTES + "%r = 19088743", REFUTED)
    # A load from several stores: `MemRel.gathered` in GMIR/MemoryAlias.lean.
    pair("endian_little", BYTES + "%r = load i32 %p", BYTES + "%r = 1732584193", PROVED)
    pair("endian_low_byte", "%a = load i32 %p\n%r = trunc i8 %a", "%r = load i8 %p", PROVED, ty="i8")
    pair("endian_high_byte", "%a = load i32 %p\n%r = trunc i8 %a", "%g = %p + 3\n%r = load i8 %g", REFUTED, ty="i8")

    # 28B02: the number of bytes comes from the memory type.
    pair("wide_read", "%r = zload i32 s8 %p", "%a = load i32 %p, align 1\n%r = and i32 %a, 255", REFUTED)
    pair("wide_read_aligned", "%r = zload i32 s8 %p, align 4", "%a = load i32 %p\n%r = and i32 %a, 255", "UNKNOWN")
    pair("narrow_read", "%a = load i32 %p\n%r = and i32 %a, 255", "%r = zload i32 s8 %p, align 4", PROVED)
    pair("narrow_read_half", "%a = load i32 %p\n%r = and i32 %a, 65535", "%r = zload i32 s16 %p, align 4", PROVED)
    pair("narrow_read_sign", "%a = load i32 %p\n%r = inreg i32 %a, 8", "%r = sload i32 s8 %p, align 4", PROVED)
    pair("narrow_read_mask", "%a = load i32 %p\n%r = and i32 %a, 511", "%r = zload i32 s8 %p, align 4", REFUTED)
    pair("narrow_read_ext", "%a = zload i32 s16 %p\n%r = and i32 %a, 255", "%r = zload i32 s8 %p, align 2", PROVED)
    pair("narrow_read_store", "%a = load i32 %p\nstore i32 %x, %q\n%r = and i32 %a, 255",
         "store i32 %x, %q\n%r = zload i32 s8 %p, align 4", REFUTED)
    pair("extending_unused", "%a = zload i32 s8 %p", "", PROVED, "%x")
    pair("extending_new", "", "%a = zload i32 s8 %p", REFUTED, "%x")
    pair("whole_unused", "%a = load i32 %p", "", PROVED, "%x")
    pair("whole_new", "", "%a = load i32 %p", REFUTED, "%x")
    pair("any_extending_unused", "%a = load i32 s8 %p", "", PROVED, "%x")
    pair("any_extending_new", "", "%a = load i32 s8 %p", REFUTED, "%x")

    # 28B03: a weaker alignment, and a promise that nothing gives.
    pair("align_raised", "%r = zload i32 s16 %p, align 1", "%r = zload i32 s16 %p", REFUTED)
    pair("align_raised_word", "%r = load i32 %p, align 1", "%r = load i32 %p, align 4", REFUTED)
    pair("align_lowered", "%r = zload i32 s16 %p", "%r = zload i32 s16 %p, align 1", PROVED)
    pair("align_unaligned", "%a = load i32 %p, align 1\n%r = and i32 %a, 255", "%r = zload i32 s8 %p", PROVED)
    pair("align_byte", "%r = sload i32 s8 %p, align 4", "%a = load i8 %p, align 4\n%r = sext i32 %a", PROVED)
    pair("align_narrow_raised", "%a = load i32 %p, align 1\n%r = and i32 %a, 65535", "%r = zload i32 s16 %p", REFUTED)

    # 28B04: what the operand must say. Both functions are equal after the memory instruction.
    more = "%r:_(i32) = COPY %x"
    for name, text in dict(
            missing="%a:_(i32) = G_ZEXTLOAD %p(p1)",
            two="%a:_(i32) = G_ZEXTLOAD %p(p1) :: (load (s8), addrspace 1), (load (s8), addrspace 1)",
            two_different="%a:_(i32) = G_LOAD %p(p1) :: (load (s32), addrspace 1), (load (s8), addrspace 1)",
            other_space="%a:_(i32) = G_ZEXTLOAD %p(p1) :: (load (s8), addrspace 3)",
            no_space="%a:_(i32) = G_ZEXTLOAD %p(p1) :: (load (s8))",
            store_operand="%a:_(i32) = G_ZEXTLOAD %p(p1) :: (store (s8), addrspace 1)",
            equal_size="%a:_(i32) = G_ZEXTLOAD %p(p1) :: (load (s32), addrspace 1)",
            too_wide="%a:_(i32) = G_LOAD %p(p1) :: (load (s64), addrspace 1)",
            unknown_size="%a:_(i32) = G_LOAD %p(p1) :: (load unknown-size, addrspace 1)",
            target_flag="%a:_(i32) = G_ZEXTLOAD %p(p1) :: (\"amdgpu-noclobber\" load (s8), addrspace 1)",
            dereferenceable="%a:_(i32) = G_ZEXTLOAD %p(p1) :: (dereferenceable load (s8), addrspace 1)",
            invariant="%a:_(i32) = G_ZEXTLOAD %p(p1) :: (invariant load (s8), addrspace 1)",
            volatile="%a:_(i32) = G_ZEXTLOAD %p(p1) :: (volatile load (s8), addrspace 1)",
            atomic="%a:_(i32) = G_ZEXTLOAD %p(p1) :: (load monotonic (s8), addrspace 1)").items():
        pair("operand_" + name, text + "\n" + more, more, OPEN)
        pair("operand_" + name + "_new", more, text + "\n" + more, OPEN)
    # A load of one bit reads one byte (42ab747b). An unused load can go. A new load can read an address without permission.
    bit = "%a:_(i32) = G_ZEXTLOAD %p(p1) :: (load (s1), addrspace 1)\n" + more
    pair("operand_bit", bit, more, PROVED)
    pair("operand_bit_new", more, bit, REFUTED)
    pair("operand_offset", "%r:_(i32) = G_ZEXTLOAD %p(p1) :: (load (s8) from unknown-address + 4, align 4, addrspace 1)",
         "%a:_(i8) = G_LOAD %p(p1) :: (load (s8) from unknown-address + 4, align 4, addrspace 1)\n%r = zext i32 %a", PROVED)
    for space, p in dict(flat="%f", local="%l", constant="%c", private="%z").items():
        pair("space_" + space, f"%a = load i8 {p}\n%r = sext i32 %a", f"%r = sload i32 s8 {p}", PROVED)
        pair("space_" + space + "_wrong", f"%a = load i8 {p}\n%r = sext i32 %a", f"%r = zload i32 s8 {p}", REFUTED)

    # 28B05: a load and an extension.
    both("fuse_zero", "%a = load i8 %p\n%r = zext i32 %a", "%r = zload i32 s8 %p")
    both("fuse_sign", "%a = load i8 %p\n%r = sext i32 %a", "%r = sload i32 s8 %p")
    both("fuse_any", "%a = load i8 %p\n%r = anyext i32 %a", "%r = load i32 s8 %p")
    both("fuse_half", "%a = load i16 %p\n%r = sext i32 %a", "%r = sload i32 s16 %p")
    both("fuse_twice", "%a = zload i16 s8 %p\n%r = zext i32 %a", "%r = zload i32 s8 %p")
    both("fuse_sign_twice", "%a = sload i16 s8 %p\n%r = sext i32 %a", "%r = sload i32 s8 %p")
    both("fuse_zero_then_sign", "%a = zload i16 s8 %p\n%r = sext i32 %a", "%r = zload i32 s8 %p")
    pair("fuse_sign_then_zero", "%a = sload i16 s8 %p\n%r = zext i32 %a", "%r = sload i32 s8 %p", REFUTED)
    pair("swap_zero", "%a = load i8 %p\n%r = zext i32 %a", "%r = sload i32 s8 %p", REFUTED)
    pair("swap_sign", "%a = load i8 %p\n%r = sext i32 %a", "%r = zload i32 s8 %p", REFUTED)
    pair("swap_load", "%r = zload i32 s8 %p", "%r = sload i32 s8 %p", REFUTED)

    # 28B06: known bits, ranges and sign bits of a load.
    pair("mask_zero", "%a = zload i32 s8 %p\n%r = and i32 %a, 255", "%r = zload i32 s8 %p", PROVED)
    pair("mask_zero_small", "%a = zload i32 s8 %p\n%r = and i32 %a, 127", "%r = zload i32 s8 %p", REFUTED)
    pair("mask_sign", "%a = sload i32 s8 %p\n%r = and i32 %a, 255", "%r = sload i32 s8 %p", REFUTED)
    pair("mask_sign_zero", "%a = sload i32 s8 %p\n%r = and i32 %a, 255", "%r = zload i32 s8 %p", PROVED)
    pair("inreg_sign", "%a = sload i32 s8 %p\n%r = inreg i32 %a, 8", "%r = sload i32 s8 %p", PROVED)
    pair("inreg_sign_wide", "%a = sload i32 s8 %p\n%r = inreg i32 %a, 16", "%r = sload i32 s8 %p", PROVED)
    pair("inreg_sign_small", "%a = sload i32 s8 %p\n%r = inreg i32 %a, 7", "%r = sload i32 s8 %p", REFUTED)
    pair("inreg_zero", "%a = zload i32 s8 %p\n%r = inreg i32 %a, 8", "%r = zload i32 s8 %p", REFUTED)
    pair("inreg_zero_wide", "%a = zload i32 s8 %p\n%r = inreg i32 %a, 9", "%r = zload i32 s8 %p", PROVED)
    pair("inreg_zero_sign", "%a = zload i32 s8 %p\n%r = inreg i32 %a, 8", "%r = sload i32 s8 %p", PROVED)
    pair("range_compare", "%a = zload i32 s8 %p\n%b = ult i1 %a, 256\n%r = zext i32 %b", "%r = 1", PROVED)
    pair("range_compare_small", "%a = zload i32 s8 %p\n%b = ult i1 %a, 255\n%r = zext i32 %b", "%r = 1", REFUTED)
    pair("range_min", "%a = zload i32 s8 %p\n%r = umin i32 %a, 255", "%r = zload i32 s8 %p", PROVED)
    pair("range_shift", "%a = zload i32 s8 %p\n%r = lshr i32 %a, 8", "%r = 0", PROVED)
    pair("range_shift_small", "%a = zload i32 s8 %p\n%r = lshr i32 %a, 7", "%r = 0", REFUTED)
    pair("range_after_store", "%a = zload i32 s8 %p\nstore i32 %x, %p\n%r = and i32 %a, 255",
         "%r = zload i32 s8 %p\nstore i32 %x, %p", PROVED)
    pair("range_other_load", "%a = zload i32 s8 %p\nstore i32 %x, %p\n%b = zload i32 s8 %p\n%r = and i32 %b, 255",
         "%r = zload i32 s8 %p\nstore i32 %x, %p", REFUTED)

    # 28B07: the high bits without a rule. The source permits each value of them, and the target can not assume one.
    pair("any_to_zero", "%r = load i32 s8 %p", "%r = zload i32 s8 %p", PROVED)
    pair("any_to_sign", "%r = load i32 s8 %p", "%r = sload i32 s8 %p", PROVED)
    pair("zero_to_any", "%r = zload i32 s8 %p", "%r = load i32 s8 %p", REFUTED)
    pair("sign_to_any", "%r = sload i32 s8 %p", "%r = load i32 s8 %p", REFUTED)
    both("any_low_zero", "%a = load i32 s8 %p\n%r = trunc i8 %a", "%a = zload i32 s8 %p\n%r = trunc i8 %a", ty="i8")
    both("any_low_sign", "%a = load i32 s8 %p\n%r = trunc i8 %a", "%a = sload i32 s8 %p\n%r = trunc i8 %a", ty="i8")
    both("any_low_load", "%a = load i32 s8 %p\n%r = trunc i8 %a", "%r = load i8 %p", ty="i8")
    pair("any_low_more", "%a = zload i32 s8 %p\n%r = trunc i16 %a", "%a = load i32 s8 %p\n%r = trunc i16 %a", REFUTED, ty="i16")
    both("any_mask", "%a = load i32 s8 %p\n%r = and i32 %a, 255", "%r = zload i32 s8 %p")
    both("any_inreg", "%a = load i32 s8 %p\n%r = inreg i32 %a, 8", "%r = sload i32 s8 %p")
    both("any_shifts", "%a = load i32 s8 %p\n%b = shl i32 %a, 24\n%r = ashr i32 %b, 24", "%r = sload i32 s8 %p")
    pair("any_mask_more", "%a = load i32 s8 %p\n%r = and i32 %a, 511", "%r = zload i32 s8 %p", PROVED)
    pair("any_mask_more_back", "%r = zload i32 s8 %p", "%a = load i32 s8 %p\n%r = and i32 %a, 511", REFUTED)
    # Exactly one of bits 10 and 11 must be set to distinguish the XOR from zero.
    pair("any_one_bit", "%a = zload i32 s8 %p\n%r = 0", "%a = load i32 s8 %p\n%b = lshr i32 %a, 10\n%d = lshr i32 %a, 11\n"
         "%e = xor i32 %b, %d\n%r = and i32 %e, 1", REFUTED)
    pair("any_wrong_low", "%r = load i16 s8 %p", "%a = zload i16 s8 %p\n%r = add i16 %a, 1", REFUTED, ty="i16")
    pair("any_used_twice", "%a = load i32 s8 %p\n%b = and i32 %a, 255\n%r = add i32 %a, %b",
         "%a = zload i32 s8 %p\n%r = add i32 %a, %a", PROVED)

    # 28B08: repeated loads.
    pair("repeat_zero", "%a = zload i32 s8 %p\n%b = zload i32 s8 %p\n%r = sub i32 %a, %b", "%a = zload i32 s8 %p\n%r = sub i32 %a, %a", PROVED)
    pair("repeat_mixed", "%a = zload i32 s8 %p\n%b = load i8 %p\n%d = zext i32 %b\n%r = sub i32 %a, %d",
         "%a = zload i32 s8 %p\n%r = sub i32 %a, %a", PROVED)
    pair("repeat_any", "%a = load i32 s8 %p\n%b = load i32 s8 %p\n%r = sub i32 %a, %b", "%a = load i32 s8 %p\n%r = sub i32 %a, %a", PROVED)
    # Splitting is wrong for a stable choice, but each use may also choose its own high bits.
    for ty, suffix in (("i16", ""), ("i32", "_wide")):
        split = f"%a = load {ty} s8 %p\n%b = load {ty} s8 %p\n%r = sub {ty} %a, %b"
        pair("repeat_any_split" + suffix, f"%a = load {ty} s8 %p\n%r = sub {ty} %a, %a", split, "UNKNOWN", ty=ty)
        # Fix the source high bits so that the difference is zero under both readings.
        pair("repeat_zero_split" + suffix, f"%a = load {ty} s8 %p\n%b = trunc i8 %a\n%d = zext {ty} %b\n%r = sub {ty} %d, %d",
             split, REFUTED, ty=ty)
    # The second load reads the same bytes, so it needs no other permission, also if nothing uses its value.
    both("repeat_dead", "%r = load i32 %p", "%r = load i32 %p\n%b = load i32 %p")
    both("repeat_unused", "%a = load i32 %p", "%a = load i32 %p\n%b = load i32 %p", "%x")
    both("repeat_sum", "%a = load i32 %p\n%d = add i32 %a, %x\n%r = xor i32 %d, %y",
         "%a = load i32 %p\n%b = load i32 %p\n%d = add i32 %b, %x\n%r = xor i32 %d, %y")
    pair("repeat_sum_wrong", "%a = load i32 %p\n%d = add i32 %a, %x\n%r = xor i32 %d, %y",
         "%a = load i32 %p\n%b = load i32 %p\n%d = add i32 %b, %y\n%r = xor i32 %d, %x", REFUTED)
    pair("repeat_store_other", "%a = zload i32 s8 %p\nstore i32 %x, %q\n%b = zload i32 s8 %p\n%r = sub i32 %a, %b",
         "%a = zload i32 s8 %p\nstore i32 %x, %q\n%r = sub i32 %a, %a", REFUTED)
    pair("repeat_store_local", "%a = zload i32 s8 %p\nstore i32 %x, %l\n%b = zload i32 s8 %p\n%r = sub i32 %a, %b",
         "%a = zload i32 s8 %p\nstore i32 %x, %l\n%r = sub i32 %a, %a", PROVED)
    pair("repeat_volatile", "%a = zload i32 s8 %p, volatile\n%b = zload i32 s8 %p, volatile\n%r = sub i32 %a, %b",
         "%a = zload i32 s8 %p, volatile\n%r = sub i32 %a, %a", OPEN)
    pair("repeat_uninitialized", "%a = zload i32 s8 %s\n%b = zload i32 s8 %s\n%r = sub i32 %a, %b",
         "%a = zload i32 s8 %s\n%r = sub i32 %a, %a", OPEN)
    pair("repeat_stored", "%v = trunc i8 %x\nstore i8 %v, %s\n%a = zload i32 s8 %s\n%r = and i32 %a, 255",
         "%r = and i32 %x, 255", PROVED)

    # Real AMDGPU tests return $vgpr0, which is a part of the address register $vgpr0_vgpr1.
    def shared(name, old, new, expected, before=""):
        pair("shared_" + name, old, new, expected)
        rows = [[x.replace("$vgpr16", "$vgpr0") for x in part[:part.index("stop") if "stop" in part else None]]
                for part in found["shared_" + name][:2]]
        for part in rows if before else ():
            part.insert(1, before)
        found["shared_" + name] = *rows, expected
    shared("zero", "%a = load i32 s8 %p\n%r = and i32 %a, 255", "%r = zload i32 s8 %p", PROVED)
    shared("sign", "%a = load i32 s16 %p\n%r = inreg i32 %a, 16", "%r = sload i32 s16 %p", PROVED)
    shared("zero_small", "%a = zload i32 s8 %p\n%r = and i32 %a, 127", "%r = zload i32 s8 %p", REFUTED)
    # The first expectation of `shared_input` was PROVED. The contract refuses two entry registers that share storage
    # (region_core.contract.register_overlap), for a proof and for a refutation.
    shared("input", "%a = zload i32 s8 %p\n%r = and i32 %a, 255", "%r = zload i32 s8 %p", OPEN, "%90:_(i32) = COPY $vgpr1")
    shared("input_wrong", "%a = zload i32 s8 %p\n%r = and i32 %a, 127", "%r = zload i32 s8 %p", OPEN, "%90:_(i32) = COPY $vgpr1")
    shared("late", "%a = zload i32 s8 %p\n$vgpr0 = COPY %a(i32)\n%b:_(p1) = COPY $vgpr0_vgpr1\n%r = zload i32 s8 %b",
           "%a = zload i32 s8 %p\n$vgpr0 = COPY %a(i32)\n%b:_(p1) = COPY $vgpr0_vgpr1\n%r = zload i32 s8 %p", OPEN)
    # The same views on several paths and in a loop. The entry block has the only read of the pair.
    mask, small, plain = ("%a = zload i32 s8 %p\n%u = and i32 %a, 255", "%a = zload i32 s8 %p\n%u = and i32 %a, 127",
                          "%u = zload i32 s8 %p")
    for name, text in dict(branch=BRANCH, exits=EXITS, loop=LOOP).items():
        shared(name, text.format(inside=mask), text.format(inside=plain), PROVED)
        shared(name + "_wrong", text.format(inside=small), text.format(inside=plain), REFUTED)
    # In the machine these two functions are different. With two independent names the second read is the pointer again.
    again = "%w:_(p1) = COPY $vgpr0_vgpr1\n%u = zload i32 s8 %w\n$vgpr0 = COPY %u(i32)"
    shared("loop_late", LOOP.format(inside=again), LOOP.format(inside=plain + "\n$vgpr0 = COPY %u(i32)"), OPEN)
    # Each path writes the result, and the exit is in the join.
    shared("each_path", WRITTEN.format(inside=mask), WRITTEN.format(inside=plain), PROVED)
    shared("each_path_wrong", WRITTEN.format(inside=small), WRITTEN.format(inside=plain), REFUTED)
    # Two correct pairs without a verdict: one path does not write the result, and a read in a later block.
    shared("stale", STALE.format(inside=mask), STALE.format(inside=plain), OPEN)
    late = EXITS.replace("bb.1:\n", "bb.1:\nliveins: $vgpr0_vgpr1\n")
    shared("read_later", late.format(inside="%w:_(p1) = COPY $vgpr0_vgpr1\n%a = zload i32 s8 %w\n%u = and i32 %a, 255"),
           late.format(inside="%w:_(p1) = COPY $vgpr0_vgpr1\n%u = zload i32 s8 %w"), OPEN)
    return found


ID = {
    "28B01": ("endian_*",),
    "28B02": ("wide_read*", "narrow_read*", "whole_*", "extending_*", "any_extending_*"),
    "28B03": ("align_*",),
    "28B04": ("operand_*", "space_*"),
    "28B05": ("fuse_*", "swap_*"),
    "28B06": ("mask_*", "inreg_*", "range_*"),
    "28B07": ("any_to_*", "zero_to_any", "sign_to_any", "any_low_*", "any_mask*", "any_inreg*", "any_shifts*", "any_wrong_low",
              "any_used_twice", "any_one_bit"),
    "28B08": ("repeat_*",),
    # Two names of one register (region_graph.Builder.separate). The real tests of 28B05 have this form.
    "views": ("shared_*",)}
