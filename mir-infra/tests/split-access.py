"""Check one memory access against its parts.

The legalizer divides an access into smaller accesses at the same pointer plus constants. GMIR/MemorySplit.lean checks each byte,
each alignment and each value. GMIR/MemoryObjects.lean has the object of the pointer, for the flag inbounds. The reverse direction of each pair is a merge of adjacent accesses."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("split-access"), Path("split-access-aarch64")
P, R, N, S = "PROVED", "REFUTED", "UNKNOWN", "UNSUPPORTED"
HEADS = ('--- |\n  target triple = "amdgcn-amd-amdhsa"\n', '--- |\n  target triple = "aarch64"\n')
TAIL = '  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }\n...\n'
V4, V2 = "<4 x s32>", "<2 x s32>"


def load(name, size, *, base="%p", type="s32", op="G_LOAD", align=1, volatile="", space="1"):
    return f"%{name}:_({type}) = {op} {base}(p{space}) :: ({volatile}load ({size}), align {align}, addrspace {space})"


def store(value, size, *, base="%p", type="s32", align=1, volatile="", space="1"):
    return f"G_STORE %{value}({type}), {base}(p{space}) :: ({volatile}store ({size}), align {align}, addrspace {space})"


def at(offset, name="q", flags="", base="%p", space="1"):
    return [f"%o{name}:_(s64) = G_CONSTANT i64 {offset}", f"%{name}:_(p{space}) = {flags}G_PTR_ADD {base}, %o{name}(s64)"]


def constant(name, value):
    return f"%{name}:_(s32) = G_CONSTANT i32 {value}"


def join(high="%b", low="%a", by=16):
    return [constant("k", by), f"%s:_(s32) = G_SHL {high}, %k(s32)", f"%r:_(s32) = G_OR %s, {low}"]


def high(by=16, source="%x"):
    return [constant("k", by), f"%h:_(s32) = G_LSHR {source}, %k(s32)"]


WHOLE = [load("r", "s32", align=4)]
SHORT = {"op": "G_ZEXTLOAD"}
LOW = load("a", "s16", align=4, **SHORT)
HIGH = load("b", "s16", base="%q", align=2, **SHORT)
WORD = [store("x", "s32", align=4)]
DOWN, UP = store("x", "s16", align=4), store("h", "s16", base="%q", align=2)
VECTOR = [load("r", V4, type=V4, align=16)]
PARTS = [load("a", V2, type=V2, align=16), *at(8), load("b", V2, type=V2, base="%q", align=8)]
SMALL = [load("n", "s24", type="s24"), "%r:_(s32) = G_ANYEXT %n(s24)"]
BYTES = [load("a", "s16", **SHORT), *at(2), load("b", "s8", base="%q")]
# AMDGPU can read byte 3 too, because the alignment is 4 (MemoryEffect.block).
SHORTER = [load("r", "s24", align=4, **SHORT)]
MASKED = ["%t:_(s32) = G_OR %s, %a", constant("m", 0xffffff), "%r:_(s32) = G_AND %t, %m"]
COVER = [LOW, *at(2), HIGH, *join()[:2], *MASKED]

# The old body, the new body, and the answers of the two directions.
LOADS = {
    "halves": (WHOLE, [LOW, *at(2), HIGH, *join()], P, P),
    # The old access shows that the sums do not wrap, and that the address of an old part is not poison.
    "no_wrap": (WHOLE, [LOW, *at(2, flags="nuw "), HIGH, *join()], P, P),
    "last_first": (WHOLE, [*at(2, flags="nuw "), HIGH, LOW, *join()], P, P),
    # Base + 2 is not the lowest address, and the sum with -2 wraps.
    "wraps": ([*at(2), load("r", "s32", base="%q")],
              [*at(2), load("a", "s16", base="%q", **SHORT), *at(4, "t"), *at(-2, "u", "nuw ", "%t"),
               load("b", "s16", base="%t", **SHORT), *join()], P, N),
    "wraps_used": ([load("r", "s32")],
                   [load("a", "s16", **SHORT), *at(4, "t"), *at(-2, "u", "nuw ", "%t"),
                    load("b", "s16", base="%u", **SHORT), *join()], R, N),
    "lost_byte": (WHOLE, [LOW, *at(2), load("b", "s8", base="%q", **SHORT), *join()], R, R),
    "exchanged": (WHOLE, [LOW, *at(2), HIGH, *join("%a", "%b")], R, R),
    "wrong_offset": (WHOLE, [LOW, *at(3), load("b", "s16", base="%q", **SHORT), *join()], R, R),
    "aligned_more": ([load("r", "s32", align=2)], [LOW, *at(2), HIGH, *join()], R, P),
    # The parts permit only an alignment of 2, and the merge needs 4.
    "aligned_less": (WHOLE, [load("a", "s16", align=2, **SHORT), *at(2), HIGH, *join()], P, R),
    "overlap": (WHOLE, [LOW, *at(1), load("b", "s16", base="%q", **SHORT), *join()], R, R),
    # The two parts read byte 1 two times. As the old side, they give two names for this byte.
    "overlap_right": (WHOLE, [LOW, *at(1), load("b", "s24", base="%q", **SHORT), *join(by=8)], P, N),
    # The parts together read the aligned block of the old load. No part is wider than the old load.
    "block": (SHORTER, COVER, N, P),
    "block_wrong": (SHORTER, [LOW, *at(2), HIGH, *join()], R, R),
    "block_aligned_less": ([load("r", "s24", align=2, **SHORT)],
                           [load("a", "s16", align=2, **SHORT), *at(2), HIGH, *join()[:2], *MASKED], R, None),
    # An undefined high bit on the new side: this form has no counterexample then.
    "block_extended": (SHORTER, [load("w", "s16", align=4), constant("l", 0xffff), "%a:_(s32) = G_AND %w, %l", *at(2),
                                 load("b", "s16", base="%q", align=2), *join()[:2], *MASKED], N, None),
    # The block of a load of 4 bytes has 4 bytes, also if the alignment is 8.
    "block_end": ([load("r", "s32", align=8)],
                  [load("a", "s16", align=8, **SHORT), *at(2), HIGH, *join(), *at(4, "e"),
                   load("d", "s8", base="%e", **SHORT)], R, P),
    "volatile": ([load("r", "s32", volatile="volatile ")], [LOW, *at(2), HIGH, *join()], S, None),
    # The high byte of the old G_ANYEXT is undefined. A G_LOAD that is smaller than its result has the same rule.
    "extended": (SMALL, [*BYTES, *join()], P, None),
    "extended_wrong": (SMALL, [*BYTES, *join(by=8)], N, None),
}
STORES = {
    "store_halves": (WORD, [*high(), *at(2), DOWN, UP], P, P),
    "store_no_wrap": (WORD, [*high(), *at(2, flags="nuw "), UP, DOWN], P, P),
    "store_lost": (WORD, [*high(), *at(2), DOWN, store("h", "s8", base="%q")], R, R),
    "store_exchanged": (WORD, [*high(), *at(2), store("h", "s16", align=4), store("x", "s16", base="%q")], R, R),
    "store_offset": (WORD, [*high(), *at(3), DOWN, store("h", "s16", base="%q")], R, R),
    "store_aligned": ([store("x", "s32", align=2)], [*high(), *at(2), DOWN, UP], R, P),
    "store_overlap": (WORD, [*high(), *at(1), DOWN, store("h", "s16", base="%q")], R, R),
    # The second store writes byte 1 again, with the same value.
    "store_again": (WORD, [*high(8), *at(1), DOWN, store("h", "s24", base="%q")], P, P),
    # A store never has the permission for the aligned block.
    "store_block": ([store("x", "s24", align=4)], [*high(), *at(2), DOWN, UP], R, None),
    "store_volatile": ([store("x", "s32", volatile="volatile ")], [*high(), *at(2), DOWN, UP], S, None),
}
IN = "nuw inbounds "


def far(offset, high="%b", low="%a"):
    return [LOW, *at(offset, "t", "inbounds "), *at(2 - offset, base="%t"), HIGH, *join(high, low)]


# The flag inbounds (GMIR/MemoryObjects.lean). An old access of n bytes at %p shows that %p + k is in the object for 0 <= k <= n. A
# counterexample states the object, and each flag of its new side holds.
OBJECTS = {
    "in_halves": (WHOLE, [LOW, *at(2, flags=IN), HIGH, *join()], P, P),
    # The address after the last byte is in the object too.
    "in_end": (WHOLE, [LOW, *at(4, "t", "inbounds "), *at(-2, flags="inbounds ", base="%t"), HIGH, *join()], P, P),
    # The old parts touch each other, so they show one range.
    "in_adjacent": ([LOW, *at(2), HIGH, *join()],
                    [*at(4, "t", "inbounds "), *at(-4, "u", "inbounds ", "%t"), load("r", "s32", base="%u", align=4)], P, P),
    "in_old": ([*at(4, "t", IN), load("r", "s32", base="%t")],
               [*at(4, "t"), load("a", "s16", base="%t", **SHORT), *at(6), load("b", "s16", base="%q", **SHORT), *join()], P, None),
    # No old access shows that %p itself is in the object.
    "in_base": ([*at(4, "t"), load("r", "s32", base="%t")],
                [*at(4, "t", "inbounds "), load("a", "s16", base="%t", **SHORT), *at(6), load("b", "s16", base="%q", **SHORT), *join()],
                N, None),
    "in_lost": (WHOLE, [LOW, *at(2, flags=IN), load("b", "s8", base="%q", **SHORT), *join()], R, R),
    "in_exchanged": (WHOLE, [LOW, *at(2, flags=IN), HIGH, *join("%a", "%b")], R, R),
    "in_offset": (WHOLE, [LOW, *at(1, flags=IN), load("b", "s16", base="%q", **SHORT), *join()], R, R),
    "in_aligned": ([load("r", "s32", align=2)], [LOW, *at(2, flags=IN), HIGH, *join()], R, P),
    # The address is in the object, and the access ends one byte after it.
    "in_outside": ([load("r", "s32")], [load("a", "s16", **SHORT), *at(2, flags=IN), load("w", "s24", base="%q", **SHORT),
                                        constant("l", 0xffff), "%b:_(s32) = G_AND %w, %l", *join()], R, N),
    # Only the flag is wrong: the address is before the object or after its end, or the sum wraps.
    "in_past": (WHOLE, [LOW, *at(5, "t", "inbounds "), *at(-3, base="%t"), HIGH, *join()], N, P),
    "in_before": (WHOLE, [LOW, *at(-1, "t", "inbounds "), *at(3, base="%t"), HIGH, *join()], N, P),
    "in_wraps": (WHOLE, [LOW, *at(4, "t", "inbounds "), *at(-2, flags=IN, base="%t"), HIGH, *join()], N, P),
    # The object of a counterexample has less than 16384 bytes and contains both ends of a sum with inbounds.
    "in_far": (WHOLE, far(5000, "%a", "%b"), R, R),
    "in_far_right": (WHOLE, far(5000), N, P),
    "in_too_far": (WHOLE, far(20000, "%a", "%b"), N, N),
    # The old load ends after 16383 bytes, and its aligned block after 16384 bytes.
    "in_far_block": ([*at(16380, "e"), load("r", "s24", base="%e", align=4, **SHORT)],
                     [*at(16380, "e"), load("a", "s16", base="%e", align=4, **SHORT), *at(16382, flags="inbounds "), HIGH, *join()], N, N),
    # The object of a counterexample contains the aligned block of the old load.
    "in_block": (SHORTER, [LOW, *at(2, flags=IN), HIGH, *join()[:2], *MASKED], N, P),
    "in_extended": (SMALL, [load("a", "s16", **SHORT), *at(2, flags=IN), load("b", "s8", base="%q"), *join()], P, None),
    "in_extended_wrong": (SMALL, [load("a", "s16", **SHORT), *at(2, flags=IN), load("b", "s8", base="%q"), *join(by=8)], N, None),
    # A sum without a use has no effect.
    "in_unused": (WHOLE, [LOW, *at(2, flags=IN), HIGH, *join(), *at(9, "t", "inbounds ")], P, P),
    # The claim has one object, for the pointer of the accesses.
    "in_other": (WHOLE, ["%g:_(p1) = COPY $vgpr8_vgpr9", LOW, *at(2, flags=IN, base="%g"), HIGH, *join()], S, None),
    # An object can start at 0 in an address space other than 0. The proof is for each object.
    "in_space_3": (WHOLE, [LOW, *at(2, flags=IN), HIGH, *join()], P, P),
    "in_space_5": (WHOLE, [LOW, *at(2, flags=IN), HIGH, *join()], P, P),
    "in_space_3_wrong": (WHOLE, [LOW, *at(2, flags=IN), HIGH, *join("%a", "%b")], R, R),
    # A flat pointer. All accesses have one pointer, so no access can use local or private memory by its own address space.
    "in_space_0": (WHOLE, [LOW, *at(2, flags=IN), HIGH, *join()], P, P),
    "in_space_0_wrong": (WHOLE, [LOW, *at(2, flags=IN), HIGH, *join("%a", "%b")], R, R),
    "in_space_0_scalar": (WHOLE, [LOW, *at(2, flags=IN), HIGH, *join()], P, P),
    "in_space_0_scalar_wrong": (WHOLE, [LOW, *at(1, flags=IN), load("b", "s16", base="%q", **SHORT), *join()], R, R),
}
OBJECT_STORES = {
    "in_store_halves": (WORD, [*high(), *at(2, flags=IN), DOWN, UP], P, P),
    "in_store_lost": (WORD, [*high(), *at(2, flags=IN), DOWN, store("h", "s8", base="%q")], R, R),
    "in_store_exchanged": (WORD, [*high(), *at(2, flags=IN), store("h", "s16", align=4), store("x", "s16", base="%q")], R, R),
    "in_store_offset": (WORD, [*high(), *at(1, flags=IN), DOWN, store("h", "s16", base="%q")], R, R),
    "in_store_outside": (WORD, [*high(), *at(3, flags=IN), DOWN, store("h", "s16", base="%q")], R, R),
    "in_store_space_0": (WORD, [*high(), *at(2, flags=IN), DOWN, UP], P, P),
    "in_store_space_0_wrong": (WORD, [*high(), *at(2, flags=IN), store("h", "s16", align=4), store("x", "s16", base="%q")], R, R),
    "in_store_past": (WORD, [*high(), DOWN, *at(5, "t", "inbounds "), *at(-3, base="%t"), UP], N, P),
}
H2, B2, I16 = "<2 x s16>", "<2 x s8>", "s16"


def lanes(type):
    return [load("v", type, type=type, align=4), f"%r:_(s32) = G_BITCAST %v({type})"]


def swapped(type, element):
    return ["%c:_({0}), %d:_({0}) = G_UNMERGE_VALUES %v({1})".format(element, type), f"%w:_({type}) = G_BUILD_VECTOR %d({element}), %c"]


PACKED = [load("v", B2, type=B2, align=2), f"%n:_(s16) = G_BITCAST %v({B2})", "%r:_(s32) = G_ANYEXT %n(s16)"]
OPEN = [load("n", "s24", type="s24", align=4), "%r:_(s32) = G_ANYEXT %n(s24)"]
# The result of a load of one byte, in two steps. The old side selects each high bit of the result.
BYTE = load("n", "s8", type="s8")
ONCE = [BYTE, "%r:_(s32) = G_ANYEXT %n(s8)"]
TWICE = [BYTE, "%h:_(s16) = G_ANYEXT %n(s8)", "%r:_(s32) = G_ANYEXT %h(s16)"]
EXTENDED = {
    "extended_twice": (ONCE, TWICE, P, P),
    "extended_zero": (ONCE, [*TWICE[:2], "%r:_(s32) = G_ZEXT %h(s16)"], P, R),
    "extended_sign": (ONCE, [BYTE, "%h:_(s16) = G_SEXT %n(s8)", TWICE[2]], P, N),
    "extended_shifted": (ONCE, [*TWICE[:2], "%i:_(s32) = G_ANYEXT %h(s16)", constant("k", 1), "%r:_(s32) = G_SHL %i, %k(s32)"], N, N),
    "extended_offset": (ONCE, [*at(1), load("n", "s8", type="s8", base="%q"), *TWICE[1:]], S, None),
    # The old bits 8 to 15 are one arbitrary value, and the old bits 16 to 31 are 0 (GMIR/MemoryOpened.lean).
    "extended_masked": ([*TWICE[:2], "%r:_(s32) = G_ZEXT %h(s16)"], [BYTE, "%i:_(s32) = G_ANYEXT %n(s8)", constant("m", 0xffff), "%r:_(s32) = G_AND %i, %m"], P, N),
    "extended_masked_less": ([*TWICE[:2], "%r:_(s32) = G_ZEXT %h(s16)"],
                             [BYTE, "%i:_(s32) = G_ANYEXT %n(s8)", constant("m", 0x1ffff), "%r:_(s32) = G_AND %i, %m"], R, N),
    # The high bits of the old result are 0.
    "extended_defined": ([BYTE, "%r:_(s32) = G_ZEXT %n(s8)"], TWICE, R, P),
}
# One load with other lanes or another size.
RESHAPED = {
    "lanes": (WHOLE, lanes(H2), P, P),
    "lanes_exchanged": (WHOLE, [*lanes(H2)[:1], *swapped(H2, I16), f"%r:_(s32) = G_BITCAST %w({H2})"], R, R),
    "lanes_aligned": ([load("r", "s32", align=2)], lanes(H2), R, P),
    "lanes_offset": (WHOLE, [*at(1), load("v", H2, type=H2, base="%q"), f"%r:_(s32) = G_BITCAST %v({H2})"], S, None),
    "lanes_lost": (lanes(H2), [load("r", "s16", align=4, **SHORT)], R, R),
    # Only the low 16 bits of the result come from the memory. The others are undefined.
    "lanes_extended": (PACKED, [load("r", "s16", align=2)], P, None),
    "lanes_extended_wrong": (PACKED, [load("a", "s16", align=2), constant("k", 8), "%r:_(s32) = G_SHL %a, %k(s32)"], N, None),
    # The new load reads the aligned block of the old load. This has no proof, and the undefined high bits have no counterexample.
    "widened": (OPEN, WHOLE, N, None),
    "widened_past": ([load("n", "s24", type="s24", align=2), OPEN[1]], [load("r", "s32", align=2)], S, None),
}


def pick(name, type="s16"):
    return f"%{name}:_({type}) = G_IMPLICIT_DEF"


def merge(high, low, name="r"):
    return f"%{name}:_(s32) = G_MERGE_VALUES %{low}(s16), %{high}"


HALF = load("n", "s16", type="s16", align=2)
# The sign bit of one choice is nine bits of the result.
SIGNS = [pick("c", "s8"), "%u:_(s16) = G_SEXT %c(s8)"]
PAIR = [load("a", "s8", align=2, **SHORT), *at(1), load("b", "s8", base="%q", **SHORT), *join(by=8)[:2], "%w:_(s32) = G_OR %s, %a"]
LOADED = [*PAIR, "%l:_(s16) = G_TRUNC %w(s32)"]
ZERO = "%u:_(s16) = G_CONSTANT i16 0"
# An arbitrary value together with a load. The value of a new choice selects the value of an old choice.
PICKED = {
    "pick": ([HALF, pick("u"), merge("u", "n")], [*LOADED, pick("v"), merge("v", "l")], P, None),
    "pick_exchanged": ([HALF, pick("u"), merge("u", "n")], [*LOADED, pick("v"), merge("l", "v")], N, None),
    # A constant is one of the values. The opposite is false.
    "pick_constant": ([HALF, pick("u"), merge("u", "n")], [*LOADED, ZERO, merge("u", "l")], P, None),
    "pick_added": ([HALF, ZERO, merge("u", "n")], [*LOADED, pick("v"), merge("v", "l")], N, None),
    "pick_extended": ([HALF, pick("u"), merge("u", "n")], [*LOADED, "%r:_(s32) = G_ANYEXT %l(s16)"], P, None),
    # Nine bits of the result are one old choice, and LLVM can read a different value for each of them. So this has no proof.
    # tests/RegionResize.lean has one old choice with two uses.
    "pick_shared": ([HALF, *SIGNS, merge("u", "n")], [*LOADED, *SIGNS, merge("u", "l")], N, None),
    "pick_independent": ([HALF, *SIGNS, merge("u", "n")], [*LOADED, pick("v"), merge("v", "l")], N, None),
    # LLVM can read a different value for each use of the G_ZEXT.
    "pick_two_uses": ([HALF, pick("c", "s8"), "%z:_(s16) = G_ZEXT %c(s8)", "%u:_(s16) = G_ADD %z, %z", merge("u", "n")],
                      [*LOADED, pick("v"), merge("v", "l")], N, None),
    # The flag inbounds together with an arbitrary value of the old side. In the second case the sum with the flag is after the end.
    "in_pick": ([HALF, pick("u"), merge("u", "n")], [PAIR[0], *at(1, flags="nuw inbounds "), *PAIR[3:], LOADED[-1], pick("v"), merge("v", "l")], P, None),
    "in_pick_past": ([HALF, pick("u"), merge("u", "n")],
                     [PAIR[0], *at(3, "t", "inbounds "), *at(-2, base="%t"), *PAIR[3:], LOADED[-1], pick("v"), merge("v", "l")], N, None),
    # A frozen value has no rule here.
    "pick_frozen": ([HALF, pick("u"), "%f:_(s16) = G_FREEZE %u", merge("f", "n")], [*LOADED, pick("v"), merge("v", "l")], S, None),
}
LOADS |= OBJECTS | RESHAPED | PICKED | EXTENDED
# A flat pointer, and a constant pointer. A memory operand that names another space than its pointer has no claim.
ENTRIES = {
    "flat_halves": (WHOLE, [LOW, *at(2, flags=IN), HIGH, *join()], P, P),
    "flat_exchanged": (WHOLE, [LOW, *at(2, flags=IN), HIGH, *join("%a", "%b")], R, R),
    "flat_offset": (WHOLE, [LOW, *at(1, flags=IN), load("b", "s16", base="%q", **SHORT), *join()], R, R),
    "flat_lost": (WHOLE, [LOW, *at(2, flags=IN), load("b", "s8", base="%q", **SHORT), *join()], R, R),
    "flat_lanes": (WHOLE, lanes(H2), P, P),
    "constant_halves": (WHOLE, [LOW, *at(2, flags="nuw "), HIGH, *join()], P, P),
    "constant_exchanged": (WHOLE, [LOW, *at(2), HIGH, *join("%a", "%b")], R, R),
    "constant_offset": (WHOLE, [LOW, *at(1), load("b", "s16", base="%q", **SHORT), *join()], R, R),
    "constant_marked": (WHOLE, [LOW, *at(2, flags="nuw "), HIGH, *join()], S, None),
    "constant_other": (WHOLE, [LOW, *at(2), load("b", "s16", base="%q", align=2, space="4", **SHORT), *join()], S, None),
}
LOADS |= ENTRIES
STORES |= {
    "flat_store_halves": (WORD, [*high(), *at(2, flags=IN), DOWN, UP], P, P),
    "flat_store_exchanged": (WORD, [*high(), *at(2, flags=IN), store("h", "s16", align=4), store("x", "s16", base="%q")], R, R),
}
STORES |= OBJECT_STORES
CUT = "%l:_(s16) = G_TRUNC %x(s32)"
KNOWN = store("l", "s16", type="s16", align=4)
V6 = "<6 x s16>"
CUTS = [f"%y:_(<3 x s32>) = G_BITCAST %v({V6})", "%a:_(s32), %b:_(s32), %c:_(s32) = G_UNMERGE_VALUES %y(<3 x s32>)",
        f"%w:_({V2}) = G_BUILD_VECTOR %a(s32), %b", store("w", V2, type=V2, align=16), *at(8), store("c", "s32", base="%q", align=8)]


def built(first):
    return f"%v:_({V6}) = G_BUILD_VECTOR %{first}(s16), %u, %u, %u, %u, %u"


MIXED = [CUT, pick("u"), merge("u", "l", "m"), store("m", "s32", align=4)]
STORES |= {
    "pick_store": (MIXED, [CUT, KNOWN, pick("v"), *at(2), store("v", "s16", type="s16", base="%q", align=2)], P, None),
    "pick_store_constant": (MIXED, [CUT, KNOWN, ZERO, *at(2), store("u", "s16", type="s16", base="%q", align=2)], P, None),
    # An old choice can be a constant or a new choice, but not the value of a register.
    "pick_store_known": (MIXED, [CUT, KNOWN, *at(2), store("l", "s16", type="s16", base="%q", align=2)], N, None),
    "pick_store_changed": (MIXED, [CUT, pick("v"), store("v", "s16", type="s16", align=4), *at(2),
                                   store("l", "s16", type="s16", base="%q", align=2)], N, None),
    "pick_store_lost": (MIXED, [CUT, KNOWN], S, None),
    # One store on each side.
    "pick_store_one": (MIXED, [CUT, pick("v"), merge("v", "l", "m"), store("m", "s32", align=4)], P, None),
    "pick_store_one_changed": (MIXED, [CUT, pick("v"), merge("l", "v", "m"), store("m", "s32", align=4)], N, None),
    "pick_store_one_aligned": ([*MIXED[:3], store("m", "s32", align=2)], MIXED, N, None),
    # A vector with arbitrary lanes, and its parts. A part can be a vector too.
    "pick_store_vector": ([pick("v", V6), store("v", V6, type=V6, align=16)], [pick("v", V6), *CUTS], P, None),
    # Each use of a G_IMPLICIT_DEF reads its own value, so the old lanes are independent too.
    "pick_store_vector_uses": ([pick("u"), built("u"), store("v", V6, type=V6, align=16)], [pick("v", V6), *CUTS], P, None),
    # The old lane 0 is known, and the new one is arbitrary.
    "pick_store_vector_known": ([CUT, pick("u"), built("l"), store("v", V6, type=V6, align=16)], [pick("v", V6), *CUTS], N, None),
    "pick_store_volatile": (MIXED, [*MIXED[:3], store("m", "s32", align=4, volatile="volatile ")], S, None),
}
# The lanes of a live-in vector. Each live-in has a value, so a word of two lanes is not poison (GMIR/MemoryJoined.lean).
H4 = "<4 x s16>"
LANES, QUAD = f"%v:_({H2}) = COPY $vgpr8", f"%v:_({H4}) = COPY $vgpr8_vgpr9"
LANE_STORE = [LANES, store("v", H2, type=H2, align=4)]
QUADS = [QUAD, f"%y:_({V2}) = G_BITCAST %v({H4})", f"%a:_(s32), %b:_(s32) = G_UNMERGE_VALUES %y({V2})"]
# One lane can be poison, because the sum can wrap.
WRAPPED = [LANES, f"%c:_(s16), %d:_(s16) = G_UNMERGE_VALUES %v({H2})", "%e:_(s16) = nuw G_ADD %c, %d", f"%w:_({H2}) = G_BUILD_VECTOR %e(s16), %d"]
ENTRY_LANES = {
    "entry_lanes": (LANE_STORE, [LANES, f"%w:_(s32) = G_BITCAST %v({H2})", store("w", "s32", align=4)], P, P),
    "entry_lanes_exchanged": (LANE_STORE, [LANES, *swapped(H2, I16), f"%y:_(s32) = G_BITCAST %w({H2})", store("y", "s32", align=4)], R, R),
    "entry_lanes_aligned": ([LANES, store("v", H2, type=H2, align=2)], LANE_STORE[:1] + [f"%w:_(s32) = G_BITCAST %v({H2})", store("w", "s32", align=4)], R, P),
    "entry_lanes_poison": ([*WRAPPED, store("w", H2, type=H2, align=4)], [*WRAPPED, f"%y:_(s32) = G_BITCAST %w({H2})", store("y", "s32", align=4)], R, N),
    # No proof for the merge: %p + 4 can wrap, and the proof does not use a flag of the old side for this.
    "entry_lanes_split": ([QUAD, store("v", H4, type=H4, align=4)], [*QUADS, store("a", "s32", align=4), *at(4), store("b", "s32", base="%q", align=4)], P, N),
    "entry_lanes_split_exchanged": ([QUAD, store("v", H4, type=H4, align=4)],
                                    [*QUADS, store("b", "s32", align=4), *at(4), store("a", "s32", base="%q", align=4)], R, R),
    "in_entry_lanes": ([QUAD, store("v", H4, type=H4, align=4)],
                       [*QUADS, store("a", "s32", align=4), *at(4, flags=IN), store("b", "s32", base="%q", align=4)], P, N),
    "in_entry_lanes_past": ([QUAD, store("v", H4, type=H4, align=4)],
                            [*QUADS, store("a", "s32", align=4), *at(12, "t", "inbounds "), *at(-8, base="%t"), store("b", "s32", base="%q", align=4)], N, N),
}
STORES |= ENTRY_LANES
# Two words of the entry in one scalar. In the second function the list of live-ins does not have them, so they can be poison.
WORDS = ["%a:_(s32) = COPY $w2", "%b:_(s32) = COPY $w3"]
WORD_STORES = [*WORDS, f"%v:_({V2}) = G_BUILD_VECTOR %a(s32), %b", store("v", V2, type=V2, align=8)], [*WORDS, "%v:_(s64) = G_MERGE_VALUES %a(s32), %b", store("v", "s64", type="s64", align=8)]
ENTRY_WORDS = {"entry_words": (*WORD_STORES, P, P), "entry_words_undeclared": (*WORD_STORES, N, P)}
VECTORS = {
    "vector": (VECTOR, [*PARTS, f"%r:_({V4}) = G_CONCAT_VECTORS %a, %b"], P, P),
    "vector_exchanged": (VECTOR, [*PARTS, f"%r:_({V4}) = G_CONCAT_VECTORS %b, %a"], R, R),
}


def body(name, lines, target):
    scalar = "$w0" if target else "$vgpr0"
    entry = "%p:_(p0) = COPY $x0" if target else "%p:_(p1) = COPY $vgpr6_vgpr7"
    if target:
        lines = [line.replace("(p1)", "(p0)").replace(", addrspace 1", "") for line in lines]
    if name.startswith("flat_"):
        entry = "%p:_(p0) = COPY $vgpr6_vgpr7"
        lines = [line.replace("(p1)", "(p0)").replace("addrspace 1", "addrspace 0") for line in lines]
    if name.startswith("constant_"):
        entry = "%p:_(p4) = COPY $vgpr6_vgpr7"
        space = "1" if name in ("constant_marked", "constant_other") else "4"
        lines = [line.replace("(p1)", "(p4)").replace("addrspace 1", f"addrspace {space}") for line in lines]
    for space in "35":
        if f"_space_{space}" in name:
            entry = f"%p:_(p{space}) = COPY $vgpr6"
            lines = [line.replace("p1)", f"p{space})").replace("addrspace 1", f"addrspace {space}").replace("i64", "i32").replace("s64", "s32")
                     for line in lines]
    if "_space_0" in name:
        entry = f"%p:_(p0) = COPY {'$sgpr6_sgpr7' if 'scalar' in name else '$vgpr6_vgpr7'}"
        lines = [line.replace("p1)", "p0)").replace(", addrspace 1", "") for line in lines]
    if name in STORES or name in ENTRY_WORDS:
        entry += f"\n  %x:_(s32) = COPY {'$w1' if target else scalar}"
        end = ["RET_ReallyLR" if target else "S_ENDPGM 0"]
    elif name in VECTORS:
        end = ["$vgpr0_vgpr1_vgpr2_vgpr3 = COPY %r", "S_ENDPGM 0, implicit $vgpr0_vgpr1_vgpr2_vgpr3"]
    else:
        end = [f"{scalar} = COPY %r", ("RET_ReallyLR" if target else "S_ENDPGM 0,") + f" implicit {scalar}"]
    lives = ", ".join(line.split("COPY ")[1] for line in [*entry.splitlines(), *lines] if "COPY $" in line and not (name == "entry_words_undeclared" and line in WORDS))
    # The machine verifier accepts an undeclared read only without liveness.
    tracked = "tracksRegLiveness: false\n" if name == "entry_words_undeclared" else ""
    return f"---\nname: {name}\n{tracked}body: |\n  bb.0:\n  liveins: {lives}\n  {entry}\n" + "".join(f"  {line}\n" for line in [*lines, *end]) + "...\n"


# The AArch64 functions show that the proof has no condition about the target. The aligned block has one: only AMDGPU can read it.
CASES = LOADS | STORES | VECTORS, {
    **{name: (LOADS | STORES)[name] for name in ("halves", "exchanged", "store_halves", "store_exchanged", "in_halves", "in_exchanged",
                                                            "in_store_halves", "in_store_lost", "in_past", "lanes", "lanes_exchanged")},
    **ENTRY_WORDS,
    # Only AMDGPU can read the aligned block, so this target has no such pair.
    "widened": (OPEN, WHOLE, S, None),
    "block": (SHORTER, COVER, R, P),
}


def run(*args, code):
    done = subprocess.run([gm, *map(str, args)], stdout=subprocess.PIPE, text=True)
    assert done.returncode == code, done
    return json.loads(done.stdout)


def write(target):
    files = [Path(f"{evidence[target]}-{side}.mir") for side in (0, 1)]
    for side, path in enumerate(files):
        path.write_text(HEADS[target] + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in CASES[target])
                        + (TAIL if not target else TAIL.split("}\n")[0].split("{")[0] + "{ nounwind }\n...\n")
                        + "".join(body(name, case[side], target) for name, case in CASES[target].items()))
    return files


def check(target, report):
    rows = report["runs"][0]["functions"]
    assert set(rows) == set(CASES[target])
    for name, (_, _, *wants) in CASES[target].items():
        row = rows[name]
        found = row.get("forwardStatus", row["status"]), row.get("reverse", {}).get("status")
        assert found[0] == wants[0] and wants[1] in (None, found[1]), (name, wants, row)
        if found[0] == P:
            assert "refines_of_divided" in (evidence[target] / row["claim"]).read_text(), row
        # Only the lanes of the entry need the contract.
        if found[0] == P:
            assert ("entryPolicy" in row) == (name in ("entry_lanes", "entry_lanes_split", "in_entry_lanes", "entry_words")), (name, row)
        if found[0] == R:
            assert row["scope"] == "Function" and row["witness"], row
        for side in (row, row.get("reverse", {})):
            objects = side.get("inputPremises", {}).get("objects")
            assert bool(objects) == (side.get("status") == R and "inbounds" in str(CASES[target][name][:2])), (name, side)
        if name in ("block", "in_block") and found[0] == N:
            assert "aligned block" in row["reason"], row
        if name in ("in_past", "in_before", "in_wraps", "in_base", "in_store_past", "in_far_right"):
            assert "G_PTR_ADD with inbounds" in row["reason"] and "16384" not in row["reason"], row
        if name in ("extended_wrong", "in_extended_wrong", "block_extended", "lanes_extended_wrong", "widened") and found[0] == N:
            assert "undefined high bits" in row["reason"], row
        if name.startswith("pick") and found[0] == N and name not in ("pick_shared", "pick_independent", "pick_two_uses"):
            assert "G_IMPLICIT_DEF" in row["reason"], row
        for size in {"in_too_far": (20000,), "in_far_block": (16384,)}.get(name, ()):
            assert all("less than 16384 bytes" in side["reason"] and f"need {size} bytes" in side["reason"] for side in (row, row["reverse"])), row


if __name__ == "__main__" and sys.argv[1] == "prove":
    for target, out in enumerate(evidence):
        check(target, run("diff", *write(target), "--strict-ci", "--output", out, code=4))
if __name__ == "__main__" and sys.argv[1] == "replay":
    for out in evidence:
        assert run("replay", "--strict", "--evidence", out, code=0)["status"] == "ACCEPTED", out
    path = evidence[1] / "report.json"
    text = path.read_text()
    forged = json.loads(text)
    forged["runs"][0]["functions"]["in_exchanged"]["inputPremises"]["objects"][0]["end"] = "9"
    path.write_text(json.dumps(forged, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n")
    bad = subprocess.run([gm, "replay", "--strict", "--evidence", evidence[1]], capture_output=True)
    path.write_text(text)
    assert bad.returncode and b"mismatch" in bad.stderr, bad
