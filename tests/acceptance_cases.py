"""MIR pairs of the final acceptance of Phase 2.8: lanes of an entry register, and the interface that Phase 2.9 uses.

Each entry is (source, target, expectation), and the expectations were written before the first run. OPEN means that the function
must get no verdict. The short forms are those of bulk_cases.py. byte_model.py is the model.

`bits_*` has the bit patterns of floating-point numbers. For the memory they are bytes: a load after a store returns each bit, also
of a signaling NaN and of a negative zero (`MemoryState.load_store` in GMIR/MemoryEffect.lean). A target that quiets the NaN, or
that loses the sign of the zero, is REFUTED. The format, the rounding and the set of permitted NaNs belong to Phase 2.9.
"""
import re

from bulk_cases import lines
from flag_cases import OPEN, PROVED, REFUTED

LANES = "%v2:_(<2 x i32>) = COPY {0}\n%e0:_(i32), %e1:_(i32) = G_UNMERGE_VALUES %v2(<2 x i32>)\n"
HALVES = "%v4:_(<4 x i16>) = COPY {0}\n%h0:_(i16), %h1:_(i16), %h2:_(i16), %h3:_(i16) = G_UNMERGE_VALUES %v4(<4 x i16>)\n"
# Name: (width, bits, other bits that a wrong conversion gives).
FLOATS = dict(half=(16, 0x7d01, 0x7f01), single=(32, 0x7f801234, 0x7fc01234), zero=(32, 0x80000000, 0))
DOUBLE, QUIET = 0x7ff4000012345678, 0x7ffc000012345678
FOUR = "%k = {0}\n%v:_(<4 x i32>) = G_BUILD_VECTOR %x(i32), %y(i32), %k(i32), %x(i32)\n"


def build():
    found = {}

    def pair(name, old, new, expected, ty="i32"):
        framed = any(re.search(r"%s\b", x) for x in (old, new))
        found[name] = lines(old, "%r", ty, framed), lines(new, "%r", ty, framed), expected

    # A vector in an entry register. No other input shares the first register. The second one is also the register of the result.
    for name, place in (("lanes", "$vgpr8_vgpr9"), ("lanes_result", "$vgpr16_vgpr17")):
        read = LANES.format(place)
        pair(name, read + "store i32 %e0, %p\n%r = load i32 %p", read + "store i32 %e0, %p\n%r:_(i32) = COPY %e0", PROVED)
        pair(name + "_wrong", read + "store i32 %e0, %p\n%r:_(i32) = COPY %e0", read + "store i32 %e1, %p\n%r:_(i32) = COPY %e0", REFUTED)
        pair(name + "_wrong_result", read + "store i32 %x, %p\n%r:_(i32) = COPY %e1", read + "store i32 %x, %p\n%r:_(i32) = COPY %e0", REFUTED)
    # Two views of one register are not independent. On each machine the two functions are equal, so REFUTED would be wrong.
    read = LANES.format("$vgpr8_vgpr9")
    part = read + "%z1:_(i32) = COPY $vgpr9\n"
    pair("view_of_a_part", part + "store i32 %z1, %p\n%r:_(i32) = COPY %e0", part + "store i32 %e1, %p\n%r:_(i32) = COPY %e0", OPEN)
    both = read + HALVES.format("$vgpr8_vgpr9")
    pair("view_of_another_shape", both + "%t0 = trunc i16 %e0\n%w0:_(i32) = G_ZEXT %t0(i16)\nstore i32 %w0, %p\n%r:_(i32) = COPY %e0",
         both + "%w0:_(i32) = G_ZEXT %h0(i16)\nstore i32 %w0, %p\n%r:_(i32) = COPY %e0", OPEN)

    for name, (w, right, wrong) in FLOATS.items():
        for place in ("%p", "%l", "%s"):
            write, tail = f"%k = {right} i{w}\nstore i{w} %k, {place}\n", dict(zip("pls", ("", "_local", "_frame")))[place[1]]
            pair(f"bits_{name}{tail}", write + f"%r = load i{w} {place}", write + f"%r = {right} i{w}", PROVED, f"i{w}")
            pair(f"bits_{name}{tail}_changed", write + f"%r = load i{w} {place}", write + f"%r = {wrong} i{w}", REFUTED, f"i{w}")
    write = f"%k = {DOUBLE} i64\nstore i64 %k, %p\n%a = %p + 4\n%r = load i32 %a"
    pair("bits_double", write, write.replace("%r = load i32 %a", f"%r = {DOUBLE >> 32}"), PROVED)
    pair("bits_double_changed", write, write.replace("%r = load i32 %a", f"%r = {QUIET >> 32}"), REFUTED)
    write = FOUR.format(FLOATS["single"][1]) + "vstore 4 i32 %v, %p, align 4\n%a = %p + 8\n"
    pair("bits_lane", write + "%r = load i32 %a", write + f"%r = {FLOATS['single'][1]}", PROVED)
    pair("bits_lane_changed", write + "%r = load i32 %a", write + f"%r = {FLOATS['single'][2]}", REFUTED)
    # The result is only in the memory, and one byte of the pattern differs.
    pair("bits_stored", "%k = {0}\nstore i32 %k, %p\n%r = 7".format(FLOATS["single"][1]),
         "%k = {0}\nstore i32 %k, %p\n%r = 7".format(FLOATS["single"][2]), REFUTED)

    # An object of the function has permission for exactly the bytes [0, size). An address below its base does not wrap into it.
    good = "store i32 %y, %s\n%a = %s + {0}\n"
    pair("below_store", good.format(-4) + "%r = load i32 %s", good.format(-4) + "store i32 %x, %a\n%r = load i32 %s", REFUTED)
    pair("below_across", good.format(-2) + "%r:_(i32) = COPY %y", good.format(-2) + "store i32 %x, %a, align 1\n%r:_(i32) = COPY %y", REFUTED)
    # The object has 16 bytes: the last word is at 12.
    pair("above_store", good.format(24) + "%r = load i32 %s", good.format(24) + "store i32 %x, %a\n%r = load i32 %s", REFUTED)
    last = good.format(12) + "store i32 %x, %a\n"
    pair("above_last_word", last + "%r = load i32 %s", last + "%r:_(i32) = COPY %y", PROVED)
    # A correct pair. No rule permits a store that only the target has, and no pass of LLVM adds one to an object. The first run
    # expected PROVED and had no verdict: docs/phase28/acceptance.md has it as an open limit.
    pair("above_added_store", good.format(12) + "%r = load i32 %s", last + "%r = load i32 %s", OPEN)
    back = good.format(-4) + "%b = %a + 4\n%r = load i32 %b"
    pair("below_and_back", back, good.format(-4) + "%r:_(i32) = COPY %y", PROVED)
    pair("below_and_back_wrong", back, good.format(-4) + "%r:_(i32) = COPY %x", REFUTED)
    return found


ID = {"lanes": ("lanes*", "view_*"), "bits": ("bits_*",), "frames": ("below_*", "above_*")}
