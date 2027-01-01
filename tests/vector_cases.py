"""MIR pairs for fixed-length integer vectors (acceptance cases 27C01 to 27C09).

The format and the four expectations are those of flag_cases.py. A pair with the
expectation SAME has one program after the import, so it needs no theorem. `rejected`
has equal functions without a claim. `choices` has the pairs with a nondeterministic
value. Their third entry is the result of the contract, which test_vector.py checks
with an enumeration of the choices. `build` contains them too.
"""
import re

import region_fixtures as fx
from flag_cases import OPEN, PROVED, REFUTED, VALID
from native_report import Limit


def lanes_of(ty):
    m = re.fullmatch(r"<(\d+) x i(\d+)>", ty)
    return (int(m[1]), int(m[2])) if m else (None, int(ty[1:]))


SAME = "NO_GMIR_CHANGE"
# Known limits (docs/supported.md, "`G_IMPLICIT_DEF`, `G_FREEZE` and `G_ANYEXT`"): correct pairs without a verdict.
LIMITS = {"c03_freeze_then_splat": Limit(PROVED, "UNSUPPORTED", "unsupported vector profile"),
          "c03_one_read_to_undefined": Limit(PROVED, "UNSUPPORTED", "requires integer LLT and modeled bank"),
          **dict.fromkeys(("c03_one_lane_is_one_read", "c03_one_read_is_one_lane", "c03_one_read_to_two_registers",
                           "c03_one_read_to_two_reads", "c03_one_read_to_two_lanes"),
                          Limit(PROVED, "UNSUPPORTED", "requires single-block effect-free SSA"))}
Q0, Q1 = "$vgpr0_vgpr1_vgpr2_vgpr3", "$vgpr4_vgpr5_vgpr6_vgpr7"
INPUTS = {"a": ("<4 x i32>", Q0), "b": ("<4 x i32>", Q1), "x": ("i32", "$vgpr8"), "y": ("i32", "$vgpr9"),
          "z": ("i32", "$vgpr10"), "w": ("i32", "$vgpr11"), "p": ("<2 x i32>", "$vgpr12_vgpr13"),
          "q": ("<2 x i32>", "$vgpr14_vgpr15"), "s": ("<3 x i32>", "$vgpr16_vgpr17_vgpr18"),
          "t": ("<3 x i32>", "$vgpr19_vgpr20_vgpr21")}
# A result register for each type. No other register overlaps it.
RESULTS = {"i32": "$vgpr24", "<4 x i32>": "$vgpr28_vgpr29_vgpr30_vgpr31", "<2 x i32>": "$vgpr32_vgpr33",
           "<2 x i16>": "$vgpr34", "<3 x i32>": "$vgpr36_vgpr37_vgpr38", "<8 x i32>":
           "$vgpr40_vgpr41_vgpr42_vgpr43_vgpr44_vgpr45_vgpr46_vgpr47"}
V4 = "%{}:_(<4 x i32>) = "
BUILD = V4.format("v") + "G_BUILD_VECTOR %x(i32), %y(i32), %z(i32), %w(i32)\n"
AND3 = "%i = G_AND %y, #3\n"


def body(code, ty="i32", used="abxyzwpqst"):
    """The inputs that the code names, the code, and one observation of %r."""
    lines = [f"%{n}:_({INPUTS[n][0]}) = COPY {INPUTS[n][1]}" for n in used if n in INPUTS]
    return fx.number([*lines, *code.strip().splitlines(), f"{RESULTS[ty]} = COPY %r({ty})",
                      f"S_ENDPGM 0, implicit {RESULTS[ty]}"])


def extract(vector, index, name="r", ty="<4 x i32>"):
    return f"%{name} = G_EXTRACT_VECTOR_ELT %{vector}({ty}), {index}"


def insert(vector, value, index, name="v"):
    return V4.format(name) + f"G_INSERT_VECTOR_ELT %{vector}, {value}(i32), {index}\n"


def shuffle(mask, name="r", first="a", second="b", ty="<4 x i32>", to=None):
    return f"%{name}:_({to or ty}) = G_SHUFFLE_VECTOR %{first}({ty}), %{second}, shufflemask({mask})"


def build():
    out = {}

    def add(name, source, target, expected, ty="i32", used="abxyzwpqst"):
        # Only inputs that a side names, so that a pair has no unused register.
        both = source + target
        used = [n for n in used if any(f"%{n}{c}" in both + " " for c in " ,()\n")]
        out[name] = body(source, ty, used), body(target, ty, used), expected

    def both(name, source, target, there, back, ty="i32"):
        add(name, source, target, there, ty)
        add(name + "_back", target, source, back, ty)
    same = "%r = G_XOR %{}, #0"

    # 27C01: construction, order, and poison in one lane only.
    both("c01_build_extract", BUILD + extract("v", "#2"), same.format("z"), PROVED, PROVED)
    add("c01_wrong_index", BUILD + extract("v", "#2"), BUILD + extract("v", "#1"), REFUTED)
    add("c01_wrong_order", BUILD + V4.format("r") + "COPY %v(<4 x i32>)",
        V4.format("r") + "G_BUILD_VECTOR %x(i32), %y(i32), %w(i32), %z(i32)", REFUTED, "<4 x i32>")
    lane = "%k = {}G_ADD %x, #1\n" + V4.format("v") + "G_BUILD_VECTOR %k(i32), %y(i32), %z(i32), %w(i32)\n"
    both("c01_poison_in_another_lane", lane.format("nuw ") + extract("v", "#2"), same.format("z"), PROVED, PROVED)
    both("c01_poison_in_this_lane", lane.format("nuw ") + extract("v", "#0"), "%r = G_ADD %x, #1", PROVED, REFUTED)
    # The complete vector shows the poison lane. A change of a defined lane is wrong next to a poison lane.
    whole = V4.format("r") + "COPY %v(<4 x i32>)"
    both("c01_joint_lanes", lane.format("nuw ") + whole, lane.format("") + whole, PROVED, REFUTED, "<4 x i32>")
    add("c01_wrong_defined_lane", "%k = G_SHL %x, #32\n" + V4.format("r") + "G_BUILD_VECTOR %k(i32), %y(i32), %z(i32), %w(i32)",
        "%k = G_SHL %x, #32\n" + V4.format("r") + "G_BUILD_VECTOR %k(i32), %y(i32), %z(i32), %z(i32)", REFUTED, "<4 x i32>")

    # 27C02: each lane keeps its low bits.
    trunc = "%v:_(<2 x i16>) = G_BUILD_VECTOR_TRUNC %x(i32), %y(i32)\n"
    element = trunc + "%e:_(i16) = G_EXTRACT_VECTOR_ELT %v(<2 x i16>), #1\n%r = {} %e(i16)"
    both("c02_low_bits", element.format("G_ZEXT"), "%r = G_AND %y, #65535", PROVED, PROVED)
    add("c02_sign", element.format("G_ZEXT"), element.format("G_SEXT"), REFUTED)
    add("c02_high_bits", element.format("G_ZEXT"), "%r = G_LSHR %y, #16", REFUTED)
    add("c02_all_bits", element.format("G_ZEXT"), same.format("y"), REFUTED)
    halves = ("%h:_(i16) = G_TRUNC %x(i32)\n%l:_(i16) = G_TRUNC %y(i32)\n"
              "%r:_(<2 x i16>) = G_BUILD_VECTOR %{}(i16), %{}(i16)")
    both("c02_is_two_truncations", trunc.replace("%v", "%r"), halves.format("h", "l"), PROVED, PROVED, "<2 x i16>")
    add("c02_exchanged", trunc.replace("%v", "%r"), halves.format("l", "h"), REFUTED, "<2 x i16>")
    # `wide - 1` differs from `wide` in the low bits, and the sum has a carry out of them.
    carry = "%m = G_ADD %x, #{}\n%r:_(<2 x i16>) = G_BUILD_VECTOR_TRUNC %m(i32), %y(i32)"
    both("c02_overflow_is_lost", carry.format(65536), trunc.replace("%v", "%r"), PROVED, PROVED, "<2 x i16>")
    high = carry.replace("G_ADD", "G_OR").format(0xffff0000)
    both("c02_high_bits_are_lost", high, trunc.replace("%v", "%r"), PROVED, PROVED, "<2 x i16>")
    add("c02_overflow_stays", carry.format(65535), trunc.replace("%v", "%r"), REFUTED, "<2 x i16>")

    # G_SPLAT_VECTOR. The correlation of a frozen splat is in `choices`.
    splat = V4.format("r") + "G_SPLAT_VECTOR %x(i32)"
    both("splat_is_build", splat, V4.format("r") + "G_BUILD_VECTOR %x(i32), %x(i32), %x(i32), %x(i32)", PROVED, PROVED, "<4 x i32>")
    both("splat", splat, BUILD + shuffle("0, 0, 0, 0", "r", "v", "v"), PROVED, PROVED, "<4 x i32>")
    both("splat_lane", splat.replace("%r", "%v") + "\n" + extract("v", "#3"), same.format("x"), PROVED, PROVED)
    add("splat_wrong", splat, V4.format("r") + "G_BUILD_VECTOR %x(i32), %x(i32), %y(i32), %x(i32)", REFUTED, "<4 x i32>")
    both("splat_trunc", "%r:_(<2 x i16>) = G_SPLAT_VECTOR %x(i32)", "%r:_(<2 x i16>) = G_BUILD_VECTOR_TRUNC %x(i32), %x(i32)",
         PROVED, PROVED, "<2 x i16>")
    both("splat_trunc_lane", "%v:_(<2 x i16>) = G_SPLAT_VECTOR %x(i32)\n%e:_(i16) = G_EXTRACT_VECTOR_ELT %v(<2 x i16>), #1\n"
         "%r = G_ZEXT %e(i16)", "%r = G_AND %x, #65535", PROVED, PROVED)

    # 27C04: the parts of a concatenation, also where the positions are not symmetric.
    part = "%r:_(<2 x i32>) = G_EXTRACT_SUBVECTOR %v(<4 x i32>), {}"
    pair = V4.format("v") + "G_CONCAT_VECTORS %{}(<2 x i32>), %{}(<2 x i32>)\n"
    copy = "%r:_(<2 x i32>) = COPY %{}(<2 x i32>)"
    # The extra addition makes a change that is not only copies.
    both("c04_second_half", pair.format("p", "q") + part.format(2), copy.format("q"), PROVED, PROVED, "<2 x i32>")
    add("c04_exchanged_halves", pair.format("p", "q") + part.format(2), copy.format("p"), REFUTED, "<2 x i32>")
    add("c04_exchanged_operands", pair.format("p", "q") + part.format(0), pair.format("q", "p") + part.format(0), REFUTED,
        "<2 x i32>")
    three = ("%v:_(<6 x i32>) = G_CONCAT_VECTORS %p(<2 x i32>), %q(<2 x i32>), %p(<2 x i32>)\n"
             "%r:_(<2 x i32>) = G_EXTRACT_SUBVECTOR %v(<6 x i32>), {}")
    both("c04_middle_of_three", three.format(2), copy.format("q"), PROVED, PROVED, "<2 x i32>")
    add("c04_middle_is_not_the_last", three.format(2), three.format(4), REFUTED, "<2 x i32>")
    odd = ("%v:_(<6 x i32>) = G_CONCAT_VECTORS %s(<3 x i32>), %t(<3 x i32>)\n"
           "%r:_(<3 x i32>) = G_EXTRACT_SUBVECTOR %v(<6 x i32>), {}")
    both("c04_three_lanes", odd.format(3), "%r:_(<3 x i32>) = COPY %t(<3 x i32>)", PROVED, PROVED, "<3 x i32>")
    add("c04_three_lanes_wrong", odd.format(3), odd.format(0), REFUTED, "<3 x i32>")

    # 27C05: write one position and read it, or another one.
    both("c05_constant_same", insert("a", "%x", "#2") + extract("v", "#2"), same.format("x"), PROVED, PROVED)
    both("c05_constant_other", insert("a", "%x", "#2") + extract("v", "#1"), extract("a", "#1"), PROVED, PROVED)
    add("c05_constant_lost", insert("a", "%x", "#2") + extract("v", "#2"), extract("a", "#2"), REFUTED)
    # The mask bounds a defined index. It cannot remove poison produced by overflow.
    indexed = AND3 + insert("a", "%x", "%i") + extract("v", "%i")
    add("c05_bounded_same", indexed, same.format("x"), PROVED)
    add("c05_bounded_same_back", same.format("x"), "%j = nuw G_ADD %y, #1\n" + indexed.replace("%y", "%j"), REFUTED)
    both("c05_bounded_same_index", AND3 + insert("a", "%x", "%i") + extract("v", "%i"),
         AND3 + "%n = G_XOR %i, %i\n%r = G_XOR %x, %n", PROVED, PROVED)
    other = "%j = G_XOR %i, #1\n"
    both("c05_bounded_other", AND3 + other + insert("a", "%x", "%i") + extract("v", "%j"),
         AND3 + other + extract("a", "%j"), PROVED, PROVED)
    add("c05_bounded_lost", AND3 + insert("a", "%x", "%i") + extract("v", "%i"), AND3 + extract("a", "%i"), REFUTED)
    add("c05_bounded_wrong_position", AND3 + insert("a", "%x", "%i") + extract("v", "%i"),
        AND3 + other + insert("a", "%x", "%j") + extract("v", "%i"), REFUTED)
    # Without the bound the old side can be poison. So one direction stays correct and the other does not.
    both("c05_unbounded_same", insert("a", "%x", "%y") + extract("v", "%y"), same.format("x"), PROVED, REFUTED)
    # The bound comes from a comparison that dominates the access.
    out["c05_guarded_same"] = *(guarded(code) for code in (
        insert("a", "%x", "%y") + extract("v", "%y", "g"), "%g = G_XOR %x, #0")), PROVED
    # This direction needs that the index of the branch is no poison and less than 4. The access has its own comparisons and
    # equal lanes, so instructions of the context have several partners or none (`absorb` in region_facts.py).
    out["c05_guarded_same_back"] = *reversed(out["c05_guarded_same"][:2]), PROVED

    # 27C06: the first and the last position, the element count, a larger index and poison.
    for k, last in ((0, "x"), (3, "w")):
        both(f"c06_index_{k}", BUILD + extract("v", f"#{k}"), same.format(last), PROVED, PROVED)
    for name, k in (("count", 4), ("next", 5), ("large", 1 << 20), ("minus_one", -1)):
        both(f"c06_index_{name}_is_poison", extract("a", f"#{k}"), "%c = G_ADD %x, #7\n%r = G_XOR %c, #1", PROVED, REFUTED)
        both(f"c06_index_{name}_wraps", extract("a", f"#{k}"), extract("a", f"#{k % 4}"), PROVED, REFUTED)
    both("c06_insert_outside", insert("a", "%x", "#4") + extract("v", "#1"), extract("a", "#1"), PROVED, REFUTED)
    both("c06_register_wraps", extract("a", "%y"), AND3 + extract("a", "%i"), PROVED, REFUTED)
    both("c06_insert_register_outside", insert("a", "%x", "%y") + whole, AND3 + insert("a", "%x", "%i") + whole, PROVED, REFUTED,
         "<4 x i32>")
    clamp = "%c:_(i1) = G_ICMP intpred(ult), %y(i32), #4\n%e = G_EXTRACT_VECTOR_ELT %a(<4 x i32>), %y\n%r = G_SELECT %c(i1), %e, #0"
    both("c06_outside_is_zero", extract("a", "%y"), clamp, PROVED, REFUTED)
    index = "%i = {}G_ADD %y, #1\n%j = G_AND %i, #3\n"
    both("c06_poison_index", index.format("nuw ") + extract("a", "%j"), index.format("") + extract("a", "%j"), PROVED, REFUTED)
    both("c06_poison_insert_index", index.format("nuw ") + insert("a", "%x", "%j") + whole,
         index.format("") + insert("a", "%x", "%j") + whole, PROVED, REFUTED, "<4 x i32>")
    # The low bits of a register as the index.
    short = "%l:_(i16) = G_TRUNC %y(i32)\n%h = G_ZEXT %l(i16)\n"
    both("c06_short_index", short + extract("a", "%h"), "%i = G_AND %y, #65535\n" + extract("a", "%i"), PROVED, PROVED)

    # 27C07: a part of a vector.
    put = V4.format("v") + "G_INSERT_SUBVECTOR %a, %p(<2 x i32>), {}\n"
    both("c07_replaced", put.format(2) + part.format(2), copy.format("p"), PROVED, PROVED, "<2 x i32>")
    both("c07_outside", put.format(2) + part.format(0), "%v:_(<4 x i32>) = COPY %a(<4 x i32>)\n" + part.format(0),
         PROVED, PROVED, "<2 x i32>")
    both("c07_first", put.format(0) + part.format(0), copy.format("p"), PROVED, PROVED, "<2 x i32>")
    add("c07_wrong_offset", put.format(2) + whole, put.format(0) + whole, REFUTED, "<4 x i32>")
    add("c07_wrong_read", put.format(2) + part.format(2), put.format(2) + part.format(0), REFUTED, "<2 x i32>")

    # 27C08: shuffles.
    lanes = "".join(f"%e{k} = G_EXTRACT_VECTOR_ELT %{v}(<4 x i32>), #{i}\n" for k, (v, i) in
                    enumerate((("a", 0), ("b", 1), ("a", 2), ("b", 3))))
    blend = lanes + V4.format("r") + "G_BUILD_VECTOR %e0(i32), %e1(i32), %e2(i32), %e3(i32)"
    mix = shuffle("0, 5, 2, 7")
    both("c08_two_inputs", mix, blend, PROVED, PROVED, "<4 x i32>")
    add("c08_changed_index", mix, shuffle("0, 4, 2, 7"), REFUTED, "<4 x i32>")
    turn = shuffle("2, 0, 3, 1", "v") + "\n"
    both("c08_inverse", turn + shuffle("1, 3, 0, 2", "r", "v"), V4.format("r") + "COPY %a(<4 x i32>)", PROVED, PROVED, "<4 x i32>")
    add("c08_wrong_inverse", turn + shuffle("1, 3, 0, 2", "r", "v"), turn + shuffle("1, 3, 2, 0", "r", "v"), REFUTED, "<4 x i32>")
    both("c08_identity", shuffle("0, 1, 2, 3"), V4.format("r") + "COPY %a(<4 x i32>)", PROVED, PROVED, "<4 x i32>")
    both("c08_one_input", shuffle("4, 5, 6, 7"), V4.format("r") + "COPY %b(<4 x i32>)", PROVED, PROVED, "<4 x i32>")
    first = extract("a", "#0", "e") + "\n"
    both("c08_repeated", shuffle("0, 0, 0, 0"), first + V4.format("r") + "G_SPLAT_VECTOR %e(i32)", PROVED, PROVED, "<4 x i32>")
    add("c08_repeated_wrong", shuffle("0, 0, 0, 0"), shuffle("0, 0, 1, 0"), REFUTED, "<4 x i32>")
    longer, wide = shuffle("0, 1, 2, 3, 4, 5, 6, 7", to="<8 x i32>"), "%{}:_(<8 x i32>) = G_CONCAT_VECTORS %{}(<4 x i32>), %{}(<4 x i32>)"
    both("c08_longer_is_concat", longer, wide.format("r", "a", "b"), PROVED, PROVED, "<8 x i32>")
    both("c08_longer", longer, wide.format("v", "b", "a") + "\n" +
         shuffle("4, 5, 6, 7, 0, 1, 2, 3", "r", "v", "v", "<8 x i32>"), PROVED, PROVED, "<8 x i32>")
    add("c08_longer_wrong", longer, wide.format("v", "b", "a") + "\n" +
        shuffle("4, 5, 6, 7, 0, 1, 2, 2", "r", "v", "v", "<8 x i32>"), REFUTED, "<8 x i32>")
    both("c08_shorter", shuffle("1, 6", to="<2 x i32>"), extract("a", "#1", "e") + "\n" + extract("b", "#2", "f") +
         "\n%r:_(<2 x i32>) = G_BUILD_VECTOR %e(i32), %f(i32)", PROVED, PROVED, "<2 x i32>")
    # Lane 0 of the operand can be poison. The mask does not select it.
    unread = lane.format("nuw ") + shuffle("1, 1, 2, 3", "r", "v")
    both("c08_poison_not_selected", unread, V4.format("r") + "G_BUILD_VECTOR %y(i32), %y(i32), %z(i32), %w(i32)", PROVED, PROVED,
         "<4 x i32>")

    # 27C09: an undef mask element gives poison. It is not zero, and it says nothing about the other lanes.
    hole = shuffle("0, undef, 2, 7")
    both("c09_undef_lane", hole, mix, PROVED, REFUTED, "<4 x i32>")
    both("c09_undef_is_not_zero", hole, first + extract("a", "#2", "f") + "\n" + extract("b", "#3", "g") + "\n" +
         V4.format("r") + "G_BUILD_VECTOR %e(i32), #0(i32), %f(i32), %g(i32)", PROVED, REFUTED, "<4 x i32>")
    add("c09_next_lane_wrong", hole, shuffle("0, undef, 3, 7"), REFUTED, "<4 x i32>")
    both("c09_minus_one", hole, shuffle("0, -1, 2, 7"), SAME, SAME, "<4 x i32>")

    # A vector in a PHI.
    for name, new, expected in (("same", "a, b", PROVED), ("exchanged", "b, a", REFUTED)):
        out["phi_" + name] = merge("a", "b", False), merge(*new.split(", "), True), expected
    for name, (source, target, good) in choices().items():
        assert name not in LIMITS or good
        out[name] = source, target, OPEN if name in LIMITS else PROVED if good else REFUTED
    return out


def guarded(code):
    lines = [f"%{n}:_({INPUTS[n][0]}) = COPY {INPUTS[n][1]}" for n in "axy"]
    return fx.number(["bb.0:", *lines, "%z = G_CONSTANT i32 0", "%n = G_CONSTANT i32 4",
                      "%c:_(i1) = G_ICMP intpred(ult), %y(i32), %n", "G_BRCOND %c(i1), %bb.1", "G_BR %bb.2",
                      "bb.1:", *code.splitlines(), "G_BR %bb.2",
                      "bb.2:", "%r = G_PHI %z(i32), %bb.0, %g(i32), %bb.1", "$vgpr24 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr24"])


def merge(first, second, shuffled):
    """A diamond whose arms give a vector PHI one of two vectors. One side moves the lanes twice."""
    lines = [f"%{n}:_({INPUTS[n][0]}) = COPY {INPUTS[n][1]}" for n in "abxy"]
    turn = [V4.format("m") + f"G_SHUFFLE_VECTOR %{first}(<4 x i32>), %{first}, shufflemask(3, 2, 1, 0)",
            V4.format("n") + "G_SHUFFLE_VECTOR %m(<4 x i32>), %m, shufflemask(3, 2, 1, 0)"]
    return fx.number(["bb.0:", *lines, "%c:_(i1) = G_ICMP intpred(ult), %x(i32), %y", "G_BRCOND %c(i1), %bb.2", "G_BR %bb.1",
                      "bb.1:", *(turn if shuffled else [V4.format("n") + f"COPY %{first}(<4 x i32>)"]), "G_BR %bb.3",
                      "bb.2:", V4.format("o") + f"COPY %{second}(<4 x i32>)", "G_BR %bb.3",
                      "bb.3:", V4.format("f") + "G_PHI %n(<4 x i32>), %bb.1, %o(<4 x i32>), %bb.2",
                      "%e = G_EXTRACT_VECTOR_ELT %f(<4 x i32>), %y", "%r = G_XOR %e, %x",
                      "$vgpr24 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr24"])


def overlap(index):
    """One register as a vector and as a part. The lanes would have two names, so there is no claim."""
    return fx.number([f"%a:_(<4 x i32>) = COPY {Q0}", "%b:_(<2 x i64>) = COPY " + Q0,
                      "%e:_(i64) = G_EXTRACT_VECTOR_ELT %b(<2 x i64>), " + index, "%f = G_TRUNC %e(i64)",
                      "%g = G_EXTRACT_VECTOR_ELT %a(<4 x i32>), #0", "%r = G_XOR %f, %g",
                      "$vgpr24 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr24"])


def choices():
    """Pairs with nondeterministic lanes (27C03), at widths that a test can enumerate: `x` has the low 2 bits of the input."""
    pair, one = "%r:_(<2 x i2>) = G_BUILD_VECTOR {}\n", "%f:_(i2) = G_FREEZE %x\n"
    shared = one + pair.format("%f(i2), %f(i2)")
    splat = one + "%r:_(<2 x i2>) = G_SPLAT_VECTOR %f(i2)\n"
    apart = one + "%g:_(i2) = G_FREEZE %x\n" + pair.format("%f(i2), %g(i2)")
    vector = pair.format("%x(i2), %x(i2)").replace("%r", "%v") + "%r:_(<2 x i2>) = G_FREEZE %v\n"
    undefined = "%r:_(<2 x i2>) = G_IMPLICIT_DEF\n"
    lane = undefined.replace("%r", "%v") + "%z:_(i32) = G_CONSTANT i32 1\n%f:_(i2) = G_EXTRACT_VECTOR_ELT %v(<2 x i2>), %z(i32)\n"
    zero = "%f:_(i2) = G_CONSTANT i2 0\n"
    # An IMPLICIT_DEF register: each operand that reads it has its own value, also two operands of one instruction.
    each = "%u:vgpr_32(i2) = IMPLICIT_DEF\n"
    once, registers = each + pair.format("%u(i2), %u(i2)"), each + "%q:vgpr_32(i2) = IMPLICIT_DEF\n" + pair.format("%u(i2), %q(i2)")
    mix = "%r:_(<2 x i2>) = G_SHUFFLE_VECTOR %{}(<2 x i2>), %{}, shufflemask({})\n"
    reads = each + "".join(pair.format("%u(i2), %x(i2)").replace("%r", v) for v in ("%v", "%w")) + mix.format("v", "w", "0, 2")
    lanes = "%u:_(<2 x i2>) = IMPLICIT_DEF\n" + mix
    rows = dict(
        c03_freeze_then_splat=(shared, splat, True), c03_splat_to_vector_freeze=(splat, vector, False),
        c03_vector_freeze_to_splat=(vector, splat, True), c03_splat_to_two_freezes=(splat, apart, False),
        c03_two_freezes_to_splat=(apart, splat, True), c03_two_freezes_are_a_vector_freeze=(apart, vector, True),
        c03_vector_freeze_is_two_freezes=(vector, apart, True), c03_undefined_to_splat=(undefined, splat, True),
        c03_splat_to_undefined=(splat, undefined, False),
        c03_undefined_to_one_read=(undefined, once, True), c03_one_read_to_undefined=(once, undefined, True),
        c03_two_registers_to_one_read=(registers, once, True), c03_one_read_to_two_registers=(once, registers, True),
        c03_two_reads_to_one_read=(reads, once, True), c03_one_read_to_two_reads=(once, reads, True),
        c03_one_read_to_splat=(once, splat, True), c03_splat_to_one_read=(splat, once, False),
        c03_one_lane_is_one_read=(lanes.format("u", "u", "0, 2"), once, True),
        c03_one_read_is_one_lane=(once, lanes.format("u", "u", "0, 2"), True),
        c03_two_lanes_to_one_read=(lanes.format("u", "u", "0, 3"), once, True),
        c03_one_read_to_two_lanes=(once, lanes.format("u", "u", "0, 3"), True),
        c03_undefined_lane=(lane + pair.format("%f(i2), %x(i2)"), zero + pair.format("%f(i2), %x(i2)"), True),
        c03_undefined_lane_back=(zero + pair.format("%f(i2), %x(i2)"), lane + pair.format("%f(i2), %x(i2)"), False))
    def body(name, code):
        before = ["%n = COPY $vgpr0"]
        if name in ("c03_splat_to_two_freezes", "c03_splat_to_vector_freeze"):
            before += ["%p = G_SHL %n, #32", "%x:_(i2) = G_TRUNC %p(i32)"]
        else:
            before.append("%x:_(i2) = G_TRUNC %n(i32)")
        return fx.number(["bb.0:", *before, *code.strip().splitlines(), "S_ENDPGM 0, implicit %r(<2 x i2>)"])
    return {n: (*(body(n, code) for code in pair), good)
            for n, (*pair, good) in rows.items()}


def rejected():
    """Functions that name one register in two ways, and an index of 64 bits, which the verifier rejects."""
    def one(*lines):
        return fx.number([*lines, "$vgpr9 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr9"])
    lanes = one("%p:_(<2 x i32>) = COPY $vgpr0_vgpr1", "%q:_(<2 x i32>) = G_SHUFFLE_VECTOR %p, %p, shufflemask(1, 0)",
                "%r = G_EXTRACT_VECTOR_ELT %q(<2 x i32>), #0")
    parts = one("%a = COPY $vgpr0", "%b = COPY $vgpr1", "%r = G_XOR %b, #0")
    whole = one("%w:_(i64) = COPY $vgpr0_vgpr1", "%h:_(i64) = G_LSHR %w, #32", "%r = G_TRUNC %h(i64)")
    wide = one("%p:_(<2 x i32>) = COPY $vgpr0_vgpr1", "%l:_(i64) = G_CONSTANT i64 1", "%r = G_EXTRACT_VECTOR_ELT %p(<2 x i32>), %l(i64)")
    return dict(lanes_parts=(lanes, parts, True), parts_lanes=(parts, lanes, True), lanes_whole=(lanes, whole, True),
                whole_parts=(whole, parts, True), wide_index_lanes=(wide, lanes, True),
                overlap=(overlap("#1"), overlap("#0"), False))


__all__ = ["OPEN", "PROVED", "REFUTED", "SAME", "VALID", "build", "choices", "rejected"]
