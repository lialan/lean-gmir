"""MIR pairs for lane-wise operations, reductions and bit conversions (acceptance cases 27C10 to 27C16).

The format and the expectations are those of vector_cases.py. OPEN is a wrong pair without a decided
counterexample: only a poison lane next to a defined one shows the difference, and LLVM does not say how far it spreads
(`AMB.BITCAST_PARTIAL_POISON`). `unspecified` has the pairs with a
nondeterministic value, and `build` contains them. `unmodeled` has the pairs with another gap, and `unstable` has
the right pairs whose meaning depends on the LLVM revision. The function pipeline must give these two no verdict.
"""
import region_fixtures as fx
from flag_cases import OPEN, PROVED, REFUTED, VALID

SAME = "NO_GMIR_CHANGE"
INPUTS = {"a": ("<4 x i32>", "$vgpr0_vgpr1_vgpr2_vgpr3"), "b": ("<4 x i32>", "$vgpr4_vgpr5_vgpr6_vgpr7"),
          "c": ("<4 x i8>", "$vgpr8"), "d": ("<4 x i8>", "$vgpr9"), "e": ("<2 x i16>", "$vgpr10"), "f": ("<2 x i16>", "$vgpr11"),
          "x": ("i32", "$vgpr12"), "y": ("i32", "$vgpr13"), "p": ("<2 x i32>", "$vgpr14_vgpr15"),
          "q": ("<2 x i32>", "$vgpr16_vgpr17"), "s": ("<3 x i32>", "$vgpr18_vgpr19_vgpr20"), "l": ("i64", "$vgpr22_vgpr23"),
          "four": ("<4 x i16>", "$vgpr42_vgpr43")}
# A result register for each type. No other register overlaps it.
RESULTS = {"i32": "$vgpr24", "<4 x i32>": "$vgpr28_vgpr29_vgpr30_vgpr31", "<2 x i32>": "$vgpr32_vgpr33", "<2 x i16>": "$vgpr34",
           "<4 x i8>": "$vgpr35", "<3 x i32>": "$vgpr36_vgpr37_vgpr38", "i64": "$vgpr40_vgpr41"}
W4, W3, W2, B4, H2 = "<4 x i32>", "<3 x i32>", "<2 x i32>", "<4 x i8>", "<2 x i16>"
REDUCTIONS = ("ADD", "MUL", "AND", "OR", "XOR", "SMAX", "SMIN", "UMAX", "UMIN")


def body(code, ty, used):
    lines = [f"%{n}:_({INPUTS[n][0]}) = COPY {INPUTS[n][1]}" for n in used]
    return fx.number([*lines, *code.strip().splitlines(), f"{RESULTS[ty]} = COPY %r({ty})",
                      f"S_ENDPGM 0, implicit {RESULTS[ty]}"])


def op(name, text, ty="i32"):
    return f"%{name}:_({ty}) = {text}\n"


def vector(name, values, w=32):
    """A vector of constants."""
    lanes = "".join(op(f"{name}_{k}", f"G_CONSTANT i{w} {x}", f"i{w}") for k, x in enumerate(values))
    return lanes + op(name, "G_BUILD_VECTOR " + ", ".join(f"%{name}_{k}(i{w})" for k in range(len(values))),
                      f"<{len(values)} x i{w}>")


def lanes(name, source, n, ty="i32"):
    return "".join(op(f"{name}{k}", f"G_EXTRACT_VECTOR_ELT %{source}(<{n} x {ty}>), #{k}", ty) for k in range(n))


def join(*names, ty="i32", name="r"):
    return op(name, "G_BUILD_VECTOR " + ", ".join(f"%{x}({ty})" for x in names), f"<{len(names)} x {ty}>")


def pick(source, k, ty=W4, name="r"):
    return op(name, f"G_EXTRACT_VECTOR_ELT %{source}({ty}), #{k}")


def wide(text, name="r"):
    """The i8 or i16 result of the code, as an i32."""
    return text + op(name, "G_ZEXT %n(i8)")


def build():
    out = {}

    def add(name, source, target, expected, ty="i32"):
        both = source + target
        used = [n for n in INPUTS if any(f"%{n}{c}" in both for c in " ,()\n")]
        out[name] = body(source, ty, used), body(target, ty, used), expected

    def both(name, source, target, there, back, ty="i32"):
        add(name, source, target, there, ty)
        add(name + "_back", target, source, back, ty)
    arithmetic(add, both)
    selection(add, both)
    shifts(add, both)
    divisions(add, both)
    reductions(add, both)
    casts(add, both)
    two_results(add, both)
    each_lane(add)
    for name in unstable():
        del out[name]
    out.update(unspecified())
    return out


def arithmetic(add, both):
    # 27C10: each lane alone. A carry of a packed addition reaches the next lane.
    split = lanes("g", "a", 4) + lanes("h", "b", 4)
    for name in ("ADD", "MUL", "SMAX", "SADDSAT"):
        scalar = "".join(op(f"m{k}", f"G_{name} %g{k}, %h{k}") for k in range(4)) + join("m0", "m1", "m2", "m3")
        both(f"c10_{name.lower()}", op("r", f"G_{name} %a, %b", W4), split + scalar, PROVED, PROVED, W4)
    mixed = "".join(op(f"m{k}", f"G_ADD %g{k}, %h{k ^ (k > 1)}") for k in range(4)) + join("m0", "m1", "m2", "m3")
    add("c10_add_wrong_lane", op("r", "G_ADD %a, %b", W4), split + mixed, REFUTED, W4)
    for ty, x, y in ((H2, "e", "f"), (B4, "c", "d")):
        # Entry-v2 requires all physical inputs defined. Packing cannot spread poison here.
        for name, there, back in (("ADD", REFUTED, REFUTED), ("XOR", PROVED, PROVED)):
            packed = (op("i", f"G_BITCAST %{x}({ty})") + op("j", f"G_BITCAST %{y}({ty})") + op("k", f"G_{name} %i, %j") +
                      op("r", "G_BITCAST %k(i32)", ty))
            both(f"c10_packed_{name.lower()}_{ty[5:-1]}", op("r", f"G_{name} %{x}, %{y}", ty), packed, there, back, ty)
    # The example of the assignment: [255, 0] + [1, 0]. The packed sum is [0, 1].
    given = vector("v", (255, 0), 8) + vector("u", (1, 0), 8) + op("w", "G_ADD %v, %u", "<2 x i8>")
    for k, value in ((0, 0), (1, 0)):
        lane = given + op("n", f"G_EXTRACT_VECTOR_ELT %w(<2 x i8>), #{k}", "i8") + op("z", "G_ZEXT %n(i8)") + op("r", "G_ADD %z, %x")
        both(f"c10_example_{k}", lane, op("r", f"G_ADD %x, #{value}"), PROVED, PROVED)
        add(f"c10_example_{k}_wrong", lane, op("r", "G_ADD %x, #1"), REFUTED)

    # 27C11: the flag makes one lane poison.
    ones = vector("o", (1, 1, 1, 1))
    first = op("m", "G_AND %y, #255") + op("v", "G_BUILD_VECTOR %x(i32), %m(i32), %y(i32), %x(i32)", W4) + ones
    flagged, plain = (first + op("w", f"{flag}G_ADD %v, %o", W4) for flag in ("nuw ", ""))
    whole = op("r", "COPY %w(<4 x i32>)", W4)
    # The mask bounds this particular lane even if the addition overflows in its neighbors.
    both("c11_other_lane", flagged + pick("w", 1), plain + pick("w", 1), PROVED, PROVED)
    both("c11_overflow_lane", flagged + pick("w", 0), plain + pick("w", 0), PROVED, REFUTED)
    both("c11_all_lanes", flagged + whole, plain + whole, PROVED, REFUTED, W4)
    # Lane 0 is poison for each input. A wrong lane 2 stays wrong.
    dead = op("z", "G_SHL %x, #32")
    good, wrong = (dead + op("v", f"G_BUILD_VECTOR %z(i32), %x(i32), %{k}(i32), %y(i32)", W4) + op("r", "G_XOR %v, %b", W4)
                   for k in "xy")
    add("c11_wrong_defined_lane", good, wrong, REFUTED, W4)
    both("c11_disjoint", op("r", "disjoint G_OR %a, %b", W4), op("r", "G_ADD %a, %b", W4), PROVED, REFUTED, W4)


def selection(add, both):
    # 27C12: one condition for each lane, or one for the vector.
    less = "G_ICMP intpred({}), %{}({}), %{}"
    for pred, name in (("ult", "UMIN"), ("slt", "SMIN"), ("ugt", "UMAX"), ("sgt", "SMAX")):
        code = op("t", less.format(pred, "p", W2, "q"), "<2 x i1>") + op("r", "G_SELECT %t(<2 x i1>), %p, %q", W2)
        both(f"c12_{pred}", code, op("r", f"G_{name} %p, %q", W2), PROVED, PROVED, W2)
    code = "".join(op(n, less.format(pred, "p", W2, "q"), "<2 x i1>") for n, pred in (("t", "ult"), ("u", "slt")))
    add("c12_signed_unsigned", code + op("r", "G_SELECT %t(<2 x i1>), %p, %q", W2),
        code + op("r", "G_SELECT %u(<2 x i1>), %p, %q", W2), REFUTED, W2)
    one = op("t", "G_ICMP intpred(ult), %x(i32), %y", "i1")
    every = one + op("u", "G_BUILD_VECTOR %t(i1), %t(i1)", "<2 x i1>")
    whole = one + op("r", "G_SELECT %t(i1), %p, %q", W2)
    both("c12_whole", whole, every + op("r", "G_SELECT %u(<2 x i1>), %p, %q", W2), PROVED, PROVED, W2)
    other = one + op("n", "G_ICMP intpred(ult), %y(i32), %x", "i1") + op("u", "G_BUILD_VECTOR %t(i1), %n(i1)", "<2 x i1>")
    add("c12_not_whole", whole, other + op("r", "G_SELECT %u(<2 x i1>), %p, %q", W2), REFUTED, W2)
    narrow = op("t", less.format("{}", "c", B4, "d"), "<4 x i1>") + op("r", "G_SELECT %t(<4 x i1>), %a, %b", W4)
    add("c12_widths", narrow.format("ult"), narrow.format("ule"), REFUTED, W4)
    # select([true, false], [x, poison], [poison, y]) is [x, y].
    masked = (op("z", "G_SHL %x, #32") + vector("m", (1, 0), 1) + op("v", "G_BUILD_VECTOR %x(i32), %z(i32)", W2) +
              op("u", "G_BUILD_VECTOR %z(i32), %y(i32)", W2))
    both("c12_poison_masked", masked + op("r", "G_SELECT %m(<2 x i1>), %v, %u", W2), join("x", "y"), PROVED, PROVED, W2)
    both("c12_poison_chosen", masked + op("r", "G_SELECT %m(<2 x i1>), %u, %v", W2), join("x", "y"), PROVED, REFUTED, W2)


def shifts(add, both):
    # 27C13: the amounts 0, 7, 8 and 9 for an i8 lane. The last two are too large.
    amounts = vector("m", (0, 7, 8, 9), 8)
    split = lanes("g", "c", 4, "i8")
    for name in ("SHL", "LSHR", "ASHR"):
        shifted = amounts + op("v", f"G_{name} %c, %m(<4 x i8>)", B4)
        seven = op("k", "G_CONSTANT i8 7", "i8")
        for k, scalar in ((0, op("n", "COPY %g0(i8)", "i8")), (1, seven + op("n", f"G_{name} %g1, %k(i8)", "i8"))):
            lane = shifted + op("n", f"G_EXTRACT_VECTOR_ELT %v(<4 x i8>), #{k}", "i8")
            both(f"c13_{name.lower()}_lane_{k}", wide(lane), wide(split + scalar), PROVED, PROVED)
        full = shifted + op("r", "COPY %v(<4 x i8>)", B4)
        zero = split + seven + op("w", f"G_{name} %g1, %k(i8)", "i8") + op("z", "G_CONSTANT i8 0", "i8")
        both(f"c13_{name.lower()}_all_lanes", full, zero + join("g0", "w", "z", "z", ty="i8"), PROVED, REFUTED, B4)
    one_too_large(add, both)
    three = vector("m", (3, 3))
    logical, signed = (three + op("r", f"G_{name} %p, %m(<2 x i32>)", W2) for name in ("LSHR", "ASHR"))
    add("c13_logical_arithmetic", logical, signed, REFUTED, W2)
    low = vector("n", (0x7fffffff, 0x7fffffff)) + op("v", "G_AND %p, %n", W2)
    both("c13_same_sign", *(three + low + op("r", f"G_{name} %v, %m(<2 x i32>)", W2) for name in ("LSHR", "ASHR")), PROVED, PROVED, W2)
    # The mask clears the sign of lane 0 only. So the two shifts agree in lane 0 only.
    half = vector("n", (0x7fffffff, 0xffffffff)) + op("v", "G_AND %p, %n", W2)
    lane = [three + half + op("w", f"G_{name} %v, %m(<2 x i32>)", W2) for name in ("LSHR", "ASHR")]
    both("c13_known_bits_lane_0", *(x + pick("w", 0, W2) for x in lane), PROVED, PROVED)
    add("c13_known_bits_lane_1", *(x + pick("w", 1, W2) for x in lane), REFUTED)
    add("c13_known_bits_all", *(x + op("r", "COPY %w(<2 x i32>)", W2) for x in lane), REFUTED, W2)
    # The first mask is stronger than the second one in lane 0 only.
    masks = vector("n", (255, 0xffffffff)) + op("v", "G_AND %p, %n", W2)
    again = masks + vector("o", (255, 255)) + op("w", "G_AND %v, %o", W2)
    both("c13_mask_lane_0", again + pick("w", 0, W2), masks + pick("v", 0, W2), PROVED, PROVED)
    add("c13_mask_lane_1", again + pick("w", 1, W2), masks + pick("v", 1, W2), REFUTED)
    # Extension and truncation.
    for name in ("ZEXT", "SEXT"):
        there = op("v", f"G_{name} %e(<2 x i16>)", W2) + op("r", "G_TRUNC %v(<2 x i32>)", H2)
        both(f"c13_{name.lower()}_trunc", there, op("r", "COPY %e(<2 x i16>)", H2), PROVED, PROVED, H2)
    narrow = op("v", "G_TRUNC %p(<2 x i32>)", H2)
    both("c13_trunc_sext", narrow + op("r", "G_SEXT %v(<2 x i16>)", W2), op("r", "G_SEXT_INREG %p, 16", W2), PROVED, PROVED, W2)
    add("c13_trunc_zext", narrow + op("r", "G_SEXT %v(<2 x i16>)", W2), narrow + op("r", "G_ZEXT %v(<2 x i16>)", W2), REFUTED, W2)


def one_too_large(add, both):
    """27C13: the amounts 0, 7, 8 and 1 for an i8 lane. Only lane 2 is poison. The other lanes keep their value, alone and in the vector."""
    amounts = vector("m", (0, 7, 8, 1), 8)
    split = lanes("g", "c", 4, "i8")
    count = "".join(op(f"k{x}", f"G_CONSTANT i8 {x}", "i8") for x in (0, 1, 7))
    for name in ("SHL", "LSHR", "ASHR"):
        key = f"c13_{name.lower()}_one_bad"
        shifted = amounts + op("v", f"G_{name} %c, %m(<4 x i8>)", B4)
        scalars = split + count + op("w1", f"G_{name} %g1, %k7(i8)", "i8") + op("w3", f"G_{name} %g3, %k1(i8)", "i8")
        for k, other in ((1, 3), (3, 1)):
            lane = shifted + op("n", f"G_EXTRACT_VECTOR_ELT %v(<4 x i8>), #{k}", "i8")
            both(f"{key}_lane_{k}", wide(lane), wide(scalars + op("n", f"COPY %w{k}(i8)", "i8")), PROVED, PROVED)
            add(f"{key}_lane_{k}_wrong", wide(lane), wide(scalars + op("n", f"COPY %w{other}(i8)", "i8")), REFUTED)
        full = shifted + op("r", "COPY %v(<4 x i8>)", B4)
        both(f"{key}_all_lanes", full, scalars + join("g0", "w1", "k0", "w3", ty="i8"), PROVED, REFUTED, B4)
        # The poison of lane 2 does not hide the wrong amount of lane 3.
        add(f"{key}_all_lanes_wrong", full, scalars + join("g0", "w1", "k0", "g3", ty="i8"), REFUTED, B4)


def divisions(add, both):
    """A divisor of zero in one lane is undefined behavior of the complete operation."""
    four, two = vector("m", (4, 4)), vector("m", (2, 2))
    both("division_by_constant", four + op("r", "G_UDIV %p, %m", W2), two + op("r", "G_LSHR %p, %m(<2 x i32>)", W2), PROVED, PROVED, W2)
    quotient = op("v", "G_UDIV %p, %q", W2) + pick("v", 0, W2)
    single = pick("p", 0, W2, "g") + pick("q", 0, W2, "h") + op("r", "G_UDIV %g, %h")
    both("division_other_lane", quotient, single, PROVED, REFUTED)


def reductions(add, both):
    # 27C14: the nine reductions, a wrong lane, and shapes with three lanes.
    for name in REDUCTIONS:
        key, reduce = name.lower(), f"G_VECREDUCE_{name} "
        chain = lanes("g", "a", 4) + op("m", f"G_{name} %g0, %g1") + op("n", f"G_{name} %m, %g2") + op("r", f"G_{name} %n, %g3")
        both(f"c14_{key}", op("r", reduce + "%a(<4 x i32>)"), chain, PROVED, PROVED)
        three = lanes("g", "s", 3) + op("m", f"G_{name} %g0, %g1") + op("r", f"G_{name} %m, %g2")
        both(f"c14_{key}_three", op("r", reduce + "%s(<3 x i32>)"), three, PROVED, PROVED)
        omitted = lanes("g", "a", 4) + op("m", f"G_{name} %g0, %g1") + op("r", f"G_{name} %m, %g3")
        add(f"c14_{key}_omitted", op("r", reduce + "%a(<4 x i32>)"), omitted, REFUTED)
        # One poison lane is enough, also next to a lane that decides the value of AND, OR and MUL.
        dead = op("z", "G_SHL %x, #32") + op("v", "G_BUILD_VECTOR %y(i32), %z(i32)", W2) + op("r", reduce + "%v(<2 x i32>)")
        both(f"c14_{key}_poison", dead, op("r", "G_XOR %y, #5"), PROVED, REFUTED)
    # The order of the lanes does not matter.
    for name in ("ADD", "AND", "SMAX", "UMIN"):
        turned = op("v", "G_SHUFFLE_VECTOR %a(<4 x i32>), %a, shufflemask(2, 3, 1, 0)", W4)
        reduce = f"G_VECREDUCE_{name} "
        both(f"c14_{name.lower()}_order", op("r", reduce + "%a(<4 x i32>)"), turned + op("r", reduce + "%v(<4 x i32>)"), PROVED, PROVED)
    # The values of the assignment. The third entry is the value without the lane that the last entry omits.
    rows = [("add", (1, 2, 3, 4), 10, 0), ("mul", (1, 2, 3, 4), 24, 1), ("and", (1, 2, 3, 4), 0, None), ("or", (1, 2, 3, 4), 7, 3),
            ("xor", (1, 2, 3, 4), 4, 0), ("smin", (255, 0, 1, 128), 128, 3), ("smax", (255, 0, 1, 128), 1, 2),
            ("umin", (255, 0, 1, 128), 0, 1), ("umax", (255, 0, 1, 128), 255, 0), ("and", (255, 255, 254, 255), 254, 2),
            ("or", (0, 0, 8, 0), 8, 2), ("add", (255, 1, 0, 3), 3, 3), ("mul", (16, 16, 1, 1), 0, 0)]
    for k, (name, values, result, lane) in enumerate(rows):
        reduce = f"G_VECREDUCE_{name.upper()} "

        def value(row):
            return vector("v", row, 8) + op("n", reduce + f"%v(<{len(row)} x i8>)", "i8") + op("z", "G_ZEXT %n(i8)") + op("r", "G_ADD %z, %x")
        both(f"c14_example_{k}_{name}", value(values), op("r", f"G_ADD %x, #{result}"), PROVED, PROVED)
        if lane is not None:
            add(f"c14_example_{k}_{name}_omitted", value(values), value([x for j, x in enumerate(values) if j != lane]), REFUTED)


def casts(add, both):
    # 27C15: a round trip gives a defined vector back. A poison lane spreads to the lanes that share its wide lane.
    trip = op("i", "G_BITCAST %c(<4 x i8>)") + op("r", "G_BITCAST %i(i32)", B4)
    both("c15_round_trip", trip, op("r", "COPY %c(<4 x i8>)", B4), PROVED, PROVED, B4)
    halves = op("v", "G_BITCAST %e(<2 x i16>)", B4) + op("r", "G_BITCAST %v(<4 x i8>)", H2)
    both("c15_round_trip_narrow", halves, op("r", "COPY %e(<2 x i16>)", H2), PROVED, PROVED, H2)
    both("c15_scalar_round_trip", op("v", "G_BITCAST %l(i64)", W2) + op("r", "G_BITCAST %v(<2 x i32>)", "i64"),
         op("r", "COPY %l(i64)", "i64"), PROVED, PROVED, "i64")
    # The poison comes from a defined input.
    dead = (op("u", "G_TRUNC %x(i32)", "i8") + op("k", "G_CONSTANT i8 8", "i8") + op("z", "G_SHL %u, %k(i8)", "i8") +
            join("u", "u", "u", "z", ty="i8", name="v"))
    again = op("i", "G_BITCAST %v(<4 x i8>)") + op("r", "G_BITCAST %i(i32)", B4)
    both("c15_poison_spreads", dead + again, dead + op("r", "COPY %v(<4 x i8>)", B4), PROVED, OPEN, B4)
    pairs = dead + op("w", "G_BITCAST %v(<4 x i8>)", H2)
    low = op("n", "G_EXTRACT_VECTOR_ELT %w(<2 x i16>), #{}", "i16") + op("r", "G_ZEXT %n(i16)")
    scalar = op("m", "G_AND %x, #255") + op("t", "G_SHL %m, #8") + op("r", "G_OR %m, %t")
    both("c15_other_group_stays", pairs + low.format(0), scalar, PROVED, PROVED)
    both("c15_same_group_is_poison", pairs + low.format(1), scalar, PROVED, OPEN)
    # The same size and another structure.
    swap = op("i", "G_BITCAST %e(<2 x i16>)") + op("m", "G_SHL %i, #16") + op("n", "G_LSHR %i, #16") + op("j", "G_OR %m, %n") + \
        op("r", "G_BITCAST %j(i32)", H2)
    both("c15_rotate_is_shuffle", swap, op("r", "G_SHUFFLE_VECTOR %e(<2 x i16>), %e, shufflemask(1, 0)", H2), PROVED, PROVED, H2)
    add("c15_wrong_structure", op("r", "G_BITCAST %e(<2 x i16>)", B4),
        op("v", "G_SHUFFLE_VECTOR %e(<2 x i16>), %e, shufflemask(1, 0)", H2) + op("r", "G_BITCAST %v(<2 x i16>)", B4), REFUTED, B4)

    # 27C16: the bytes 01, 23, 45 and 67. Lane 0 has the lowest bits in a little-endian layout.
    known = vector("v", (0x01, 0x23, 0x45, 0x67), 8) + op("i", "G_BITCAST %v(<4 x i8>)") + op("r", "G_XOR %i, %x")
    both("c16_little_endian", known, op("r", f"G_XOR %x, #{0x67452301}"), PROVED, PROVED)
    add("c16_big_endian", known, op("r", f"G_XOR %x, #{0x01234567}"), REFUTED)
    for k in (0, 1):
        parts = "%g:_(i32), %h:_(i32) = G_{}\n" + pick_part(k)
        both(f"c16_unmerge_{k}", parts.format("UNMERGE_VALUES %p(<2 x i32>)"), op("t", f"G_EXTRACT_VECTOR_ELT %p(<2 x i32>), #{k}") +
             op("r", "G_XOR %t, %x"), PROVED, PROVED)
    # Parts that join lanes (`V.UNMERGE.regroup` of docs/phase27/forms.md), and parts that are vectors.
    parts = "%g:_(i32), %h:_(i32) = G_UNMERGE_VALUES %four(<4 x i16>)\n"
    for k in (0, 1):
        lane = "".join(op(f"m{j}", f"G_EXTRACT_VECTOR_ELT %four(<4 x i16>), #{2 * k + j}", "i16") + op(f"n{j}", f"G_ZEXT %m{j}(i16)")
                       for j in (0, 1))
        both(f"c16_unmerge_regroup_{k}", parts + pick_part(k), lane + op("t", "G_SHL %n1, #16") + op("u", "G_OR %n0, %t") +
             op("r", "G_XOR %u, %x"), PROVED, PROVED)
    add("c16_unmerge_regroup_exchanged", parts + join("g", "h"), parts + join("h", "g"), REFUTED, W2)
    halves = "%g:_(<2 x i16>), %h:_(<2 x i16>) = G_UNMERGE_VALUES %four(<4 x i16>)\n" + op("r", "G_XOR %h, %e", H2)
    slices = [op("v", f"G_SHUFFLE_VECTOR %four(<4 x i16>), %four, shufflemask({mask})", H2) + op("r", "G_XOR %v, %e", H2)
              for mask in ("2, 3", "0, 1")]
    both("c16_unmerge_vectors", halves, slices[0], PROVED, PROVED, H2)
    add("c16_unmerge_vectors_wrong_half", halves, slices[1], REFUTED, H2)
    bits = op("i", "G_BITCAST %p(<2 x i32>)", "i64")
    add("c16_high_half", bits + op("m", "G_LSHR %i, #32", "i64") + op("r", "G_TRUNC %m(i64)"), pick("p", 0, W2), REFUTED)
    both("c16_high_half_is_lane_1", bits + op("m", "G_LSHR %i, #32", "i64") + op("r", "G_TRUNC %m(i64)"), pick("p", 1, W2), PROVED, PROVED)


# Counterexamples only outside the entry contract. Retain them in the independent interpreter.
POISON_ENTRY = ("c10_packed_xor_i16", "c10_packed_xor_i8", "c15_round_trip_back",
                "c15_rotate_is_shuffle_back", "c16_high_half_is_lane_1_back")

# `Operation.stable`: an LLVM revision can give these opcodes another meaning. A proof needs a capture of the pinned
# compiler, for a scalar as for a vector (stage B4). A refutation does not need it.
UNSTABLE = ("ABDS ABDU CLMUL CLMULH CLMULR CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON SAVGCEIL SAVGFLOOR SCMP TRUNC_SSAT_S TRUNC_SSAT_U "
            "TRUNC_USAT_U UAVGCEIL UAVGFLOOR UCMP").split()


def unstable():
    """Right pairs that get no verdict, because the revision of LLVM is not known."""
    out = {}

    def add(name, source, target, expected, ty):
        if name.removeprefix("each_").upper() in UNSTABLE:
            out.update(pairs({name: (source, target, ty, expected)}))
    each_lane(add)
    return out


def each_lane(add):
    """27C10: the other opcodes. Each lane has the scalar rule, and the lanes do not change places."""
    two = ("ABDS ABDU CLMUL CLMULH CLMULR ROTL ROTR SAVGCEIL SAVGFLOOR SCMP SDIV SMULH SREM SSHLSAT SSUBSAT SUB UADDSAT UAVGCEIL "
           "UAVGFLOOR UCMP UMULH USHLSAT USUBSAT").split()
    one = "ABS BITREVERSE BSWAP CTLS CTLZ CTLZ_ZERO_POISON CTPOP CTTZ CTTZ_ZERO_POISON".split()
    # Other pairs prove these.
    known = "SADDSAT SMAX SMIN UMAX UMIN UREM".split()
    forms = [(x, ("p", "q"), "", W2) for x in two + known] + [(x, ("p",), "", W2) for x in one]
    forms += [(x, ("p", "q", "p"), "", W2) for x in ("FSHL", "FSHR")]
    forms += [(x, ("p",), "", H2) for x in ("TRUNC_SSAT_S", "TRUNC_SSAT_U", "TRUNC_USAT_U")] + [("SEXT_INREG", ("p",), ", 8", W2)]
    for name, args, rest, ty in forms:
        element = ty.split()[-1][:-1]
        whole = op("r", f"G_{name} " + ", ".join(f"%{x}" for x in args) + ("(<2 x i32>)" if ty == H2 else "") + rest, ty)
        parts = "".join(lanes("gh"["pq".index(x)], x, 2) for x in sorted(set(args)))
        parts += "".join(op(f"m{k}", f"G_{name} " + ", ".join(f"%{'gh'['pq'.index(x)]}{k}" for x in args) +
                            ("(i32)" if ty == H2 else "") + rest, element) for k in (0, 1))
        if name not in known + ["SEXT_INREG"]:
            add(f"each_{name.lower()}", whole, parts + join("m0", "m1", ty=element), PROVED, ty)
        add(f"each_{name.lower()}_exchanged", whole, parts + join("m1", "m0", ty=element), REFUTED, ty)
    unmerge = "%g:_(i32), %h:_(i32) = G_UNMERGE_VALUES %p(<2 x i32>)\n"
    add("each_unmerge_exchanged", op("r", "COPY %p(<2 x i32>)", W2), unmerge + join("h", "g"), REFUTED, W2)


def two_results(add, both):
    """27C10 to 27C12: operations with two results. A carry stays in its lane, and both results are observed."""
    bits = "<2 x i1>"

    def whole(key):
        carry = op("i", "G_ICMP intpred(ult), %p(<2 x i32>), %q", bits)
        second = W2 if key.endswith("DIVREM") else bits
        code = f"%m:_({W2}), %n:_({second}) = {key} %p, %q" + ", %i" * key.endswith("E") + "\n"
        return carry * key.endswith("E") + code + (op("z", "COPY %n(<2 x i32>)", W2) if second == W2 else
                                                   op("z", "G_ZEXT %n(<2 x i1>)", W2))

    def parts(key, seconds=(0, 1)):
        out = lanes("a", "p", 2) + lanes("b", "q", 2)
        for k in (0, 1):
            second = "i32" if key.endswith("DIVREM") else "i1"
            if key.endswith("E"):
                out += op(f"i{k}", f"G_ICMP intpred(ult), %a{k}(i32), %b{k}", "i1")
            out += f"%m{k}:_(i32), %n{k}:_({second}) = {key} %a{k}, %b{k}" + f", %i{k}" * key.endswith("E") + "\n"
            out += op(f"z{k}", f"COPY %n{k}(i32)" if second == "i32" else f"G_ZEXT %n{k}(i1)")
        return out + join("m0", "m1", name="m") + join(*(f"z{k}" for k in seconds), name="z")
    # The two results have different places in the sum, so an exchange of them shows.
    use = vector("t", (3, 3)) + op("u", "G_MUL %z, %t", W2) + op("r", "G_XOR %m, %u", W2)
    for key in ("UADDO", "SADDO", "USUBO", "SSUBO", "UMULO", "SMULO", "UADDE", "SADDE", "USUBE", "SSUBE", "UDIVREM", "SDIVREM"):
        both(f"two_{key.lower()}", whole("G_" + key) + use, parts("G_" + key) + use, PROVED, PROVED, W2)
        add(f"two_{key.lower()}_other_lane", whole("G_" + key) + use, parts("G_" + key, (1, 0)) + use, REFUTED, W2)
    compare = op("n", "G_ICMP intpred(ult), %p(<2 x i32>), %q", bits)
    both("two_borrow_is_less", whole("G_USUBO") + op("r", "COPY %z(<2 x i32>)", W2), compare + op("r", "G_ZEXT %n(<2 x i1>)", W2),
         PROVED, PROVED, W2)
    add("two_signed_for_unsigned", whole("G_UADDO") + use, whole("G_SADDO") + use, REFUTED, W2)
    plain = op("m", "G_UDIV %p, %q", W2) + op("z", "G_UREM %p, %q", W2)
    both("two_separate_division", plain + use, whole("G_UDIVREM") + use, PROVED, PROVED, W2)
    # A lane that no other instruction reads can still divide by zero.
    add("two_new_division", op("r", "COPY %p(<2 x i32>)", W2), whole("G_UDIVREM") + op("r", "COPY %p(<2 x i32>)", W2), REFUTED, W2)


def pick_part(k):
    return op("r", f"G_XOR %{'gh'[k]}, %x")


def unspecified():
    """Pairs with bits that have any value. `build` contains them too."""
    rows = {
        "anyext": (op("v", "G_ANYEXT %e(<2 x i16>)", W2) + op("r", "G_TRUNC %v(<2 x i32>)", H2), op("r", "COPY %e(<2 x i16>)", H2), H2, PROVED),
        "anyext_is_zext": (op("r", "G_ANYEXT %e(<2 x i16>)", W2), op("r", "G_ZEXT %e(<2 x i16>)", W2), W2, PROVED),
        "zext_is_not_anyext": (op("r", "G_ZEXT %e(<2 x i16>)", W2), op("r", "G_ANYEXT %e(<2 x i16>)", W2), W2, REFUTED),
    }
    for name in REDUCTIONS:
        # The high bits of a wide result have any value (`V.REDUCE.wide` of docs/phase27/forms.md). The mask removes them.
        key, reduce = f"wide_{name.lower()}", f"G_VECREDUCE_{name} %e(<2 x i16>)"
        masked, narrow = op("k", reduce) + op("r", "G_AND %k, #65535"), op("m", reduce, "i16") + op("r", "G_ZEXT %m(i16)")
        rows[key] = masked, narrow, "i32", PROVED
        # The wide result is in the target: a source with 2^16 choices is too large for a refutation (docs/phase26/choices.md).
        rows[key + "_other_lane"] = op("m", "G_EXTRACT_VECTOR_ELT %e(<2 x i16>), #0", "i16") + op("r", "G_ZEXT %m(i16)"), masked, "i32", REFUTED
        rows[key + "_high_bits"] = narrow, op("r", reduce), "i32", REFUTED
    return pairs(rows)


def unmodeled():
    """Equal functions with a form without a rule, so they get no verdict."""
    return pairs({
        # The poison rule of elements that are not whole bytes.
        "bits": (op("v", "G_ICMP intpred(ult), %a(<4 x i32>), %b", "<4 x i1>") + op("u", "G_BITCAST %v(<4 x i1>)", "<2 x i2>") +
                 op("w", "G_BITCAST %u(<2 x i2>)", "<4 x i1>") + op("r", "G_ZEXT %w(<4 x i1>)", W4),
                 op("v", "G_ICMP intpred(ult), %a(<4 x i32>), %b", "<4 x i1>") + op("r", "G_ZEXT %v(<4 x i1>)", W4), W4, None),
    })


def pairs(rows):
    out = {}
    for name, (source, target, ty, expected) in rows.items():
        used = [n for n in INPUTS if any(f"%{n}{c}" in source + target for c in " ,()\n")]
        out[name] = body(source, ty, used), body(target, ty, used), expected
    return out


__all__ = ["OPEN", "POISON_ENTRY", "PROVED", "REFUTED", "SAME", "VALID", "build", "unmodeled", "unstable", "unspecified"]
