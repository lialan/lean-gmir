"""MIR pairs for contextual facts (A01, acceptance cases 27A01 to 27A10).

The format and the expectations are those of flag_cases.py. In a `diamond` the source of the fact is in the
entry block, and the change is in block 1 (false edge) or in block 2 (true edge).
"""
from control_cases import diamond, straight
from flag_cases import OPEN, PROVED, REFUTED, TAIL, VALID, add

OTHER = "%a:_(i32) = COPY %y(i32)\n"
SMALL = "%h:_(i8) = G_TRUNC %x(i32)\n"


def constant(name, ty, value):
    return f"%{name}:_({ty}) = G_CONSTANT {ty} {value}\n"


def arm(out, name, cond, source, target, expected, edge=2):
    """Change the block of one edge. The code gives %b, or %a on the false edge."""
    def side(code):
        return diamond(code.replace("%b:", "%a:"), "%b:_(i32) = COPY %y(i32)\n", cond=cond) if edge == 1 else \
            diamond(OTHER, code, cond=cond)
    out[name] = side(source), side(target), expected


def less(pred, a, b, ty="i8"):
    return f"%c:_(i1) = G_ICMP intpred({pred}), %{a}({ty}), %{b}\n"


def bits(out):
    """27A01 to 27A03."""
    zext, sext = SMALL + "%z = G_ZEXT %h(i8)\n", SMALL + "%z = G_SEXT %h(i8)\n"
    keep = "%s = G_XOR %z, %y"
    masked = "%r = G_AND %z, #{}" + TAIL
    for name, before, mask, expected in (("zext_and_255", zext, 255, PROVED), ("zext_and_127", zext, 127, REFUTED),
                                         ("free_and_255", "%z = G_XOR %x, #0\n", 255, REFUTED)):
        add(out, name, before + masked.format(mask), before + keep, expected)
    again = "%r = G_SEXT_INREG %z, 8" + TAIL
    for name, before, expected in (("sext_again", sext, PROVED), ("zext_then_sext", zext, REFUTED),
                                   ("free_sext", "%z = G_XOR %x, #0\n", REFUTED)):
        add(out, name, before + again, before + keep, expected)
    # The extension is in another block than the change.
    entry = SMALL + "%z:_(i32) = G_{}EXT %h(i8)\n" + less("ult", "x", "y", "i32")
    copy = "%b:_(i32) = COPY %z(i32)\n"
    for mask, expected in ((255, PROVED), (127, REFUTED)):
        arm(out, f"zext_and_{mask}_in_arm", entry.format("Z") + constant("m", "i32", mask),
            "%b:_(i32) = G_AND %z, %m\n", copy, expected)
    for kind, expected in (("S", PROVED), ("Z", REFUTED)):
        arm(out, f"{kind.lower()}ext_inreg_in_arm", entry.format(kind), "%b:_(i32) = G_SEXT_INREG %z, 8\n", copy, expected)
    either = "%v = G_OR %x, #8\n"
    add(out, "or_again", either + "%r = G_OR %v, #8" + TAIL, either + "%s = G_XOR %v, %y", PROVED)
    add(out, "or_says_nothing_of_input", either + "%s = G_XOR %v, %y", either + "%s = G_XOR %x, %y", REFUTED)
    # Bits 4 to 7 are unknown, bit 3 is one and each other bit is zero.
    both = "%m = G_AND %x, #240\n%v = G_OR %m, #8\n"
    for name, op, expected in (("248", "G_AND %v, #248", PROVED), ("240", "G_AND %v, #240", REFUTED)):
        add(out, f"known_bits_and_{name}", both + f"%r = {op}" + TAIL, both + "%s = G_XOR %v, %y", expected)
    for mask, value, expected in ((8, 8, PROVED), (4, 0, PROVED), (16, 0, REFUTED), (16, 16, REFUTED)):
        add(out, f"known_bit_{mask}_is_{value}", both + f"%r = G_AND %v, #{mask}" + TAIL,
            both + f"%r = G_CONSTANT i32 {value}" + TAIL, expected)
    # Two independent facts: the bits of one operand and the bits of the other operand.
    parts = "%p = G_AND %x, #240\n%q = G_AND %y, #{}\n%r = {} %p, %q" + TAIL
    for mask, expected in ((15, PROVED), (31, REFUTED)):
        add(out, f"two_masks_{mask}", parts.format(mask, "G_ADD"), parts.format(mask, "disjoint G_OR"), expected)


def ranges(out):
    """27A04 to 27A06."""
    # The two extensions agree exactly for a value without its sign bit.
    zext, sext = "%b:_(i32) = G_ZEXT %h(i8)\n", "%b:_(i32) = G_SEXT %h(i8)\n"
    for name, pred, bound, expected in (("ult_128", "ult", -128, PROVED), ("ult_129", "ult", -127, REFUTED),
                                        ("sgt_minus_1", "sgt", -1, PROVED), ("slt_0", "slt", 0, REFUTED)):
        arm(out, f"extend_{name}", SMALL + constant("k", "i8", bound) + less(pred, "h", "k"), zext, sext, expected)
    # x + 10 is in [4, 9] for x in [250, 255]. For x in [245, 255] it is 255 or in [0, 9].
    sum_ = SMALL + constant("k", "i8", "{}") + constant("t", "i8", 10) + "%v:_(i8) = G_ADD %h, %t\n"
    below = "%u:_(i1) = G_ICMP intpred(ult), %v(i8), %t\n%b:_(i32) = G_ZEXT %u(i1)\n"
    true = "%b:_(i32) = COPY %one(i32)\n"
    for name, pred, bound, expected in (("250_255", "ugt", -7, PROVED), ("245_255", "ugt", -12, REFUTED),
                                        ("full", "uge", 0, REFUTED), ("one", "eq", -6, PROVED), ("empty", "ult", 0, PROVED)):
        arm(out, f"wrap_{name}", sum_.format(bound) + less(pred, "h", "k"), below, true, expected)
    # An interval that ignores the wrap says that x + 10 is above x.
    arm(out, "wrap_ignored", sum_.format(-7) + less("ugt", "h", "k"),
        below.replace("(ult), %v(i8), %t", "(ugt), %v(i8), %h"), true, REFUTED)
    arm(out, "wrap_exact_value", sum_.format(-6) + less("eq", "h", "k"), "%b:_(i32) = G_ZEXT %v(i8)\n",
        constant("b", "i32", 4), PROVED)
    # Two independent facts: the mask gives p <= 15 and the edge gives p != 15. So p + 1 fits in 4 bits.
    masked = SMALL + constant("k", "i8", 15) + constant("t", "i8", 1) + "%p:_(i8) = {}\n" + less("ne", "p", "k")
    fits = "%q:_(i8) = G_ADD %p, %t\n%w:_(i8) = G_AND %q, %k\n%b:_(i32) = G_ZEXT %w(i8)\n"
    plain = "%q:_(i8) = G_ADD %p, %t\n%b:_(i32) = G_ZEXT %q(i8)\n"
    for name, value, edge, expected in (("mask_and_edge", "G_AND %h, %k", 2, PROVED), ("edge_only", "COPY %h(i8)", 2, REFUTED),
                                        ("mask_only", "G_AND %h, %k", 1, REFUTED)):
        arm(out, f"two_facts_{name}", masked.format(value), fits, plain, expected, edge)
    step = SMALL + constant("k", "i8", "{}") + constant("t", "i8", 1)
    more = "%v:_(i8) = {}G_ADD %h, %t\n%b:_(i32) = G_ZEXT %v(i8)\n"
    for name, pred, bound, flag, edge, expected in (
            ("nuw_below_255", "ult", -1, "nuw", 2, PROVED), ("nuw_other_edge", "ult", -1, "nuw", 1, REFUTED),
            ("nuw_no_bound", "ule", -1, "nuw", 2, REFUTED), ("nsw_below_127", "slt", 127, "nsw", 2, PROVED),
            ("nsw_unsigned_bound", "ult", -1, "nsw", 2, REFUTED)):
        arm(out, name, step.format(bound) + less(pred, "h", "k"), more.format(""), more.format(flag + " "), expected, edge)


def relations(out):
    """27A07 to 27A10."""
    nonzero = less("ne", "x", "zero", "i32")
    arm(out, "self_division", nonzero, "%b:_(i32) = G_UDIV %x, %x\n", "%b:_(i32) = COPY %one(i32)\n", PROVED)
    # The fold is legal without a guard: a zero divisor is undefined behavior of the source.
    straight(out, "self_division_free", "%r = G_UDIV %x, %x" + TAIL, "%r = G_CONSTANT i32 1" + TAIL, PROVED, REFUTED)
    # The source returns 7 for zero. The target divides before the branch.
    seven, quotient = "%a:_(i32) = G_CONSTANT i32 7\n", "%b:_(i32) = G_UDIV %y, %x\n"
    out["early_division"] = (diamond(seven, quotient, cond=nonzero), diamond(seven, "", cond=nonzero + quotient), REFUTED)
    out["late_division"] = (*reversed(out["early_division"][:2]), VALID)
    equal, use = less("eq", "x", "y", "i32"), "%b:_(i32) = G_SUB {}, %one\n"
    arm(out, "equal_edge", equal, use.format("%y"), use.format("%x"), PROVED)
    arm(out, "unequal_edge", equal, use.format("%y"), use.format("%x"), REFUTED, edge=1)
    # A nonzero power of two: one bit at an amount below 32.
    power = "%n = G_AND %y, #31\n%d = G_SHL #1, %n\n"
    mask = "%m = G_ADD %d, #-1\n%r = G_AND %x, %m" + TAIL
    remainder = "%r = G_UREM %x, %d" + TAIL
    # The reverse is wrong: a poison divisor is undefined behavior, and the mask only gives poison.
    add(out, "power_of_two", power + remainder, power + mask, PROVED)
    risky = "%amount = nuw G_ADD %y, #1\n" + power.replace("%y", "%amount")
    add(out, "power_of_two_back", risky + mask, risky + remainder, REFUTED)
    three = "%d = G_CONSTANT i32 3\n"
    straight(out, "three", three + remainder, three + mask, REFUTED, REFUTED)
    # `y & (y - 1)` is zero also for y = 0. Then the remainder is undefined behavior and the mask is not.
    test = "%e:_(i32) = G_SUB %y, %one\n%f:_(i32) = G_AND %y, %e\n" + less("eq", "f", "zero", "i32")
    rem, low = "%b:_(i32) = G_UREM %x, %y\n", "%b:_(i32) = G_AND %x, %e\n"
    arm(out, "power_or_zero", test, rem, low, PROVED)
    arm(out, "power_or_zero_back", test, low, rem, REFUTED)
    # The amount is below 32 on one edge, so the mask of the amount has no effect.
    masked, plain = ("%n:_(i32) = G_AND %y, %low\n%b:_(i32) = G_SHL %x, %n(i32)\n", "%b:_(i32) = G_SHL %x, %y(i32)\n")
    low = constant("low", "i32", 31)
    for name, pred, a, b, edge, expected in (
            ("below_32", "ult", "y", "wide", 2, PROVED), ("up_to_31", "ule", "y", "low", 2, PROVED),
            ("up_to_32", "ule", "y", "wide", 2, REFUTED), ("other_edge", "ult", "y", "wide", 1, REFUTED),
            ("other_amount", "ult", "x", "wide", 2, REFUTED)):
        arm(out, f"shift_{name}", low + less(pred, a, b, "i32"), masked, plain, expected, edge)


def build():
    out = {}
    for part in (bits, ranges, relations):
        part(out)
    return out
