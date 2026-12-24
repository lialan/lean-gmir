"""Truth values with more than one bit, and the flags `samesign` and `unpredictable` (Phase 2.7, 27B08 and 27B13).

`build()` maps a name to (old body, new body, expected verdict). Each function declares its live-in registers, so the
machine verifier of LLVM accepts both sides (`Verifier` in test_truths.py). AMDGPU has these forms with 32 bits after
the register bank selection, because a scalar condition is in SCC and a copy of it is a 32-bit SGPR.
"""
import region_fixtures as fx

# OPEN: the register can have a value that is not 0 or 1. The pin gives no single meaning, so there is no verdict.
PROVED, REFUTED, OPEN = "PROVED", "REFUTED", "OPEN"
KINDS = {"UADDO": ("ADD", "Z"), "SADDO": ("ADD", "S"), "USUBO": ("SUB", "Z"), "SSUBO": ("SUB", "S"),
         "UMULO": ("MUL", "Z"), "SMULO": ("MUL", "S"), "UADDE": ("ADD", "Z"), "SADDE": ("ADD", "S"),
         "USUBE": ("SUB", "Z"), "SSUBE": ("SUB", "S")}
ENTRY = ["%x:_(i32) = COPY $vgpr0", "%y:_(i32) = COPY $vgpr1", "%z:_(i32) = COPY $vgpr2"]
LIVE = "liveins: $vgpr0, $vgpr1, $vgpr2"
BRANCH = """bb.0:
successors: %bb.1, %bb.2
{live}
{entry}
%one:_(i32) = G_CONSTANT i32 1
{define}
G_BRCOND %c({ty}), %bb.{taken}
G_BR %bb.{other}
bb.1:
successors: %bb.3
%a:_(i32) = G_ADD %x, %y
G_BR %bb.3
bb.2:
successors: %bb.3
%b:_(i32) = G_XOR %x, %y
G_BR %bb.3
bb.3:
%r:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2
$vgpr0 = COPY %r(i32)
S_ENDPGM 0, implicit $vgpr0"""
# The condition of the exit is a PHI of a 32-bit register. The bounds must hold through the back edge.
LOOP = """bb.0:
successors: %bb.1
{live}
{entry}
%zero:_(i32) = G_CONSTANT i32 0
%one:_(i32) = G_CONSTANT i32 1
G_BR %bb.1
bb.1:
successors: %bb.2, %bb.1
%n:_(i32) = G_PHI %x(i32), %bb.0, %m(i32), %bb.1
%f:_(i32) = G_PHI %{first}(i32), %bb.0, %g(i32), %bb.1
%m:_(i32) = G_LSHR %n, %one(i32)
{twice}
%g:_(i32) = G_ICMP intpred(ult), %m(i32), %y
{exit}
G_BR %bb.1
bb.2:
$vgpr0 = COPY %t(i32)
S_ENDPGM 0, implicit $vgpr0"""


def block(code, *outputs):
    return fx.number(["bb.0:", LIVE, *ENTRY, "%zero:_(i32) = G_CONSTANT i32 0", "%one:_(i32) = G_CONSTANT i32 1",
                      *code.strip().splitlines(), *(f"$vgpr{k} = COPY {v}(i32)" for k, v in enumerate(outputs)),
                      "S_ENDPGM 0" + "".join(f", implicit $vgpr{k}" for k in range(len(outputs)))])


def branch(define, ty="i32", swapped=False):
    return fx.number(BRANCH.format(live=LIVE, entry="\n".join(ENTRY), define=define, ty=ty, taken=1 + swapped,
                                   other=2 - swapped).splitlines())


def loop(twice, exit, first="zero"):
    return fx.number(LOOP.format(live=LIVE, entry="\n".join(ENTRY), twice=twice, exit=exit, first=first).splitlines())


def exact(kind, ty, signs=None, carry=None):
    """The low 32 bits in %s, and in %o of the type `ty` if the exact result does not fit."""
    op, sign = KINDS[kind]
    e = f"G_{signs or sign}EXT"
    code = f"%xx:_(i64) = {e} %x(i32)\n%yy:_(i64) = {e} %y(i32)\n%w:_(i64) = G_{op} %xx, %yy\n"
    if carry:
        code += f"%cc:_(i64) = G_ZEXT {carry}\n%v:_(i64) = G_{op} %w, %cc\n"
    top = "%v" if carry else "%w"
    return code + f"%s:_(i32) = G_TRUNC {top}(i64)\n%back:_(i64) = {e} %s(i32)\n%o:_({ty}) = G_ICMP intpred(ne), %back(i64), {top}\n"


def build():
    p = {}

    def add(name, want, old, new, *outputs):
        p[name] = block(old, *outputs or ("%r",)), block(new, *outputs or ("%r",)), want

    def both(name, old, new, *outputs):
        add(name, PROVED, old, new, *outputs)
        add(name + "_back", PROVED, new, old, *outputs)

    # A comparison: 1 in each wide register, and never all ones.
    less = "%c:_({}) = {}G_ICMP intpred({}), %x(i32), %y\n"
    wide, bit = less.format("i32", "", "ult"), less.format("i1", "", "ult")
    both("icmp_extended", wide + "%r:_(i32) = COPY %c(i32)", bit + "%r:_(i32) = G_ZEXT %c(i1)")
    add("icmp_sign_extended", REFUTED, wide + "%r:_(i32) = COPY %c(i32)", bit + "%r:_(i32) = G_SEXT %c(i1)")
    swapped = "%c:_(i32) = G_ICMP intpred({}), %y(i32), %x\n%r:_(i32) = COPY %c(i32)"
    add("icmp_exchanged", PROVED, wide + "%r:_(i32) = COPY %c(i32)", swapped.format("ugt"))
    add("icmp_exchanged_wrong", REFUTED, wide + "%r:_(i32) = COPY %c(i32)", swapped.format("uge"))
    long = "%xx:_(i64) = G_ZEXT %x(i32)\n%yy:_(i64) = G_ZEXT %y(i32)\n%r:_(i32) = G_ICMP intpred({}), %xx(i64), %yy"
    add("icmp_s64", PROVED, long.format("slt"), wide + "%r:_(i32) = COPY %c(i32)")
    add("icmp_s64_wrong", REFUTED, long.format("sle"), wide + "%r:_(i32) = COPY %c(i32)")

    # The condition of a select.
    pick = "%r:_(i32) = G_SELECT %c({}), %{}, %{}"
    both("select_compared", wide + pick.format("i32", "x", "z"), bit + pick.format("i1", "x", "z"))
    add("select_compared_wrong", REFUTED, wide + pick.format("i32", "x", "z"), bit + pick.format("i1", "z", "x"))
    masked = "%c:_(i32) = G_AND %z, %one\n"
    tested = masked + "%d:_(i1) = G_ICMP intpred(ne), %c(i32), %zero\n%r:_(i32) = G_SELECT %d(i1), %x, %y"
    both("select_masked", masked + pick.format("i32", "x", "y"), tested)
    add("select_masked_wrong", REFUTED, masked + pick.format("i32", "x", "y"), tested.replace("(ne)", "(eq)"))
    extended = "%d:_(i1) = G_TRUNC %z(i32)\n%c:_(i32) = G_{}EXT %d(i1)\n"
    add("select_extended", PROVED, extended.format("Z") + pick.format("i32", "x", "y"),
        "%c:_(i1) = G_TRUNC %z(i32)\n" + pick.format("i1", "x", "y"))
    both_bits = "%k:_(i32) = G_CONSTANT i32 3\n%c:_(i32) = G_AND %z, %k\n"
    # The value can be 2 or 3, all ones or any value.
    for name, define in (("two_bits", both_bits), ("sign_extended", extended.format("S")), ("free", "%c:_(i32) = COPY %z(i32)\n")):
        add("select_" + name, OPEN, define + pick.format("i32", "x", "y"),
            define + "%q:_(i1) = G_ICMP intpred(ne), %c(i32), %zero\n%r:_(i32) = G_SELECT %q(i1), %x, %y")
    # The sides differ for the condition 0 or 1 too, so this one has a counterexample that the pin defines.
    add("select_free_wrong", REFUTED, "%c:_(i32) = COPY %z(i32)\n" + pick.format("i32", "x", "y"),
        "%c:_(i32) = COPY %z(i32)\n" + pick.format("i32", "y", "x"))
    add("select_poison_condition", REFUTED, bit + pick.format("i1", "x", "z"),
        less.format("i32", "samesign ", "ult") + pick.format("i32", "x", "z"))
    add("select_i64_condition", PROVED, "%w:_(i64) = G_ICMP intpred(ult), %x(i32), %y\n%r:_(i32) = G_SELECT %w(i64), %x, %z",
        bit + pick.format("i1", "x", "z"))

    # The condition of a branch.
    test, narrow = wide.strip(), bit.strip()
    opposite = narrow.replace("(ult)", "(uge)")
    p["branch_compared"] = branch(test), branch(narrow, "i1"), PROVED
    p["branch_compared_back"] = branch(narrow, "i1"), branch(test), PROVED
    p["branch_inverted"] = branch(test), branch(opposite, "i1", swapped=True), PROVED
    p["branch_inverted_wrong"] = branch(test), branch(opposite, "i1"), REFUTED
    ones = "%c:_(i32) = G_AND %z, %one"
    p["branch_masked"] = branch(ones), branch(ones.replace("%c:_(i32)", "%d:_(i32)") + "\n%c:_(i1) = G_TRUNC %d(i32)", "i1"), PROVED
    p["branch_free"] = branch("%c:_(i32) = COPY %z(i32)"), branch("%c:_(i1) = G_TRUNC %z(i32)", "i1"), OPEN
    leave = "%q:_(i1) = G_TRUNC %f(i32)\nG_BRCOND %q(i1), %bb.2"
    direct = "G_BRCOND %f(i32), %bb.2"
    twice, shifted = "%t:_(i32) = G_ADD %n, %n", "%t:_(i32) = G_SHL %n, %one(i32)"
    p["branch_loop"] = loop(twice, direct), loop(shifted, leave), PROVED
    p["branch_loop_wrong"] = loop(twice, direct), loop("%t:_(i32) = G_LSHR %n, %one(i32)", leave), REFUTED
    p["branch_loop_free"] = loop(twice, direct, "z"), loop(shifted, leave, "z"), OPEN

    # The second result, and the carry input. Each opcode has a pair with the exact 64-bit result.
    carried = "%u:_(i32) = G_AND %z, %one\n"
    for kind, (_, sign) in KINDS.items():
        name, chain = kind.lower(), kind.endswith("E")
        head = carried if chain else ""
        old = head + f"%s:_(i32), %o:_(i32) = G_{kind} %x, %y{', %u' if chain else ''}\n"
        carry = "%u(i32)" if chain else None
        add(name, PROVED, old, head + exact(kind, "i32", carry=carry), "%s", "%o")
        add(name + "_other_sign", REFUTED, old, head + exact(kind, "i32", "SZ"[sign == "S"], carry), "%s", "%o")
        one = head + ("%i:_(i1) = G_TRUNC %u(i32)\n" if chain else "")
        one += f"%s:_(i32), %b:_(i1) = G_{kind} %x, %y{', %i' if chain else ''}\n%o:_(i32) = G_ZEXT %b(i1)"
        add(name + "_one_bit", PROVED, old, one, "%s", "%o")
        add(name + "_sign_extended", REFUTED, old, one.replace("%o:_(i32) = G_ZEXT", "%o:_(i32) = G_SEXT"), "%s", "%o")
        if chain:
            add(name + "_lost_carry", REFUTED, old, old.replace("%y, %u", "%y, %zero"), "%s", "%o")
            free = old.replace(carried, "").replace("%u", "%z")
            add(name + "_free_carry", OPEN, free, "%i:_(i1) = G_TRUNC %z(i32)\n" + one.replace(carried, "").replace(
                "%i:_(i1) = G_TRUNC %u(i32)\n", ""), "%s", "%o")
    # Two words with 32-bit carries, as the register bank legalizer writes a 64-bit sum.
    words = ("%l:_(i32), %k:_(i32) = G_UADDO %x, %y\n%h:_(i32), %q:_(i32) = G_UADDE %z, %x, %{}\n")
    pair = ("%a:_(i64) = G_MERGE_VALUES %x(i32), %z(i32)\n%b:_(i64) = G_MERGE_VALUES %y(i32), %x(i32)\n%w:_(i64) = G_ADD %a, %b\n"
            "%l:_(i32), %h:_(i32) = G_UNMERGE_VALUES %w(i64)")
    add("words", PROVED, pair, words.format("k"), "%l", "%h")
    add("words_lost_carry", REFUTED, pair, words.format("zero"), "%l", "%h")

    # `samesign`: equal signs make the signed and the unsigned order equal. The flag is poison for other operands.
    for ty, extend in (("i1", "\n%r:_(i32) = G_ZEXT %c(i1)"), ("i32", "\n%r:_(i32) = COPY %c(i32)")):
        def cmp(pred, flag="samesign ", ty=ty, extend=extend):
            return less.format(ty, flag, pred) + extend
        add(f"samesign_dropped_{ty}", PROVED, cmp("ult"), cmp("ult", ""))
        add(f"samesign_added_{ty}", REFUTED, cmp("ult", ""), cmp("ult"))
        add(f"samesign_signed_{ty}", PROVED, cmp("ult"), cmp("slt"))
        add(f"samesign_signed_plain_{ty}", REFUTED, cmp("ult", ""), cmp("slt", ""))
    # Lanes: `samesign` is about each lane, and one wide scalar condition selects a complete vector.
    lanes = ("%a:_(<2 x i32>) = G_BUILD_VECTOR %x(i32), %y(i32)\n%b:_(<2 x i32>) = G_BUILD_VECTOR %y(i32), %z(i32)\n")
    both_lanes = "\n%r:_(i32), %s:_(i32) = G_UNMERGE_VALUES %v(<2 x i32>)"
    order = lanes + "%c:_(<2 x i1>) = {}G_ICMP intpred({}), %a(<2 x i32>), %b\n%v:_(<2 x i32>) = G_ZEXT %c(<2 x i1>)" + both_lanes
    add("lanes_samesign_dropped", PROVED, order.format("samesign ", "ult"), order.format("", "ult"), "%r", "%s")
    add("lanes_samesign_added", REFUTED, order.format("", "ult"), order.format("samesign ", "ult"), "%r", "%s")
    add("lanes_samesign_signed", PROVED, order.format("samesign ", "ult"), order.format("samesign ", "slt"), "%r", "%s")
    whole = "%v:_(<2 x i32>) = G_SELECT %c({}), %{}, %{}" + both_lanes
    add("lanes_select", PROVED, lanes + wide + whole.format("i32", "a", "b"), lanes + bit + whole.format("i1", "a", "b"), "%r", "%s")
    add("lanes_select_wrong", REFUTED, lanes + wide + whole.format("i32", "a", "b"), lanes + bit + whole.format("i1", "b", "a"), "%r", "%s")
    add("lanes_select_free", OPEN, lanes + "%c:_(i32) = COPY %z(i32)\n" + whole.format("i32", "a", "b"),
        lanes + "%c:_(i1) = G_TRUNC %z(i32)\n" + whole.format("i1", "a", "b"), "%r", "%s")
    # A lane of more than one bit is 0 or 1 on AMDGPU, as a scalar (SIISelLowering.cpp, setBooleanVectorContents).
    pairs_ = lanes + "%ones:_(<2 x i32>) = G_BUILD_VECTOR %one(i32), %one(i32)\n"
    tested = "%c:_(<2 x {}>) = G_ICMP intpred(ult), %a(<2 x i32>), %b\n"
    lane_wide, lane_bit = pairs_ + tested.format("i32"), pairs_ + tested.format("i1")
    as_is, extended_ = "%v:_(<2 x i32>) = COPY %c(<2 x i32>)" + both_lanes, "%v:_(<2 x i32>) = G_{}EXT %c(<2 x i1>)" + both_lanes
    both("lanes_icmp", lane_wide + as_is, lane_bit + extended_.format("Z"), "%r", "%s")
    add("lanes_icmp_sign_extended", REFUTED, lane_wide + as_is, lane_bit + extended_.format("S"), "%r", "%s")
    add("lanes_icmp_i16", PROVED, pairs_ + tested.format("i16") + "%v:_(<2 x i32>) = G_ZEXT %c(<2 x i16>)" + both_lanes,
        lane_bit + extended_.format("Z"), "%r", "%s")
    each = "%v:_(<2 x i32>) = G_SELECT %c(<2 x {}>), %{}, %{}" + both_lanes
    both("lanes_select_each", lane_wide + each.format("i32", "a", "b"), lane_bit + each.format("i1", "a", "b"), "%r", "%s")
    add("lanes_select_each_wrong", REFUTED, lane_wide + each.format("i32", "a", "b"), lane_bit + each.format("i1", "b", "a"), "%r", "%s")
    turned = tested.format("i1").replace("%c:", "%d:") + "%c:_(<2 x i1>) = G_SHUFFLE_VECTOR %d(<2 x i1>), %d, shufflemask(1, 0)\n"
    add("lanes_select_each_other_lane", REFUTED, lane_wide + each.format("i32", "a", "b"), pairs_ + turned + each.format("i1", "a", "b"),
        "%r", "%s")
    low, narrow_ = "%c:_(<2 x i32>) = G_AND %b, %ones\n", "%c:_(<2 x i1>) = G_TRUNC %b(<2 x i32>)\n"
    both("lanes_select_each_masked", pairs_ + low + each.format("i32", "a", "b"), pairs_ + narrow_ + each.format("i1", "a", "b"), "%r", "%s")
    add("lanes_select_each_free", OPEN, pairs_ + "%c:_(<2 x i32>) = COPY %b(<2 x i32>)\n" + each.format("i32", "a", "b"),
        pairs_ + narrow_ + each.format("i1", "a", "b"), "%r", "%s")
    for kind in KINDS:
        name, chain = f"{kind.lower()}_lanes", kind.endswith("E")
        # The observed value has both results in different places.
        use = "%t:_(<2 x i32>) = G_{}\n%m:_(<2 x i32>) = G_MUL %t, %b\n%v:_(<2 x i32>) = G_XOR %w, %m" + both_lanes
        head = pairs_ + ("%u:_(<2 x i32>) = G_AND %b, %ones\n" if chain else "")
        old = head + f"%w:_(<2 x i32>), %o:_(<2 x i32>) = G_{kind} %a, %b{', %u' if chain else ''}\n" + use.format("ADD %o, %ones")
        one = head + ("%i:_(<2 x i1>) = G_TRUNC %u(<2 x i32>)\n" if chain else "")
        one += f"%w:_(<2 x i32>), %p:_(<2 x i1>) = G_{kind} %a, %b{', %i' if chain else ''}\n%o:_(<2 x i32>) = G_{{}}EXT %p(<2 x i1>)\n"
        both(name, old, one.format("Z") + use.format("ADD %o, %ones"), "%r", "%s")
        add(name + "_sign_extended", REFUTED, old, one.format("S") + use.format("ADD %o, %ones"), "%r", "%s")
        if chain:
            add(name + "_free_carry", OPEN, old.replace("G_AND %b, %ones", "COPY %b(<2 x i32>)"), one.format("Z").replace(
                "%u:_(<2 x i32>) = G_AND %b, %ones\n", "").replace("%u(", "%b(") + use.format("ADD %o, %ones"), "%r", "%s")

    # The metadata is about speed only.
    hint = bit + "%r:_(i32) = {}G_SELECT %c(i1), %{}, %{}"
    changed = less.format("i1", "", "uge") + "%r:_(i32) = {}G_SELECT %c(i1), %{}, %{}"
    add("unpredictable_dropped", PROVED, hint.format("unpredictable ", "x", "z"), changed.format("", "z", "x"))
    add("unpredictable_added", PROVED, hint.format("", "x", "z"), changed.format("unpredictable ", "z", "x"))
    add("unpredictable_wrong", REFUTED, hint.format("unpredictable ", "x", "z"), hint.format("unpredictable ", "z", "x"))
    return p
