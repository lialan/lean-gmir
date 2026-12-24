"""MIR pairs for facts across control flow, assertions and poison (A01, acceptance cases 27A11 to 27A17).

The format and the expectations are those of flag_cases.py.
"""
import region_fixtures as fx
from control_cases import HEAD, END, branch, diamond, graph, loop, straight
from flag_cases import OPEN, PROVED, REFUTED, TAIL, VALID
from fact_cases import constant, less

PHI = "%p:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2\n"
KEEP = "%r:_(i32) = COPY %p(i32)\n"


def masks(*values):
    return "".join(constant(f"m{v}", "i32", v) for v in values)


def joins(out):
    """27A11: a fact at a join holds on each edge into it."""
    cond = masks(15, 63) + less("ult", "x", "y", "i32")
    arms = "%a:_(i32) = G_AND %x, %m15\n", "%b:_(i32) = G_AND %y, %m63\n"
    use = PHI + "%r:_(i32) = G_{} %p, %{}\n"
    for name, op, mask, expected in (("and_63", "AND", "m63", PROVED), ("and_15", "AND", "m15", REFUTED),
                                     ("umin_63", "UMIN", "m63", PROVED), ("umin_15", "UMIN", "m15", REFUTED)):
        out[f"join_{name}"] = diamond(*arms, use.format(op, mask), cond), diamond(*arms, PHI + KEEP, cond), expected
    # The operand of each predecessor decides. With exchanged operands the PHI reads the unmasked values.
    more = cond + "%u:_(i32) = G_XOR %y, %one\n"
    here, there = "%p:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2\n", "%p:_(i32) = G_PHI %a(i32), %bb.1, %u(i32), %bb.2\n"
    for name, phi, expected in (("masked_operands", here, PROVED), ("other_operand", there, REFUTED)):
        out[f"join_{name}"] = (diamond(*arms, phi + "%r:_(i32) = G_AND %p, %m63\n", more),
                               diamond(*arms, phi + KEEP, more), expected)
    # The condition of an edge holds in its block. After the join it holds only if both edges give it.
    bound = masks(16, 63) + less("ult", "x", "m16", "i32")
    same = "%a:_(i32) = {}\n", "%b:_(i32) = COPY %x(i32)\n"
    for name, value, expected in (("edge_and_mask", "G_AND %x, %m63", PROVED), ("edge_only", "COPY %x(i32)", REFUTED)):
        one = same[0].format(value), same[1]
        out[f"join_{name}"] = diamond(*one, use.format("AND", "m63"), bound), diamond(*one, PHI + KEEP, bound), expected
    # A literal on one edge, and a known one.
    flag = masks(8, 63) + less("ult", "x", "y", "i32")
    some = "%a:_(i32) = COPY %m63(i32)\n", "%b:_(i32) = G_OR %y, %{}\n"
    for name, value, expected in (("known_one", "m8", PROVED), ("no_known_one", "one", REFUTED)):
        one = some[0], some[1].format(value)
        out[f"join_{name}"] = diamond(*one, use.format("OR", "m8"), flag), diamond(*one, PHI + KEEP, flag), expected


def loops(out):
    """27A12: the entry case and the induction step. Each loop does 20 rounds."""
    head = masks(15, 20) + "%s0:_(i32) = COPY %{}(i32)\n"
    phis = ("%i:_(i32) = G_PHI %m20(i32), %bb.0, %j(i32), %bb.2\n%v:_(i32) = G_PHI %s0(i32), %bb.0, %t(i32), %bb.2\n")
    body = "%j:_(i32) = G_SUB %i, %one\n%q:_(i32) = G_ADD %v, %one\n%t:_(i32) = G_AND %q, %{}\n"
    before, after = "%r:_(i32) = G_AND %v, %m15\n", "%r:_(i32) = COPY %v(i32)\n"
    more = masks(31)
    for name, start, latch, expected in (("mask", "zero", "m15", PROVED), ("wrong_latch", "zero", "m31", REFUTED),
                                         ("wrong_entry", "x", "m15", REFUTED)):
        # The wrong entry value is seen only if the loop does no round.
        first = phis if start == "zero" else phis.replace("%m20", "%y")
        out[f"loop_{name}"] = (loop(first, body.format(latch), head=more + head.format(start), exit=before),
                               loop(first, body.format(latch), head=more + head.format(start), exit=after), expected)
    # The backedge needs the fact itself: `v | 8` keeps the bits that `v` has.
    grow = "%j:_(i32) = G_SUB %i, %one\n%q:_(i32) = G_SHL %v, %one(i32)\n%t:_(i32) = G_{} %v, %m8\n"
    for name, op, expected in (("induction", "OR", PROVED), ("no_induction", "ADD", REFUTED)):
        head_ = masks(8, 15, 20) + "%s0:_(i32) = COPY %zero(i32)\n"
        out[f"loop_{name}"] = (loop(phis, grow.format(op), head=head_, exit=before),
                               loop(phis, grow.format(op), head=head_, exit=after), expected)


def upstream(out):
    """27A13: two facts from operations in two different blocks."""
    text = (HEAD + masks(15, 240, 255, 256) + "%p:_(i32) = G_AND %x, %{}\n" + less("ult", "x", "y", "i32") + branch()
            + "bb.1:\n%a:_(i32) = COPY %y(i32)\nG_BR %bb.4\nbb.2:\n%q:_(i32) = G_AND %y, %{}\nG_BR %bb.3\n"
            "bb.3:\n{}G_BR %bb.4\nbb.4:\n%r:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.3\n" + END)
    old = "%o:_(i32) = G_OR %p, %q\n%b:_(i32) = G_AND %o, %m255\n"
    new = "%b:_(i32) = G_OR %p, %q\n"
    for name, p, q, expected in (("two", "m15", "m240", PROVED), ("first_changed", "m256", "m240", REFUTED),
                                 ("second_changed", "m15", "m256", REFUTED)):
        out[f"upstream_{name}"] = graph(text.format(p, q, old)), graph(text.format(p, q, new)), expected


def assertions(out):
    """27A14. `G_ASSERT_ZEXT` is a promise about the old program. A wrong promise gives poison."""
    small = "%h:_(i8) = G_TRUNC %x(i32)\n%z = G_{}EXT %h(i8)\n"
    keep = "%s = G_XOR {}, %y"
    for kind, op in (("Z", "%r = G_AND %w, #255"), ("S", "%r = G_SEXT_INREG %w, 8")):
        key, claim = kind.lower() + "ext", f"%w = G_ASSERT_{kind}EXT %x, 8\n"
        # The old program has the promise, so its result can lose the operation that repeats it.
        straight(out, f"assert_{key}_used", claim + op + TAIL, claim + keep.format("%w"), PROVED, VALID)
        # The LLVM rule: the destination can be replaced by the source.
        straight(out, f"assert_{key}_dropped", claim + keep.format("%w"), keep.format("%x"), PROVED, REFUTED)
        # A new assertion needs a reason in the old program. The extension is a reason.
        free, made = "%z = G_XOR %x, #0\n", small.format(kind)
        new = claim.replace("%x", "%z")
        straight(out, f"assert_{key}_with_reason", made + keep.format("%z"), made + new + keep.format("%w"), PROVED, PROVED)
        straight(out, f"assert_{key}_itself", free + op.replace("%w", "%z") + TAIL,
                 free + new + op + TAIL, REFUTED, PROVED)
    # The other extension is no reason, and the width counts.
    straight(out, "assert_zext_of_sext", small.format("S") + keep.format("%z"),
             small.format("S") + "%w = G_ASSERT_ZEXT %z, 8\n" + keep.format("%w"), REFUTED, PROVED)
    straight(out, "assert_zext_width", "%w = G_ASSERT_ZEXT %x, 8\n%r = G_AND %w, #127" + TAIL,
             "%w = G_ASSERT_ZEXT %x, 8\n" + keep.format("%w"), REFUTED, REFUTED)
    # The assertion is in the entry block and the change is in one arm.
    entry = "%w:_(i32) = G_ASSERT_ZEXT %x, 8\n" + masks(255) + less("ult", "x", "y", "i32")
    other = "%a:_(i32) = COPY %y(i32)\n"
    phi = "%r:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2\n"
    for name, start, expected in (("in_arm", entry, PROVED), ("absent", entry.replace("G_ASSERT_ZEXT %x, 8", "COPY %x(i32)"), REFUTED)):
        out[f"assert_{name}"] = (diamond(other, "%b:_(i32) = G_AND %w, %m255\n", phi, start),
                                 diamond(other, "%b:_(i32) = COPY %w(i32)\n", phi, start), expected)
    alignments(out)
    # The pointer form has the same meaning (integration/region_pointer.py): only the old program can rely on the promise.
    align = "%p:_(p0) = G_INTTOPTR %q(i64)\n%w:_(p0) = G_ASSERT_ALIGN %p, 16\n%t:_(i64) = G_PTRTOINT %w(p0)\n%r = G_TRUNC %t(i64)"
    straight(out, "assert_align_pointer", "%q:_(i64) = G_ZEXT %x(i32)\n" + align + TAIL, "%r = G_XOR %x, #0" + TAIL, PROVED, REFUTED)


def alignments(out):
    """27A14. The integer form of `G_ASSERT_ALIGN`: the low bits are zero."""
    keep, claim, mask = "%s = G_XOR {}, %y", "%w = G_ASSERT_ALIGN {}, {}\n", "%r = G_AND {}, #{}" + TAIL
    here = claim.format("%x", 16)
    straight(out, "assert_align_used", here + mask.format("%w", -16), here + keep.format("%w"), PROVED, VALID)
    straight(out, "assert_align_dropped", here + keep.format("%w"), keep.format("%x"), PROVED, REFUTED)
    # An alignment of 1 promises nothing.
    straight(out, "assert_align_1", claim.format("%x", 1) + keep.format("%w"), keep.format("%x"), PROVED, PROVED)
    # A new assertion needs a reason in the old program: a shift by 4 gives 16 and not 32.
    made, new = "%z = G_SHL %x, #4\n", claim.format("%z", 16)
    straight(out, "assert_align_with_reason", made + keep.format("%z"), made + new + keep.format("%w"), PROVED, PROVED)
    straight(out, "assert_align_too_large", made + keep.format("%z"),
             made + claim.format("%z", 32) + keep.format("%w"), REFUTED, PROVED)
    free = "%z = G_XOR %x, #0\n"
    straight(out, "assert_align_itself", free + mask.format("%z", -16), free + new + mask.format("%w", -16), REFUTED, PROVED)
    # The amount counts: a multiple of 4 is not always a multiple of 8.
    here = claim.format("%x", 4)
    straight(out, "assert_align_amount", here + mask.format("%w", -8), here + keep.format("%w"), REFUTED, REFUTED)
    # AMDGPU also has the form for 64 bits.
    wide = ("%k:_(i64) = G_CONSTANT i64 {}\n%q:_(i64) = G_ZEXT %x(i32)\n%w:_(i64) = G_ASSERT_ALIGN %q, 16\n"
            "{}%r = G_TRUNC {}(i64)" + TAIL)
    for name, value, expected in (("i64", -16, PROVED), ("i64_amount", -32, REFUTED)):
        out[f"assert_align_{name}"] = (fx.block(wide.format(value, "%v:_(i64) = G_AND %w, %k\n", "%v"), "%s"),
                                       fx.block(wide.format(value, "", "%w"), "%s"), expected)
    # The assertion is in the entry block and the change is in one arm.
    high = constant("high", "i32", -16) + less("ult", "x", "y", "i32")
    other, phi = "%a:_(i32) = COPY %y(i32)\n", "%r:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2\n"
    for name, value, expected in (("in_arm", "G_ASSERT_ALIGN %x, 16", PROVED), ("too_small_in_arm", "G_ASSERT_ALIGN %x, 8", REFUTED),
                                  ("absent", "COPY %x(i32)", REFUTED)):
        start = f"%w:_(i32) = {value}\n" + high
        out[f"assert_align_{name}"] = (diamond(other, "%b:_(i32) = G_AND %w, %high\n", phi, start),
                                       diamond(other, "%b:_(i32) = COPY %w(i32)\n", phi, start), expected)
    # The join has the fact only if both edges give it.
    for name, n, expected in (("join", 16, PROVED), ("join_one_edge", 8, REFUTED)):
        arms = f"%a:_(i32) = G_ASSERT_ALIGN %x, {n}\n", "%b:_(i32) = G_ASSERT_ALIGN %y, 32\n"
        out[f"assert_align_{name}"] = (diamond(*arms, PHI + "%r:_(i32) = G_AND %p, %high\n", high),
                                       diamond(*arms, PHI + KEEP, high), expected)


def poison(out):
    """27A15: `v & 0` is zero for each bit pattern of `v`, and it is poison if `v` is poison."""
    may = "%v = nuw G_ADD %x, #1\n%r = G_AND %v, #0" + TAIL
    straight(out, "zero_of_poison", may, "%r = G_CONSTANT i32 0" + TAIL, PROVED, REFUTED)
    defined = may.replace("nuw ", "")
    zero = "%r = G_CONSTANT i32 0" + TAIL
    out["zero_of_value"] = fx.block(defined, "%s"), fx.block(zero, "%s"), PROVED
    propagated = "%p = nsw G_ADD %x, #1\n" + defined.replace("%x", "%p")
    out["zero_of_value_back"] = fx.block(zero, "%s"), fx.block(propagated, "%s"), REFUTED
    # The observation is a branch: a branch on poison is undefined behavior.
    test = "%v:_(i32) = {}G_ADD %x, %one\n%n:_(i32) = G_AND %v, %zero\n%c:_(i1) = G_ICMP intpred(eq), %n(i32), %zero\n"
    known = "%c:_(i1) = G_CONSTANT i1 true\n"
    arms = "%a:_(i32) = COPY %x(i32)\n", "%b:_(i32) = COPY %y(i32)\n"
    phi = "%r:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2\n"
    out["branch_on_zero_of_poison"] = (diamond(*arms, phi, test.format("nuw ")), diamond(*arms, phi, known), PROVED)
    out["branch_on_zero_of_poison_back"] = (*reversed(out["branch_on_zero_of_poison"][:2]), REFUTED)


def reachability(out):
    """27A17: a contradiction is a proof only where no execution arrives."""
    text = (HEAD + constant("low", "i32", 5) + constant("high", "i32", "{}") + less("ult", "x", "low", "i32") + branch()
            + "bb.1:\n%a:_(i32) = COPY %y(i32)\nG_BR %bb.5\n"
            "bb.2:\n%d:_(i1) = G_ICMP intpred(ugt), %x(i32), %high\n" + branch("%d", 4, 3)
            + "bb.3:\n%b:_(i32) = COPY %y(i32)\nG_BR %bb.5\nbb.4:\n{}G_BR %bb.5\n"
            "bb.5:\n%r:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.3, %e(i32), %bb.4\n" + END)
    old, new = "%e:_(i32) = G_ADD %y, %one\n", "%e:_(i32) = G_SUB %y, %one\n"
    for name, bound, expected in (("unreachable", 10, PROVED), ("reachable", 3, REFUTED)):
        out[f"arm_{name}"] = graph(text.format(bound, old)), graph(text.format(bound, new)), expected


def build():
    out = {}
    for part in (joins, loops, upstream, assertions, poison, reachability):
        part(out)
    return out
