"""MIR pairs with nondeterministic values at 32 bits, for the function pipeline.

Each entry is (source, target, expected). In the first PROVED pairs the choices are the same on both sides,
and the regions around them change. So each proof has a step for each choice, and the choice crosses the
regions, the blocks or the loop iterations. In the pairs of `changed` the choices themselves change, so the
proof plans each source choice. In a REFUTED pair one target execution has a result that no source execution
allows.

Each function declares its live-in registers, so the machine verifier of LLVM accepts the snapshots
(class `Verifier` in test_choice_production.py).
"""
import region_fixtures as fx

# OPEN is a wrong pair whose source has a 32-bit choice. `refutes` examines every source choice, so the pair
# gets no verdict. choice_cases.py has the same transformations at 2 bits, with a refutation.
PROVED, REFUTED, OPEN = "PROVED", "REFUTED", "OPEN"

# One frozen value, read in both arms and after the merge. The poison input makes the choice visible.
DIAMOND = """bb.0:
successors: %bb.1, %bb.2
liveins: $vgpr0, $vgpr1
%x:_(i32) = COPY $vgpr0
%y:_(i32) = COPY $vgpr1
%zero:_(i32) = G_CONSTANT i32 0
%one:_(i32) = G_CONSTANT i32 1
%two:_(i32) = G_CONSTANT i32 2
{define}%c:_(i1) = G_ICMP intpred(eq), %y(i32), %zero
G_BRCOND %c(i1), %bb.1
G_BR %bb.2
bb.1:
successors: %bb.3
{left}G_BR %bb.3
bb.2:
successors: %bb.3
{right}G_BR %bb.3
bb.3:
%p:_(i32) = G_PHI %a(i32), %bb.1, %b(i32), %bb.2
%r:_(i32) = G_XOR %p, %f
$vgpr0 = COPY %r(i32)
S_ENDPGM 0, implicit $vgpr0"""
FREEZE = "%f:_(i32) = G_FREEZE %x\n"
TWICE = "%a:_(i32) = G_MUL %f, %two\n", "%a:_(i32) = G_SHL %f, %one(i32)\n"
HALF = "%b:_(i32) = G_UDIV %f, %two\n", "%b:_(i32) = G_LSHR %f, %one(i32)\n"

# The body runs again, so each iteration has its own choice.
LOOP = """bb.0:
successors: %bb.1
liveins: $vgpr0, $vgpr1
%x:_(i32) = COPY $vgpr0
%y:_(i32) = COPY $vgpr1
%zero:_(i32) = G_CONSTANT i32 0
%one:_(i32) = G_CONSTANT i32 1
%two:_(i32) = G_CONSTANT i32 2
{before}G_BR %bb.1
bb.1:
successors: %bb.2, %bb.1
%n:_(i32) = G_PHI %y(i32), %bb.0, %m(i32), %bb.1
%acc:_(i32) = G_PHI %zero(i32), %bb.0, %sum(i32), %bb.1
{inside}{twice}%sum:_(i32) = G_XOR %acc, %a
%m:_(i32) = G_LSHR %n, %one(i32)
%c:_(i1) = G_ICMP intpred(eq), %m(i32), %zero
G_BRCOND %c(i1), %bb.2
G_BR %bb.1
bb.2:
$vgpr0 = COPY %sum(i32)
S_ENDPGM 0, implicit $vgpr0"""


def diamond(k, define=FREEZE):
    return fx.number(DIAMOND.format(define=define, left=TWICE[k], right=HALF[k]).splitlines())


def loop(k, before="", inside=FREEZE):
    return fx.number(LOOP.format(before=before, inside=inside, twice=TWICE[k]).splitlines())


def block(code, *outputs):
    entry = ["%x:_(i32) = COPY $vgpr0", "%y:_(i32) = COPY $vgpr1", "%zero:_(i32) = G_CONSTANT i32 0",
             "%one:_(i32) = G_CONSTANT i32 1", "%two:_(i32) = G_CONSTANT i32 2"]
    return fx.number(["bb.0:", "liveins: $vgpr0, $vgpr1", *entry, *code.strip().splitlines(),
                      *(f"$vgpr{k} = COPY {v}(i32)" for k, v in enumerate(outputs)),
                      "S_ENDPGM 0" + "".join(f", implicit $vgpr{k}" for k in range(len(outputs)))])


def regions(k, define=FREEZE, second="%f"):
    """Two changed regions that read the choice, with an unchanged instruction between them, and both observed."""
    low = ("%b:_(i32) = G_UDIV {}, %two\n", "%b:_(i32) = G_LSHR {}, %one(i32)\n")[k].format(second)
    return block(define + TWICE[k] + "%k:_(i32) = G_XOR %a, %y\n" + low + "%s:_(i32) = G_ADD %b, %k", "%k", "%s")


def changed():
    """Pairs with a changed choice. The first part of a name is the acceptance case."""
    second, narrow = "%g:_(i32) = G_FREEZE %x\n", "%n:_(i16) = G_TRUNC %x(i32)\n"
    anyext, zext, sext = (narrow + f"%f:_(i32) = {op} %n(i16)\n" for op in ("G_ANYEXT", "G_ZEXT", "G_SEXT"))
    low = "%k:_(i32) = G_CONSTANT i32 65535\n"
    zero = block("%r:_(i32) = COPY %zero(i32)", "%r")
    same, apart = block(FREEZE + "%r:_(i32) = G_XOR %f, %f", "%r"), block(FREEZE + second + "%r:_(i32) = G_XOR %f, %g", "%r")
    undefined, use = "%f:_(i32) = G_IMPLICIT_DEF\n", "%u:vgpr_32(i32) = IMPLICIT_DEF\n"
    twice = use + "%f:_(i32) = G_FREEZE %u\n" + second.replace("%x", "%u")
    each = "%a:_(i32) = G_ADD %f, %y\n"
    return dict(
        c01_constant=(block("%f:_(i32) = G_FREEZE %two\n", "%f"), block("", "%two"), PROVED),
        c01_constant_back=(block("", "%two"), block("%f:_(i32) = G_FREEZE %two\n", "%f"), PROVED),
        c02_poison_to_choice=(block("", "%x"), block(FREEZE, "%f"), PROVED),
        c03_correlated=(same, zero, PROVED),
        c03_correlated_back=(zero, same, PROVED),
        c04_two_choices_back=(apart, zero, PROVED),
        c04_one_choice=(apart, same, PROVED),
        # The choice changes before the branch, and both arms and the merge read it.
        c05_changed=(diamond(0, anyext), diamond(1, zext), PROVED),
        c06_each_undefined=(loop(0, use, "%f:_(i32) = G_FREEZE %u\n"), loop(1, "", "%f:_(i32) = G_FREEZE %y\n"), PROVED),
        c07_sext=(block(anyext, "%f"), block(sext, "%f"), PROVED),
        c08_round_trip=(block(anyext + "%t:_(i16) = G_TRUNC %f(i32)\n%r:_(i32) = G_ZEXT %t(i16)", "%r"),
                        block(narrow + "%r:_(i32) = G_ZEXT %n(i16)", "%r"), PROVED),
        c08_round_trip_back=(block(narrow + "%r:_(i32) = G_ZEXT %n(i16)", "%r"),
                             block(anyext + "%t:_(i16) = G_TRUNC %f(i32)\n%r:_(i32) = G_ZEXT %t(i16)", "%r"), PROVED),
        c09_zext_wide=(block(anyext + TWICE[0], "%a", "%f"), block(zext + TWICE[1], "%a", "%f"), PROVED),
        c11_masked_wide=(block(low + zext + "%r:_(i32) = G_AND %f, %k", "%r"),
                    block(low + anyext + "%r:_(i32) = G_AND %f, %k", "%r"), PROVED),
        c11_masked_back_wide=(block(low + anyext + "%r:_(i32) = G_AND %f, %k", "%r"),
                         block(low + zext + "%r:_(i32) = G_AND %f, %k", "%r"), PROVED),
        c13_narrow_wide=(block(undefined + each, "%a"), block("%a:_(i32) = COPY %y(i32)", "%a"), PROVED),
        c15_merge_wide=(block(FREEZE + second, "%f", "%g"), block(FREEZE, "%f", "%f"), PROVED),
        c15_each_use=(block(twice, "%f", "%g"), block(use + "%f:_(i32) = G_FREEZE %u\n", "%f", "%f"), PROVED),
        # The region alone is wrong for a poison %f, and the freeze makes %f defined. So the region has a
        # counterexample, and the theorem uses another statement.
        c16_defined=(block(FREEZE, "%f", "%zero"), block(FREEZE + "%r:_(i32) = G_XOR %f, %f", "%f", "%r"), PROVED),
        # The choice changes in the first block, and two other blocks read it in changed regions.
        c17_changed=(diamond(0, anyext), diamond(1, sext), PROVED),
        # The changed choice and two changed regions, with an unchanged instruction between them. Both are observed.
        c18_changed=(regions(0, anyext), regions(1, zext), PROVED),
        c18_changed_joint=(regions(0, FREEZE + second, "%g"), regions(1), PROVED))


def build():
    """Name to (source, target, expected)."""
    undefined = "%f:_(i32) = G_IMPLICIT_DEF\n"
    narrow = "%n:_(i16) = G_TRUNC %x(i32)\n"
    anyext, zext = (narrow + f"%f:_(i32) = {op} %n(i16)\n" for op in ("G_ANYEXT", "G_ZEXT"))
    second = "%g:_(i32) = G_FREEZE %x\n"
    each = block(undefined + TWICE[0], "%a"), block(undefined + TWICE[1], "%a")
    apart = "%g:_(i32) = G_ANYEXT %n(i16)\n"
    # Both results of one instruction read the choice (M01). The two changed regions stand after it.
    pair = "%s:_(i32), %c:_(i1) = G_UADDO %f, %y\n"
    after = ("%a:_(i32) = G_MUL %s, %two\n%e:_(i32) = G_ZEXT %c(i1)\n%b:_(i32) = G_MUL %e, %two",
             "%a:_(i32) = G_SHL %s, %one(i32)\n%e:_(i32) = G_ZEXT %c(i1)\n%b:_(i32) = G_SHL %e, %one(i32)")
    carry = "%b:_(i32) = G_ZEXT %c(i1)"
    compare = "%s:_(i32) = G_ADD %f, %y\n%c:_(i1) = G_ICMP intpred(ult), %s(i32), %y\n"
    use, mixed = "\n%e:_(i32) = G_ADD %d, %y", "\n%r:_(i32) = G_XOR %s, %b"
    borrow = "%s:_(i32), %c:_(i1) = G_USUBO %f, {}\n"
    return changed() | dict(
        d03_choice=(block(FREEZE + pair + after[0], "%a", "%b"), block(FREEZE + pair + after[1], "%a", "%b"), PROVED),
        d03_choice_compared=(block(FREEZE + pair + carry, "%s", "%b"), block(FREEZE + compare + carry, "%s", "%b"), PROVED),
        d03_choice_extended=(block(anyext + pair + carry, "%s", "%b"), block(zext + pair + carry, "%s", "%b"), PROVED),
        # The choice and the instruction change together, so one statement has both.
        d03_choice_mixed=(block(anyext + pair + carry, "%s", "%b"), block(zext + compare + carry, "%s", "%b"), PROVED),
        # The unchanged addition stands between the changed code and the outputs (docs/phase26/choices.md, "Limits").
        d03_choice_merged=(block(FREEZE + second + pair + carry + "\n%d:_(i32) = G_SUB %f, %g" + use, "%s", "%b", "%e"),
                           block(FREEZE + compare + carry + "\n%d:_(i32) = COPY %zero(i32)" + use, "%s", "%b", "%e"), PROVED),
        # The operands are two choices in the old code and one choice in the new code.
        d03_choice_joined=(block(FREEZE + second + borrow.format("%g") + carry + mixed, "%r"),
                           block(FREEZE + borrow.format("%f") + carry + mixed, "%r"), PROVED),
        d03_choice_wrong=(block(FREEZE + pair + carry, "%s", "%b"),
                          block(FREEZE + pair.replace("ADDO", "SUBO") + carry, "%s", "%b"), REFUTED),
        c02_frozen_poison=(block(FREEZE + TWICE[0], "%a"), block(FREEZE + TWICE[1], "%a"), PROVED),
        c05_branches=(diamond(0), diamond(1), PROVED),
        c05_branches_back=(diamond(1), diamond(0), PROVED),
        c06_each_iteration=(loop(0), loop(1), PROVED),
        c06_before_the_loop=(loop(0, FREEZE, ""), loop(1, FREEZE, ""), PROVED),
        c18_extended=(regions(0, anyext), regions(1, anyext), PROVED),
        c13_undefined=(*each, PROVED),
        c17_multi_block=(diamond(0, anyext), diamond(1, anyext), PROVED),
        c18_multi_region=(regions(0), regions(1), PROVED),
        c18_multi_region_back=(regions(1), regions(0), PROVED),
        # The two regions of the target read different choices, so the pair of outputs is new.
        c18_split=(regions(0), regions(1, FREEZE + second, "%g"), OPEN),
        c04_two_choices=(block("%r:_(i32) = COPY %zero(i32)", "%r"),
                         block(FREEZE + second + "%r:_(i32) = G_XOR %f, %g", "%r"), REFUTED),
        c10_high_bits=(block(zext, "%f"), block(anyext, "%f"), REFUTED),
        c12_two_extensions=(block("%r:_(i32) = COPY %zero(i32)", "%r"),
                            block(anyext + apart + "%r:_(i32) = G_XOR %f, %g", "%r"), REFUTED),
        c13_not_zero_wide=(block("%r:_(i32) = COPY %zero(i32)", "%r"), block(undefined, "%f"), REFUTED),
        c19_frozen_input=(block(FREEZE + TWICE[0], "%a"), block(FREEZE + "%a:_(i32) = G_ADD %f, %one\n", "%a"), REFUTED),
        c19_branch=(diamond(0), fx.number(DIAMOND.format(define=FREEZE + second, left=TWICE[1].replace("%f", "%g"),
                                                         right=HALF[1]).splitlines()), OPEN),
    )
