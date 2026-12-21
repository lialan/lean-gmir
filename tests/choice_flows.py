"""MIR pairs with nondeterministic values at 32 bits, for the function pipeline (C02, C04 to C06, C10, C12 to C19).

Each entry is (source, target, expected). In a PROVED pair the choices are the same on both sides, and the
regions around them change. So each proof has a step for each choice, and the choice crosses the regions,
the blocks or the loop iterations. In a REFUTED pair one target execution has a result that no source
execution allows.
"""
import region_fixtures as fx

# OPEN is a wrong pair whose source has a 32-bit choice. `refutes` examines every source choice, so the pair
# gets no verdict. choice_cases.py has the same transformations at 2 bits, with a refutation.
PROVED, REFUTED, OPEN = "PROVED", "REFUTED", "OPEN"

# One frozen value, read in both arms and after the merge. The poison input makes the choice visible.
DIAMOND = """bb.0:
successors: %bb.1, %bb.2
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
    return fx.number(["bb.0:", *entry, *code.strip().splitlines(),
                      *(f"$vgpr{k} = COPY {v}(i32)" for k, v in enumerate(outputs)),
                      "S_ENDPGM 0" + "".join(f", implicit $vgpr{k}" for k in range(len(outputs)))])


def regions(k, define=FREEZE, second="%f"):
    """Two changed regions that read the choice, with an unchanged instruction between them, and both observed."""
    low = ("%b:_(i32) = G_UDIV {}, %two\n", "%b:_(i32) = G_LSHR {}, %one(i32)\n")[k].format(second)
    return block(define + TWICE[k] + "%k:_(i32) = G_XOR %a, %y\n" + low + "%s:_(i32) = G_ADD %b, %k", "%k", "%s")


def build():
    """Name to (source, target, expected)."""
    undefined = "%f:_(i32) = G_IMPLICIT_DEF\n"
    narrow = "%n:_(i16) = G_TRUNC %x(i32)\n"
    anyext, zext = (narrow + f"%f:_(i32) = {op} %n(i16)\n" for op in ("G_ANYEXT", "G_ZEXT"))
    second = "%g:_(i32) = G_FREEZE %x\n"
    each = block(undefined + TWICE[0], "%a"), block(undefined + TWICE[1], "%a")
    apart = "%g:_(i32) = G_ANYEXT %n(i16)\n"
    return dict(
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
