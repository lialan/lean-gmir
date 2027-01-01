"""MIR pairs for the acceptance cases A01 to A10 of the refinement contract.

Each entry is (source, target). The function model is deterministic, so the
only result here that permits several values is poison: LLVM allows each value
in its place. A pair of one poison and one defined output permits several joint
results, but a set such as {(0,0), (1,1)} needs a choice. tests/RegionSets.lean
has such sets. Nondeterministic opcodes are unsupported here until package C.
"""
import region_fixtures as fx

COUNT = """bb.0:
successors: %bb.1
%0:_(i32) = COPY $sgpr0
%1:_(i32) = G_CONSTANT i32 0
%2:_(i32) = G_CONSTANT i32 {step}
%3:_(i32) = G_CONSTANT i32 15
G_BR %bb.1
bb.1:
successors: %bb.3, %bb.2
%4:_(i32) = G_PHI %0(i32), %bb.0, %7(i32), %bb.2
%5:_(i32) = G_PHI %1(i32), %bb.0, %8(i32), %bb.2
%6:_(i1) = G_ICMP intpred(eq), %4(i32), %1
G_BRCOND %6(i1), %bb.3
G_BR %bb.2
bb.2:
successors: %bb.1
%7:_(i32) = G_ADD %4, %2
%9:_(i32) = G_AND %4, %3
%8:_(i32) = G_ADD %5, %9
G_BR %bb.1
bb.3:
$sgpr0 = COPY %5(i32)
S_ENDPGM 0, implicit $sgpr0"""

# The exit exists, but no input reaches it.
FOREVER = """bb.0:
successors: %bb.1
%0:_(i32) = COPY $sgpr0
%1:_(i32) = G_CONSTANT i32 0
%2:_(i1) = G_CONSTANT i1 {leave}
G_BR %bb.1
bb.1:
successors: %bb.2, %bb.1
G_BRCOND %2(i1), %bb.2
G_BR %bb.1
bb.2:
$sgpr0 = COPY %1(i32)
S_ENDPGM 0, implicit $sgpr0"""

BRANCH = """bb.0:
successors: %bb.2, %bb.1
%0:_(i32) = COPY $sgpr0
%1:_(i32) = G_CONSTANT i32 {shift}
%2:_(i32) = G_SHL %0, %1
%3:_(i1) = G_ICMP intpred(eq), %2(i32), %1
G_BRCOND %3(i1), %bb.2
G_BR %bb.1
bb.1:
successors: %bb.2
G_BR %bb.2
bb.2:
$sgpr0 = COPY %0(i32)
S_ENDPGM 0, implicit $sgpr0"""


# No instruction reads $vgpr0. One path writes it, and the return shows its entry value on the other path.
KEPT = """bb.0:
successors: %bb.3, %bb.1
%0:_(i32) = COPY $sgpr0
%1:_(i32) = G_CONSTANT i32 0
%2:_(i1) = G_CONSTANT i1 {leave}
%3:_(i1) = G_ICMP intpred(eq), %0(i32), %1
G_BRCOND %3(i1), %bb.3
G_BR %bb.1
bb.1:
successors: %bb.2
{extra}$vgpr0 = COPY %{value}(i32)
G_BR %bb.2
bb.2:
{wait}
bb.3:
S_ENDPGM 0, implicit $vgpr0"""
WAIT = "successors: %bb.3, %bb.2\nG_BRCOND %2(i1), %bb.3\nG_BR %bb.2"

# The entry block is a loop, and its phi has no value when the function starts.
ENTRY_PHI = """bb.0:
successors: %bb.1, %bb.0
%0:_(i1) = G_PHI %1(i1), %bb.0
%1:_(i1) = G_CONSTANT i1 true
{unused}G_BRCOND %0(i1), %bb.1
G_BR %bb.0
bb.1:
S_ENDPGM 0, implicit %1(i1)"""


# The target has an instruction that the source does not have. It has no use, but
# it moves the position of each later instruction. The return reads a virtual register.
DEAD = """%0:_(i32) = COPY $vgpr0
%1:_(i32) = G_CONSTANT i32 255
%2:_(i32) = G_CONSTANT i32 {mask}
{dead}%3:_(i32) = G_AND %0, %1
%4:_(i32) = G_AND %{from}, %2
{leave}"""
UNUSED = "%5:_(i32) = G_CONSTANT i32 77\n"
VIRTUAL = "S_ENDPGM 0, implicit %4(i32)"
PHYSICAL = "$vgpr0 = COPY %4(i32)\nS_ENDPGM 0, implicit $vgpr0"


# The definition and the copy that reads it, in the block of the return.
ORDERED = ["%0:_(i32) = G_CONSTANT i32 {value}", "$vgpr0 = COPY %0(i32)"]
# The definition is in a block that only some of the paths run.
SIDE = """bb.0:
successors: %bb.2, %bb.1
%2:_(i32) = COPY $vgpr0
%3:_(i1) = G_ICMP intpred(eq), %2(i32), %2
G_BRCOND %3(i1), %bb.2
G_BR %bb.1
bb.1:
successors: %bb.2
%0:_(i32) = G_CONSTANT i32 1
G_BR %bb.2
bb.2:
$vgpr0 = COPY %0(i32)
{unused}S_ENDPGM 0, implicit $vgpr0"""


def constant(valid=True, unused="", value=1, blocks=1):
    """Return one constant in $vgpr0. Without `valid` the copy comes before the definition that it reads."""
    body = [s.replace("{value}", str(value)) for s in (ORDERED if valid else ORDERED[::-1])]
    start = ["bb.0:", "successors: %bb.1", "G_BR %bb.1", "bb.1:"] if blocks == 2 else ["bb.0:"]
    return [*start, *body, *unused.splitlines(), "S_ENDPGM 0, implicit $vgpr0"]


def dead(unused="", mask=15, source=3, leave=VIRTUAL):
    return ["bb.0:", *lines(DEAD, mask=mask, dead=unused, leave=leave, **{"from": source})]


def kept(leave="true", extra="", value=0, wait="successors: %bb.3\nG_BR %bb.3"):
    return lines(KEPT, leave=leave, extra=extra, value=value, wait=wait)


def lines(text, **values):
    for key, value in values.items():
        text = text.replace("{" + key + "}", str(value))
    return text.splitlines()


def straight(code, outputs="%r"):
    return fx.block(code, outputs)


POISON = "%r = G_SHL %x, #32"          # An oversized shift is poison for each input.
JOINT = "%b = G_AND %x, #1\n%r = G_SHL {}\n%c = {}"
PAIR = "%b = G_AND %x, #1\n%c = {}\n%r = G_OR %b, #0"


def build():
    """Name to (source, target)."""
    zero, one = (straight(f"%r = G_AND %x, #0\n%s = G_ADD %r, #{k}", "%s") for k in (0, 1))
    poison = straight(POISON)
    cases = dict(
        # A01, A02: the source allows each value, the target returns one of them.
        a01_narrowing=(poison, zero),
        a02_expansion=(zero, poison),
        # A03: the same behaviors, computed in two ways.
        a03_identical=(poison, straight("%r = G_SHL %x, #33")),
        a03_identical_back=(straight("%r = G_SHL %x, #33"), poison),
        # A04: disjoint results.
        a04_disjoint=(zero, one),
        a04_disjoint_back=(one, zero),
        # A05: each output alone takes the values 0 and 1 on both sides. The joint result differs.
        a05_correlated=(straight(PAIR.format("G_AND %x, #1"), "%r %c"),
                        straight(PAIR.format("G_XOR %b, #1"), "%r %c")),
        # A05: the source permits (any value, x & 1). Only the second output decides the second pair.
        a05_joint_narrowing=(straight(JOINT.format("%x, #32", "G_AND %x, #1"), "%r %c"),
                             straight(JOINT.format("%x, #0", "G_AND %x, #1"), "%r %c")),
        a05_joint_expansion=(straight(JOINT.format("%x, #32", "G_AND %x, #1"), "%r %c"),
                             straight(JOINT.format("%x, #0", "G_XOR %b, #1"), "%r %c")),
        # One side has a dead instruction, so the register numbers of the two sides differ.
        dead_proved=(dead(), dead(UNUSED)),
        dead_proved_back=(dead(UNUSED), dead()),
        dead_changed=(dead(), dead(UNUSED, source=0)),
        dead_refuted=(dead(), dead(UNUSED, mask=14)),
        dead_physical=(dead(leave=PHYSICAL), dead(UNUSED, source=0, leave=PHYSICAL)),
        # The definition comes before the copy here. The invalid pairs below have the other order.
        dead_constant=(constant(unused=UNUSED), constant()),
        # A06: new undefined behavior, by a division and by a branch on poison.
        a06_division=(straight("%r = G_ADD %x, #0"), straight("%d = G_UDIV %x, %y\n%r = G_ADD %x, #0")),
        a06_branch=(lines(BRANCH, shift=1), lines(BRANCH, shift=32)),
        # A07: the counter step is 0 in the target, and the accumulator still changes.
        a07_diverges=(lines(COUNT, step=-1), lines(COUNT, step=0)),
        a07_removed=(lines(COUNT, step=0), lines(COUNT, step=-1)),
        # A08: the target has no normal return at all.
        a08_undefined=(straight("%r = G_ADD %x, #0"), straight("%d = G_UDIV %x, #0\n%r = G_ADD %x, #0")),
        a08_forever=(lines(FOREVER, leave="true"), lines(FOREVER, leave="false")),
        # A09: source UB allows the target. Dead poison is not UB, in both directions.
        a09_source_ub=(straight("%d = G_UDIV %x, #0\n%r = G_ADD %x, #0"), straight("%r = G_ADD %x, #0")),
        a09_any_result=(straight("%d = G_UDIV %x, #0\n%r = G_ADD %x, #0"), straight("%r = G_ADD %x, #1")),
        a09_dead_poison=(straight("%p = G_SHL %x, #32\n%r = G_ADD %x, #0"), straight("%r = G_ADD %x, #0")),
        a09_dead_poison_back=(straight("%r = G_ADD %x, #0"), straight("%p = G_SHL %x, #32\n%r = G_ADD %x, #0")),
        a09_poison_is_not_ub=(poison, straight("%d = G_UDIV %x, #0\n" + POISON)),
        # The entry value of $vgpr0 is an input that only the return reads.
        kept_proved=(kept(), kept(extra="%5:_(i32) = G_OR %0, %1\n", value=5)),
        kept_refuted=(kept(), kept(value=1)),
        kept_undefined=(kept(), kept(extra="%5:_(i32) = G_UDIV %0, %1\n")),
        kept_diverges=(kept(wait=WAIT), kept(leave="false", wait=WAIT)),
        # No decision. The step 1 loop stops after 2^32 - n steps: a long run is not a divergence.
        open_slow=(lines(COUNT, step=-1), lines(COUNT, step=1)),
        # Two uses of one G_IMPLICIT_DEF can read two values, and the pair is correct in each reading.
        open_choice=tuple(fx.block(mask + "%u = G_IMPLICIT_DEF\n%t = G_XOR %b, %u\n%r = G_XOR %t, %u", "%r") for mask in (
            "%a = G_AND %x, #255\n%b = G_AND %a, #15\n", "%b = G_AND %x, #15\n")),
        invalid_block=(lines(COUNT, step=-1),
                       [s.replace("%bb.3\n", "%bb.9\n") if "BRCOND" not in s else s.replace("%bb.3", "%bb.9")
                        for s in lines(COUNT, step=-1)]),
        # The copy to the physical register reads a value that does not exist yet, or not on each path.
        invalid_order=(constant(False, UNUSED), constant(False)),
        invalid_order_in_block=(constant(False, UNUSED, blocks=2), constant(False, blocks=2)),
        invalid_order_in_target=(constant(), constant(False)),
        invalid_entry_phi=(lines(ENTRY_PHI, unused=UNUSED), lines(ENTRY_PHI, unused="")),
        invalid_path=(lines(SIDE, unused=UNUSED), lines(SIDE, unused="")))
    return cases
