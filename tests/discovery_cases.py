"""MIR pairs for the cases RD03 and RD05 of region-core/tests/test_relfind.py: name -> (old side, new side, expected).

RD03 has a write for each lane of a fixed-length vector under a mask of LLVM lanes. EXEC is the mask of the hardware lanes, and
no generic opcode reads it. RD05 reads one address before and after a store to an address that can be the same.
"""
from flag_cases import PROVED, REFUTED, VALID
import region_fixtures as fx

V, B, P0, P1, P2, P3 = "<2 x i32>", "<2 x i1>", "$vgpr0_vgpr1", "$vgpr2_vgpr3", "$vgpr4_vgpr5", "$vgpr6_vgpr7"
HEAD = f"""bb.0:
%x:_({V}) = COPY {P0}
%y:_({V}) = COPY {P1}
%a:_({V}) = COPY {P2}
%b:_({V}) = COPY {P3}
%o:_(i32) = G_CONSTANT i32 1
%t:_(i32) = G_CONSTANT i32 2
%z:_(i32) = G_CONSTANT i32 0
%one:_({V}) = G_BUILD_VECTOR %o(i32), %o(i32)
%two:_({V}) = G_BUILD_VECTOR %t(i32), %t(i32)
%zero:_({V}) = G_BUILD_VECTOR %z(i32), %z(i32)
%e:_({B}) = G_ICMP intpred(ne), %a({V}), %zero
%m:_({B}) = G_ICMP intpred(ugt), %MASK({V}), %one
%x1:_({V}) = G_ADD %x, %one
"""
# Each lane of %e writes: first x + 1 and then this value + 2.
ONE_MASK = f"""%t0:_({V}) = G_SELECT %e({B}), %x1, %y
%t2:_({V}) = G_ADD %t0, %two
%r:_({V}) = G_SELECT %e({B}), %t2, %x
"""
# The mask %m divides the lanes of %e into two groups, and each group has its own register and its own writes.
TWO_MASKS = f"""%true:_(i1) = G_CONSTANT i1 true
%all:_({B}) = G_BUILD_VECTOR %true(i1), %true(i1)
%n:_({B}) = G_XOR %m, %all
%em:_({B}) = G_AND %e, %m
%en:_({B}) = G_AND %e, %n
%u:_({V}) = G_SELECT %em({B}), %x1, %y
%w:_({V}) = G_SELECT %en({B}), %x1, %y
%w2:_({V}) = G_ADD %w, %two
%q:_({V}) = G_SELECT %en({B}), %w2, %x
%u2:_({V}) = G_ADD %u, %two
%r:_({V}) = G_SELECT %em({B}), %u2, %q
"""
SPACE = "(s32), addrspace 1)"
ENTRY = f"%a:_(p1) = COPY {P0}\n%q:_(p1) = COPY {P1}\n%v:_(i32) = COPY $vgpr4\n"
STORE = f"G_STORE %v(i32), %a(p1) :: (store {SPACE}\n"
END = "$vgpr0 = COPY %r(i32)\nS_ENDPGM 0, implicit $vgpr0"


def load(name):
    return f"%{name}:_(i32) = G_LOAD %q(p1) :: (load {SPACE}\n"


def lanes(code, mask="a"):
    """A poison lane of %a makes %e poison, and then both results. A poison lane of %b makes only the result of TWO_MASKS poison."""
    text = HEAD.replace("%MASK", f"%{mask}")
    return fx.number(f"{text}{code}{P0} = COPY %r({V})\nS_ENDPGM 0, implicit {P0}".splitlines())


def slot(code):
    return fx.number(f"bb.0:\n{ENTRY}{code}{END}".splitlines())


def masks():
    """RD03."""
    old, new = lanes(ONE_MASK), lanes(TWO_MASKS)
    wrong = lanes(TWO_MASKS.replace(f"%q:_({V}) = G_SELECT %en", f"%q:_({V}) = G_SELECT %n"))
    free = lanes(ONE_MASK, "b"), lanes(TWO_MASKS, "b")
    overflow = f"%p:_({V}) = nuw G_ADD %b, %one\n"
    risky = HEAD.replace("%MASK", "%p").replace("%m:", overflow + "%m:")
    changed = fx.number(f"{risky}{TWO_MASKS}{P0} = COPY %r({V})\nS_ENDPGM 0, implicit {P0}".splitlines())
    return dict(two_masks=(old, new, PROVED), one_mask=(new, old, PROVED), mask_of_other_lanes=(old, wrong, REFUTED),
                mask_can_be_poison=(free[0], changed, REFUTED), no_mask_of_poison=(*free[::-1], PROVED))


def slots():
    """RD05: the target reads the slot before the store, and again after it to see if the value is the same.

    The first two pairs are correct. The memory rules of Phase 2.8 have no step for them: the value of a load is not a fact
    for another load, and both sides must have the same blocks.
    """
    old = slot(STORE + load("r"))
    test = load("p") + STORE + load("c") + "%i:_(i1) = G_ICMP intpred(eq), %c(i32), %p\n"
    kept = slot(load("p") + STORE + "%r:_(i32) = COPY %p(i32)\n")
    blocks = fx.number(f"""bb.0:
successors: %bb.1, %bb.2
{ENTRY}{test}G_BRCOND %i(i1), %bb.1
G_BR %bb.2
bb.1:
successors: %bb.3
G_BR %bb.3
bb.2:
successors: %bb.3
{load("f")}G_BR %bb.3
bb.3:
%r:_(i32) = G_PHI %p(i32), %bb.1, %f(i32), %bb.2
{END}""".splitlines())
    return dict(fallback=(old, slot(test + "%r:_(i32) = G_SELECT %i(i1), %p, %c\n"), VALID), fallback_in_blocks=(old, blocks, VALID),
                no_second_read=(old, kept, REFUTED))
