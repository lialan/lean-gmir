"""MIR pairs for composition across regions, loops with memory, and effects that nothing can cross (28D05 to 28D07).

Each entry is (source, target, expectation), and the expectations were written before the first run. One of them changed
after it: `copy_then_load_tested` is correct and OPEN. The proof has one case for equal ranges and one for ranges without a
common byte, and no single relation at the next block says what both cases know. OPEN means that the function must get no verdict. The short forms are those of bulk_cases.py and load_cases.py.
"""
import re

import bulk_cases
from flag_cases import OPEN, PROVED, REFUTED
from form_cases import DIAMOND
from store_cases import ANY, PATH

# Three regions one after the other: a read, an operation and a write.
CHAIN = """bb.0:
{read}
G_BR %bb.1
bb.1:
{compute}
G_BR %bb.2
bb.2:
{write}
ret"""
# The test comes before each execution of the block 2, so the number of executions can be 0.
COUNT = """bb.0:
%o = 0
%one = 1
%two = 2
{before}
G_BR %bb.1
bb.1:
%j:_(i32) = G_PHI %o(i32), %bb.0, %l1(i32), %bb.2
%i:_(i1) = G_ICMP intpred(ult), %j(i32), %last
G_BRCOND %i(i1), %bb.2
G_BR %bb.3
bb.2:
{inside}
%l1:_(i32) = G_ADD %j, %one
G_BR %bb.1
bb.3:
{after}
ret"""
# %a = p + 4 * j. With at most 3 executions, only the 12 bytes at p are in use.
ELEMENT = "%w:_(i64) = G_ZEXT %j(i32)\n%k:_(i64) = G_SHL %w, %two(i32)\n%a:_(p1) = G_PTR_ADD %p, %k(i64)\n%v = load i32 %a\n"
UPDATE = ELEMENT + "%u:_(i32) = G_ADD %v, %x\nstore i32 %u, %a\n"


def count(last, inside, before="", after=""):
    limit = f"%last = {last}" if type(last) is int else last
    return COUNT.format(before=limit + "\n" + before, inside=inside, after=after)


def bounded(most):
    """The number of executions is the smaller one of the input %n and `most`."""
    return f"%most = {most}\n%last:_(i32) = G_UMIN %n, %most"


# Between the store and the load, each of these can change the byte or can make it visible. Name: (text, reason).
BARRIERS = {
    "fence": ("G_FENCE 5, 1", "unmodeled-memory-opcode"),
    "volatile_load": ("%e = load i32 %q, volatile", "volatile-effect"),
    "volatile_store": ("store i32 %y, %q, volatile", "volatile-effect"),
    "atomic_load": ("%e:_(i32) = G_LOAD %q(p1) :: (load acquire (s32), addrspace 1)", "atomic-effect"),
    "atomic_store": ("G_STORE %y(i32), %q(p1) :: (store release (s32), addrspace 1)", "atomic-effect"),
    "atomic_rmw": ("%e:_(i32) = G_ATOMICRMW_ADD %q(p1), %y :: (load store seq_cst (s32), addrspace 1)", "unmodeled-memory-opcode"),
    "atomic_exchange": ("%e:_(i32) = G_ATOMIC_CMPXCHG %q(p1), %y, %x :: (load store acq_rel acquire (s32), addrspace 1)",
                        "unmodeled-memory-opcode"),
    "barrier": ("G_INTRINSIC_CONVERGENT_W_SIDE_EFFECTS intrinsic(@llvm.amdgcn.s.barrier)", "unmodeled-effect"),
    "unknown_intrinsic": ("G_INTRINSIC_W_SIDE_EFFECTS intrinsic(@llvm.amdgcn.s.dcache.inv)", "unmodeled-effect"),
    "assembly": ("INLINEASM &\"\", 1 /* sideeffect attdialect */", "unmodeled-effect"),
    "call": ("%f7:_(p0) = G_CONSTANT i64 4096\n$sgpr30_sgpr31 = G_SI_CALL %f7(p0), 0, csr_amdgpu", "unmodeled-effect"),
    "clobber": ("INLINEASM &\"\", 25 /* sideeffect mayload maystore attdialect */", "unmodeled-effect"),
    "copy_volatile": ("copy 4 %q, %p, volatile", "volatile-effect"),
    "copy_length": ("%n1:_(i64) = G_ZEXT %n(i32)\ncopy %n1 %q, %p", "unmodeled-bulk-operation"),
    "space": ("%b7:_(p2) = G_INTTOPTR %y(i32)\nG_STORE %y(i32), %b7(p2) :: (store (s32), addrspace 2)", "unmodeled-address-space"),
    "no_operand": ("G_STORE %y(i32), %q(p1)", "missing-memory-operand"),
}

# An atomic access has a model with one thread. So a pair that keeps each access, its order and its attributes has a proof.
MODELED = "atomic_load", "atomic_store", "atomic_rmw", "atomic_exchange"


def build():
    found = {}

    def pair(name, old, new, expected, result="%x", ty="i32"):
        framed = any(re.search(r"%[st]\b", x) for x in (old, new, result or ""))
        found[name] = bulk_cases.lines(old, result, ty, framed), bulk_cases.lines(new, result, ty, framed), expected

    # 28D05: the function returns %x on both sides. Only the memory tells the difference.
    wide, small = "%a = zload i32 s8 %p\n%b = and i32 %a, 255", "%b = zload i32 s8 %p"
    compute, write = "%sum1:_(i32) = G_ADD %b, %x", "store i32 %sum1, %q"
    byte = "\n%d = %q + 2\n%z1 = 0 i8\nstore i8 %z1, %d"
    pair("chain", CHAIN.format(read=wide, compute=compute, write=write), CHAIN.format(read=small, compute=compute, write=write), PROVED)
    pair("chain_mask_later", CHAIN.format(read="%a = zload i32 s8 %p", compute="%b = and i32 %a, 255\n" + compute, write=write),
         CHAIN.format(read=small, compute=compute, write=write), PROVED)
    pair("chain_byte", CHAIN.format(read=wide, compute=compute, write=write),
         CHAIN.format(read=small, compute=compute, write=write + byte), REFUTED)
    pair("chain_value", CHAIN.format(read=wide, compute=compute, write=write),
         CHAIN.format(read=small, compute=compute.replace("G_ADD", "G_SUB"), write=write), REFUTED)
    pair("chain_none", CHAIN.format(read=wide, compute=compute, write=write), CHAIN.format(read=small, compute=compute, write=""), REFUTED)

    def diamond(mask, more=""):
        one = ("%b1 = and i32 %a, 255\n" if mask else "") + f"%sum1:_(i32) = G_ADD %{'b1' if mask else 'a'}, %x"
        return DIAMOND.format(before="%a = zload i32 s8 %p", one=one, two="%sum2:_(i32) = G_SUB %a, %x",
                              phi="%m:_(i32) = G_PHI %sum1(i32), %bb.1, %sum2(i32), %bb.2", after="store i32 %m, %q" + more)
    pair("diamond", diamond(True), diamond(False), PROVED)
    pair("diamond_byte", diamond(True), diamond(False, byte), REFUTED)
    # A copy in one region and a use of its bytes in another one.
    copied = "copy 8 %p, %q, align 4 4"
    other = "store i32 %y, %l"
    local, apart = "copy 8 %l, %q, align 4 4", "store i32 %y, %z"
    pair("copy_then_load", PATH.format(before=ANY + local, inside=apart, after="%r = load i32 %l"),
         PATH.format(before=ANY + local, inside=apart, after="%r = load i32 %q"), PROVED, "%r")
    pair("copy_then_load_tested", PATH.format(before=ANY + copied, inside=other, after="%r = load i32 %p"),
         PATH.format(before=ANY + copied, inside=other, after="%r = load i32 %q"), OPEN, "%r")
    pair("copy_then_load_wrong", PATH.format(before=ANY + copied, inside=other, after="%e1 = %p + 4\n%r = load i32 %e1"),
         PATH.format(before=ANY + copied, inside=other, after="%r = load i32 %q"), REFUTED, "%r")
    fill = "%b = trunc i8 %x\nfill 8 %b, %p, align 4"
    pair("fill_then_load", PATH.format(before=ANY + fill, inside=other, after="%e1 = %p + 3\n%r = load i8 %e1"),
         PATH.format(before=ANY + fill, inside=other, after="%r:_(i8) = COPY %b"), PROVED, "%r", "i8")

    # 28D06: each execution changes one element and reads it back. The new side uses the value and not the load.
    again, known = UPDATE + "%c1 = load i32 %a\nstore i32 %c1, %l", UPDATE + "store i32 %u, %l"
    for name, last in dict(none=0, one=1, three=3, bounded=bounded(3)).items():
        pair(f"loop_{name}", count(last, again), count(last, known), PROVED)
    pair("loop_after", count(3, again, after="%r = load i32 %l"), count(3, known, after="%r = load i32 %l"), PROVED, "%r")
    pair("loop_none_one", count(0, again), count(1, known), REFUTED)
    pair("loop_one_none", count(1, again), count(0, known), REFUTED)
    pair("loop_one_less", count(3, again), count(2, known), REFUTED)
    pair("loop_one_more", count(3, again), count(4, known), REFUTED)
    pair("loop_bounded_less", count(bounded(3), again), count(bounded(2), known), REFUTED)
    pair("loop_bounded_more", count(bounded(3), again), count(bounded(4), known), REFUTED)
    pair("loop_other_value", count(3, again), count(3, known.replace("store i32 %u, %l", "store i32 %v, %l")), REFUTED)
    pair("loop_other_element", count(3, again), count(3, known.replace("store i32 %u, %a", "%h = %a + 4\nstore i32 %u, %h")), REFUTED)
    # A copy of a fixed length in each execution.
    move = "%w:_(i64) = G_ZEXT %j(i32)\n%k:_(i64) = G_SHL %w, %two(i32)\n%a:_(p1) = G_PTR_ADD %p, %k(i64)\n"
    pair("loop_copy", count(2, move + "copy 4 %a, %l, align 4 4"), count(2, move + "%v = load i32 %l\nstore i32 %v, %a"), PROVED)

    # 28D07: no value goes past the effect, and no effect is deleted.
    for name, (text, _) in BARRIERS.items():
        pair(f"past_{name}", f"store i32 %x, %p\n{text}\n%r = load i32 %p", f"store i32 %x, %p\n{text}\n%r:_(i32) = COPY %x", OPEN, "%r")
        pair(f"gone_{name}", f"store i32 %x, %p\n{text}", "store i32 %x, %p", OPEN)
        pair(f"kept_{name}", f"store i32 %x, %p\n{text}", f"store i32 %x, %p\n%a = %p + 0\n{text}", PROVED if name in MODELED else OPEN)
    return found


ID = {
    "28D05": ("chain*", "diamond*", "copy_then_*", "fill_then_*"),
    "28D06": ("loop_*",),
    "28D07": ("past_*", "gone_*", "kept_*")}
