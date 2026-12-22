"""Pairs with many pieces, 128-bit chains, partial liveness and the constant fold barrier (Phase 2.7, 27B13 to 27B15).

`build()` maps a name to (old body, new body, expected verdict), as bit_cases.py does. The pairs with two results of
Phase 2.6 are in test_multi_result.py, and the real Legalizer functions are in legalizer_cases.py.

The barrier pairs are about the value of G_CONSTANT_FOLD_BARRIER only. LLVM gives it "no other semantics"
(GenericOpcode.md). The same document says that combines should not look through it. A proof of `barrier_removed` does
not permit a pass to remove a barrier.
"""
from bit_cases import function, ins, outs


def pieces(name, count, ty):
    return ", ".join(f"%{name}{k}:_({ty})" for k in range(count))


def uses(name, order, ty):
    return ", ".join(f"%{name}{k}({ty})" for k in order)


def chain(kind, broken=None):
    """A 128-bit operation as four 32-bit ones. `broken` is the index of the part whose carry input is lost."""
    code = [f"{pieces('a', 4, 'i32')} = G_UNMERGE_VALUES %x(i128)", f"{pieces('b', 4, 'i32')} = G_UNMERGE_VALUES %y(i128)",
            "%zero:_(i1) = G_CONSTANT i1 0", f"%r0:_(i32), %c0:_(i1) = G_U{kind}O %a0, %b0"]
    for k in range(1, 4):
        carry = "%zero" if k == broken else f"%c{k - 1}"
        code.append(f"%r{k}:_(i32), %c{k}:_(i1) = G_U{kind}E %a{k}, %b{k}, {carry}")
    return "\n".join(code)


def build():
    p = {}

    def add(name, want, inputs, old, new, outputs):
        p[name] = function(inputs, old, outputs), function(inputs, new, outputs), want

    # More than eight pieces. Real Legalizer inputs have twelve (test_merge_s96_s8_... in legalize-merge-values.mir).
    for count, part, whole in ((12, 8, 96), (16, 8, 128), (32, 4, 128), (64, 1, 64)):
        ty, all_of, inputs = f"i{part}", f"i{whole}", ins(f"i{whole}")
        order = list(range(count))
        wrong = [*order[:8], order[9], order[8], *order[10:]]
        code = f"{pieces('p', count, ty)} = G_UNMERGE_VALUES %x({all_of})\n%r:_({all_of}) = G_MERGE_VALUES "
        out = outs(("r", all_of))
        add(f"pieces_{count}", "PROVED", inputs, code + uses("p", order, ty), f"%r:_({all_of}) = COPY %x({all_of})", out)
        add(f"pieces_{count}_swapped", "REFUTED", inputs, code + uses("p", order, ty), code + uses("p", wrong, ty), out)
    # Eight and nine pieces: the old limit and the first count above it.
    for count in (8, 9):
        n = f"i{8 * count}"
        cut = f"%t:_({n}) = G_TRUNC %x(i128)\n"
        code = cut + f"{pieces('p', count, 'i8')} = G_UNMERGE_VALUES %t({n})\n%m:_({n}) = G_MERGE_VALUES "
        end = f"\n%r:_(i128) = G_ZEXT %m({n})"
        add(f"pieces_{count}", "PROVED", ins("i128"), code + uses("p", range(count), "i8") + end,
            cut + f"%m:_({n}) = COPY %t({n})" + end, outs(("r", "i128")))

    # 128 bits as four words. The mutants lose one carry or borrow. Each part sees the parts below it.
    wide = ins("i128", "i128")
    for kind in ("ADD", "SUB"):
        name, old = kind.lower(), f"%r:_(i128) = G_{kind} %x, %y"
        join = "\n%r:_(i128) = G_MERGE_VALUES %r0(i32), %r1(i32), %r2(i32), %r3(i32)"
        add(f"{name}_i128", "PROVED", wide, old, chain(kind) + join, outs(("r", "i128")))
        for k in (1, 3):
            add(f"{name}_i128_lost_{k}", "REFUTED", wide, old, chain(kind, k) + join, outs(("r", "i128")))
    swapped = "\n%r:_(i128) = G_MERGE_VALUES %r0(i32), %r1(i32), %r3(i32), %r2(i32)"
    add("add_i128_high_swapped", "REFUTED", wide, "%r:_(i128) = G_ADD %x, %y", chain("ADD") + swapped, outs(("r", "i128")))

    # Partial liveness of a 64-bit addition: only the low word, only the carry, or both.
    # The outputs start at $vgpr8, because $vgpr0 is a part of the input register $vgpr0_vgpr1.
    x64 = ins("i64", "i64")
    whole = "%s:_(i64), %f:_(i1) = G_UADDO %x, %y\n"
    split = ("%a0:_(i32), %a1:_(i32) = G_UNMERGE_VALUES %x(i64)\n%b0:_(i32), %b1:_(i32) = G_UNMERGE_VALUES %y(i64)\n"
             "%l:_(i32), %c:_(i1) = G_UADDO %a0, %b0\n%h:_(i32), %g:_(i1) = G_UADDE %a1, %b1, %c\n")
    low, carry = "%l:_(i32) = G_TRUNC %s(i64)\n", "%o:_(i32) = G_ZEXT %{}(i1)\n"
    add("live_low", "PROVED", x64, whole + low, split, outs(("l", "i32"), at=8))
    add("live_carry", "PROVED", x64, whole + carry.format("f"), split + carry.format("g"), outs(("o", "i32"), at=8))
    add("live_carry_wrong", "REFUTED", x64, whole + carry.format("f"), split + carry.format("c"), outs(("o", "i32"), at=8))
    add("live_both", "PROVED", x64, whole + low + carry.format("f"), split + carry.format("g"),
        outs(("l", "i32"), ("o", "i32"), at=8))
    # Only the second result changes. With a reader that is an error. Without a reader it is none.
    signed = whole.replace("G_UADDO", "G_SADDO")
    add("second_result_live", "REFUTED", x64, whole + low + carry.format("f"), signed + low + carry.format("f"),
        outs(("l", "i32"), ("o", "i32"), at=8))
    add("second_result_dead", "PROVED", x64, whole + low, signed + low, outs(("l", "i32"), at=8))

    # G_SADDE and G_SSUBE: the exact value in 64 bits, and the overflow as the loss of a truncation.
    three = ins("i32", "i32", "i32")
    carry = "%z1:_(i32) = G_CONSTANT i32 1\n%zb:_(i32) = G_AND %z, %z1\n%c:_(i1) = G_TRUNC %zb(i32)\n"
    ends = outs(("r", "i32"), ("e", "i32"))
    for kind in ("ADD", "SUB"):
        old = carry + f"%r:_(i32), %o:_(i1) = G_S{kind}E %x, %y, %c\n%e:_(i32) = G_ZEXT %o(i1)"
        exact = (carry + "%a:_(i64) = G_{0}EXT %x(i32)\n%b:_(i64) = G_{0}EXT %y(i32)\n%d:_(i64) = G_ZEXT %c(i1)\n"
                 f"%s:_(i64) = G_{kind} %a, %b\n%t:_(i64) = G_{kind} %s, %d\n%r:_(i32) = G_TRUNC %t(i64)\n"
                 "%u:_(i64) = G_{0}EXT %r(i32)\n%o:_(i1) = G_ICMP intpred(ne), %u(i64), %t\n%e:_(i32) = G_ZEXT %o(i1)")
        add(f"s{kind.lower()}e", "PROVED", three, old, exact.format("S"), ends)
        # The unsigned overflow. The sum stays the same.
        add(f"s{kind.lower()}e_unsigned", "REFUTED", three, old, exact.format("Z"), ends)

    # The value of G_CONSTANT_FOLD_BARRIER.
    two, one = ins("i32", "i32"), outs(("r", "i32"))
    constant = "%k:_(i32) = G_CONSTANT i32 {}\n"
    barrier = constant + "%b:_(i32) = G_CONSTANT_FOLD_BARRIER %k\n%r:_(i32) = G_ADD %x, %b"
    plain = constant + "%r:_(i32) = G_ADD %x, %k"
    add("barrier_removed", "PROVED", two, barrier.format(7), plain.format(7), one)
    add("barrier_added", "PROVED", two, plain.format(7), barrier.format(7), one)
    add("barrier_wrong_value", "REFUTED", two, barrier.format(7), plain.format(8), one)
    add("barrier_folded", "PROVED", two,
        constant.format(-8) + "%b:_(i32) = G_CONSTANT_FOLD_BARRIER %k\n%m:_(i32) = G_AND %x, %b\n%r:_(i32) = G_OR %m, %b",
        "%r:_(i32) = G_CONSTANT i32 -8", one)
    add("barrier_i128", "PROVED", ins("i128"),
        "%k:_(i128) = G_CONSTANT i128 18446744073709551616\n%b:_(i128) = G_CONSTANT_FOLD_BARRIER %k\n%r:_(i128) = G_XOR %x, %b",
        "%k:_(i128) = G_CONSTANT i128 18446744073709551616\n%r:_(i128) = G_XOR %x, %k", outs(("r", "i128")))
    # A freeze has one value for all of its uses.
    frozen = "%f:_(i32) = G_FREEZE %x\n"
    add("freeze_one_value", "PROVED", two, frozen + "%r:_(i32) = G_SUB %f, %f", "%r:_(i32) = G_CONSTANT i32 0", one)
    add("freeze_moved", "PROVED", two, frozen + "%a:_(i32) = G_CONSTANT i32 1\n%r:_(i32) = G_SHL %f, %a(i32)",
        frozen + "%r:_(i32) = G_ADD %f, %f", one)
    # The choice covers the upper bits only, and a lower bit is wrong in each execution. The search visits each choice
    # of the source, so a choice has 8 bits here.
    add("anyext_low_part", "REFUTED", two, "%t:_(i24) = G_TRUNC %x(i32)\n%r:_(i32) = G_ANYEXT %t(i24)",
        "%k:_(i32) = G_CONSTANT i32 65535\n%r:_(i32) = G_AND %x, %k", one)
    add("undef_high_half", "REFUTED", two, "%t:_(i8) = G_TRUNC %x(i32)\n%u:_(i8) = G_IMPLICIT_DEF\n"
        "%m:_(i16) = G_MERGE_VALUES %t(i8), %u(i8)\n%r:_(i32) = G_ZEXT %m(i16)",
        "%k:_(i32) = G_CONSTANT i32 15\n%r:_(i32) = G_AND %x, %k", one)
    add("umulo_signed", "REFUTED", two, "%m:_(i32), %o:_(i1) = G_UMULO %x, %y\n%r:_(i32) = G_ZEXT %o(i1)",
        "%m:_(i32), %o:_(i1) = G_SMULO %x, %y\n%r:_(i32) = G_ZEXT %o(i1)", one)
    # The barrier keeps poison. It is no freeze.
    poison = "%k:_(i32) = G_CONSTANT i32 1\n%q:_(i32) = nsw G_ADD %x, %k\n"
    add("barrier_keeps_poison", "PROVED", two, poison + "%r:_(i32) = COPY %q(i32)",
        poison + "%r:_(i32) = G_CONSTANT_FOLD_BARRIER %q", one)
    # The search visits each value of the freeze, so the register has 8 bits.
    small = "%t:_(i8) = G_TRUNC %x(i32)\n%k:_(i8) = G_CONSTANT i8 1\n%q:_(i8) = nuw G_ADD %t, %k\n"
    add("barrier_is_no_freeze", "REFUTED", two, small + "%f:_(i8) = G_FREEZE %q\n%r:_(i32) = G_ZEXT %f(i8)",
        small + "%f:_(i8) = G_CONSTANT_FOLD_BARRIER %q\n%r:_(i32) = G_ZEXT %f(i8)", one)
    return p
