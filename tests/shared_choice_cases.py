"""One register without a value that one MIR instruction reads two times (Phase 2.7, stage B).

docs/phase26/choices.md: an instruction selects one value for each register of IMPLICIT_DEF that it reads. The reader writes some
MIR instructions as several graph instructions, and all of them must read this value.

`build()` maps a name to (old body, new body, expected answer). The end of a name says what the pair is:

    same     the new side has the result of the old side for each choice. Independent values for the two reads could give another one
    differs  one shared value gives another result
    free     the pair is correct, also for independent values. It shows that the form has a proof
    refused  the reader refuses the form, because the graph does not keep the relation of the reads, or because the pin does not
             say how many values the readers of its result see

OPEN: the pair is correct where the instruction has a meaning. A condition or a carry input of 32 bits that is neither 0 nor 1 has
none (docs/families/truths.md), and the same is true for a field outside its register. An undefined register can have such a
value. So no proof exists, and no refutation may exist. The same answer is for a correct pair with a division by such a register.
"""
import region_fixtures as fx

PROVED, REFUTED, OPEN, REFUSED = "PROVED", "REFUTED", "OPEN", "REFUSED"
U32 = "%u:vgpr_32(i32) = IMPLICIT_DEF"
VEC = "%u:vreg_64(<2 x i32>) = IMPLICIT_DEF"


def constant(value, name="%r", ty="i32"):
    return f"{name}:_({ty}) = G_CONSTANT {ty} {value}"


def test(value, ty="i32", of="%s"):
    """%r is 1 if %s has the value."""
    return f"{constant(value, '%k', ty)}\n%b:_(i1) = G_ICMP intpred(eq), {of}({ty}), %k\n%r:_(i32) = G_ZEXT %b(i1)"


def code(text, ty="i32"):
    place = "$vgpr0" if ty == "i32" else "$vgpr0_vgpr1"
    return fx.number(["bb.0:", *text.strip().splitlines(), f"{place} = COPY %r({ty})", f"S_ENDPGM 0, implicit {place}"])


def build():
    p = {}

    def add(name, want, new, old=constant(0), ty="i32"):
        p[name] = code(old, ty), code(new, ty), want
    zero, one = constant(0, "%z"), constant(1, "%o")

    # One graph instruction for the condition and one for the selection. A false condition selects 0 again.
    picked = f"{U32}\n{zero}\n{one}\n%s:_(i32) = G_SELECT %u(i32), {{}}\n%r:_(i32) = G_AND %s, %o"
    add("select_false_arm_same", OPEN, picked.format("%z, %u"))
    add("select_true_arm_same", OPEN, picked.format("%u, %o"), constant(1))
    add("select_arm_differs", REFUTED, picked.format("%o, %u"))
    # The carry input and the operands: 3 * 0 and 3 * 1 have no carry, and x - x - x has a borrow for 1.
    for op, end, want in (("UADDE", "same", OPEN), ("USUBE", "differs", REFUTED)):
        add(f"{op.lower()}_carry_{end}", want, f"{U32}\n%s:_(i32), %r:_(i32) = G_{op} %u, %u, %u")
        add(f"{op.lower()}_both_refused", REFUSED, f"{U32}\n%s:_(i32), %c:_(i32) = G_{op} %u, %u, %u\n%r:_(i32) = G_ADD %s, %c")
    # The one-bit result and its extension.
    add("icmp_wide_same", PROVED, f"{U32}\n%r:_(i32) = G_ICMP intpred(ne), %u(i32), %u")
    add("icmp_wide_differs", REFUTED, f"{U32}\n%r:_(i32) = G_ICMP intpred(eq), %u(i32), %u")
    # One graph instruction with two results.
    add("usubo_same", PROVED, f"{U32}\n%s:_(i32), %c:_(i1) = G_USUBO %u, %u\n%r:_(i32) = G_ZEXT %c(i1)")
    add("uaddo_differs", REFUTED, f"{U32}\n%s:_(i32), %c:_(i1) = G_UADDO %u, %u\n%r:_(i32) = G_ZEXT %c(i1)")
    # The words of a merge. The old side freezes the value first, so it has one value for both words.
    half, frozen = "%u:vgpr_16(i16) = IMPLICIT_DEF\n", "%f:_({0}) = G_FREEZE %u\n"
    merge = "%r:_(i32) = G_MERGE_VALUES {0}(i16), {0}(i16)"
    add("merge_same", PROVED, half + merge.format("%u"), half + frozen.format("i16") + merge.format("%f"))
    add("merge_differs", REFUTED, half + merge.format("%u"))
    # A division reads the register as the dividend and as the divisor. The value 0 is undefined behavior, on both sides of the
    # correct pair. This pair has no proof: a region with a choice needs a new side without a trap (`need-stronger-fact`). A result
    # pair with two readers is refused, as for a carry.
    for sign in "US":
        code_, key = f"%s:_(i32), %c:_(i32) = G_{sign}DIVREM {{0}}, {{0}}\n", f"{sign.lower()}divrem"
        quotient = "%r:_(i32) = G_XOR %s, %z"
        add(f"{key}_quotient_same", OPEN, f"{U32}\n{zero}\n" + code_.format("%u") + quotient,
            f"{U32}\n{zero}\n{frozen.format('i32')}" + code_.format("%f") + quotient)
        add(f"{key}_quotient_differs", REFUTED, f"{U32}\n{zero}\n" + code_.format("%u") + quotient)
        add(f"{key}_both_refused", REFUSED, f"{U32}\n" + code_.format("%u") + "%r:_(i32) = G_ADD %s, %c")
    # The parts of a value. The reader writes one shift and one truncation for each part, and all of them read one value.
    halves = "%s:_(i16), %c:_(i16) = G_UNMERGE_VALUES {}(i32)\n"
    first = "%r:_(i32) = G_ZEXT %s(i16)"
    add("unmerge_free", PROVED, f"{U32}\n{halves.format('%u')}{first}", f"{U32}\n{frozen.format('i32')}{halves.format('%f')}{first}")
    add("unmerge_differs", REFUTED, f"{U32}\n{halves.format('%u')}{first}")
    add("unmerge_both_refused", REFUSED, f"{U32}\n{halves.format('%u')}%r:_(i32) = G_MERGE_VALUES %s(i16), %c(i16)")
    # Fields. Bit x of the number x is 0 for each x below 32, and the low x bits of it are x.
    add("field_same", OPEN, f"{U32}\n{one}\n%r:_(i32) = G_UBFX %u, %u(i32), %o")
    add("field_differs", REFUTED, f"{U32}\n{zero}\n%r:_(i32) = G_UBFX %u, %z(i32), %u")
    add("usubsat_same", PROVED, f"{U32}\n%r:_(i32) = G_USUBSAT %u, %u")
    add("uaddsat_differs", REFUTED, f"{U32}\n%r:_(i32) = G_UADDSAT %u, %u")
    # A fixed-point product, without and with a rounding direction.
    product = "%r:_(i32) = G_UMULFIXSAT {0}, {0}, 0"
    add("umulfixsat_same", PROVED, f"{U32}\n{product.format('%u')}", f"{U32}\n{frozen.format('i32')}{product.format('%f')}")
    add("smulfixsat_differs", REFUTED, f"{U32}\n%r:_(i32) = G_SMULFIXSAT %u, %u, 4")
    # Vector lanes. The last form reads the register as the new element and as the index.
    two = f"{zero}\n%r:_(<2 x i32>) = G_BUILD_VECTOR %z(i32), %z(i32)"
    add("vector_xor_same", PROVED, f"{VEC}\n%r:_(<2 x i32>) = G_XOR %u, %u", two, "<2 x i32>")
    add("vector_and_differs", REFUTED, f"{VEC}\n%r:_(<2 x i32>) = G_AND %u, %u", two, "<2 x i32>")
    add("vector_element_differs", REFUTED, f"{U32}\n{two.replace('%r', '%v')}\n%r:_(<2 x i32>) = G_INSERT_VECTOR_ELT %v, %u(i32), %u(i32)",
        two, "<2 x i32>")
    # Lanes of a truth value with 32 bits: one graph instruction for the condition or the comparison, and one that uses it.
    ones = f"{one}\n%w:_(<2 x i32>) = G_BUILD_VECTOR %o(i32), %o(i32)"
    zeros = two.replace("%r", "%v")
    picked = f"{VEC}\n{zeros}\n{ones}\n%r:_(<2 x i32>) = G_SELECT %u(<2 x i32>), {{}}, %u"
    add("vector_select_wide_same", OPEN, picked.format("%v"), two, "<2 x i32>")
    add("vector_select_wide_differs", REFUTED, picked.format("%w"), two, "<2 x i32>")
    for op, end, want in (("UADDE", "same", OPEN), ("USUBE", "differs", REFUTED)):
        add(f"vector_{op.lower()}_wide_{end}", want, f"{VEC}\n%s:_(<2 x i32>), %r:_(<2 x i32>) = G_{op} %u, %u, %u", two, "<2 x i32>")
    for end, predicate, want in (("same", "ne", PROVED), ("differs", "eq", REFUTED)):
        add(f"vector_icmp_wide_{end}", want, f"{VEC}\n%r:_(<2 x i32>) = G_ICMP intpred({predicate}), %u(<2 x i32>), %u", two, "<2 x i32>")
    # A cast compares the pointer with null and also moves it, and `nusw` reads the address and the offset two times. The reader gives
    # a pointer register without a value no meaning. The graph has a COPY for G_INTTOPTR and for a promise about 1 byte, and a COPY is no
    # use of its operand, so these forms have a gap.
    local, wide = "%u:vgpr_32(p3) = IMPLICIT_DEF", "%u:vreg_64(p1) = IMPLICIT_DEF"
    cast = "%f:_(p0) = G_ADDRSPACE_CAST %{}(p3)\n%i:_(i64) = G_PTRTOINT %f(p0)\n%s:_(i32) = G_TRUNC %i(i64)\n"
    made = f"{U32}\n%p:_(p3) = G_INTTOPTR %u(i32)\n"
    add("local_to_flat_refused", REFUSED, f"{local}\n{cast.format('u')}{test(-1)}")
    add("local_to_flat_integer_refused", REFUSED, f"{made}{cast.format('p')}{test(-1)}")
    add("inttoptr_refused", REFUSED, f"{made}%i:_(i32) = G_PTRTOINT %p(p3)\n%r:_(i32) = G_XOR %i, %i")
    add("nusw_ptr_add_refused", REFUSED, f"{wide}\n%v:vreg_64(i64) = IMPLICIT_DEF\n%q:_(p1) = nusw G_PTR_ADD %u, %v(i64)\n"
        f"%i:_(i64) = G_PTRTOINT %q(p1)\n%s:_(i32) = G_TRUNC %i(i64)\n{test(5)}")
    add("assert_align_refused", REFUSED, f"{local}\n%q:_(p3) = G_ASSERT_ALIGN %u, 1\n%s:_(i32) = G_PTRTOINT %q(p3)\n{test(5)}")
    # Floating-point formats. For `bf16` the graph has one widened operand with two readers, and `sharing` refuses each such value.
    for ty in ("f32", "f16"):
        for end, predicate, want in (("same", "olt", PROVED), ("differs", "oeq", REFUTED)):
            add(f"fcmp_{ty}_{end}", want, compare(ty, predicate))
    add("fcmp_bf16_refused", REFUSED, compare("bf16", "olt"))
    add("fcmp_wide_same", PROVED, "%u:vgpr_32(f32) = IMPLICIT_DEF\n%r:_(i32) = G_FCMP floatpred(olt), %u(f32), %u")
    return p


def compare(ty, predicate):
    size = 32 if ty == "f32" else 16
    return (f"%u:vgpr_{size}({ty}) = IMPLICIT_DEF\n%b:_(i1) = G_FCMP floatpred({predicate}), %u({ty}), %u\n"
            "%r:_(i32) = G_ZEXT %b(i1)")
