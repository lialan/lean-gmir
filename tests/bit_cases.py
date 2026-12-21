"""Function pairs of the bit-level operations (Phase 2.6, M02, D11 to D20).

`build()` maps a name to (old body, new body, expected verdict). Each body is complete MIR: the entry copies, the
code and the output copies. The `llvm_*` pairs are functions of the AMDGPU GlobalISel tests of the model pin, before
and after the legalizer (`llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-*.mir`); only the register numbers differ.
"""
import region_fixtures as fx

# Physical registers of each width, for inputs and outputs.
REGS = {32: ["$vgpr0", "$vgpr1", "$vgpr2", "$vgpr3", "$vgpr4", "$vgpr5"],
        64: ["$vgpr0_vgpr1", "$vgpr2_vgpr3", "$vgpr4_vgpr5"],
        96: ["$vgpr0_vgpr1_vgpr2", "$vgpr3_vgpr4_vgpr5"],
        128: ["$vgpr0_vgpr1_vgpr2_vgpr3", "$vgpr4_vgpr5_vgpr6_vgpr7"]}


def function(inputs, body, outputs):
    """`inputs` and `outputs` list (register, type, physical register). The body uses the shorthand of `fx.number`."""
    lines = [f"%{n}:_({t}) = COPY {r}" for n, t, r in inputs]
    lines += [s.strip() for s in body.strip("\n").splitlines() if s.strip()]
    lines += [f"{r} = COPY %{n}({t})" for n, t, r in outputs]
    return fx.number(lines)


def ins(*types):
    """Inputs %x, %y, %z, %w of these types, each in its own physical registers."""
    used, out = set(), []
    for name, ty in zip("xyzw", types):
        width = int(ty.lstrip("isfb")) if ty != "bf16" else 16
        reg = next(r for r in REGS[width] if not set(r[1:].split("_")) & used)
        used |= set(reg[1:].split("_"))
        out.append((name, ty, reg))
    # The registers of an input never overlap the registers of another one.
    assert len({r for _, _, r in out}) == len(out)
    return out


def outs(*items, at=0):
    """Outputs: pairs (register, type), in $vgpr<at>, ... in this order."""
    out = []
    for name, ty in items:
        k = int(ty.lstrip("isfb")) // 32 if ty != "bf16" else 1
        regs = [f"vgpr{at + j}" for j in range(max(k, 1))]
        out.append((name, ty, "$" + "_".join(regs)))
        at += max(k, 1)
    return out


def build():
    p = {}

    def add(name, want, inputs, old, new, outputs):
        # An output register that overlaps an input register under another name is a register alias, which the
        # reader leaves open. Such outputs move to $vgpr8 and later.
        units = {u for _, _, r in inputs for u in r[1:].split("_")}
        if any(set(r[1:].split("_")) & units and r not in {x for _, _, x in inputs} for _, _, r in outputs):
            outputs = outs(*((n, ty) for n, ty, _ in outputs), at=8)
        p[name] = function(inputs, old, outputs), function(inputs, new, outputs), want
    i32x2, i64, i64_32 = ins("i32", "i32"), ins("i64"), ins("i64", "i32")
    halves = outs(("a", "i32"), ("b", "i32"))
    whole = outs(("r", "i64"))
    one = outs(("r", "i32"))

    # D11. Unmerge, then the matching merge, gives the value back. At 64 bits, at 96 and 128 bits with three and
    # four parts, at 24 bits with three parts, and at 16 bits from parts of 8 bits.
    add("unmerge_merge_i64", "PROVED", i64,
        "%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %x(i64)\n%r:_(i64) = G_MERGE_VALUES %a(i32), %b(i32)",
        "%r:_(i64) = COPY %x(i64)", whole)
    add("unmerge_merge_i64_back", "PROVED", i64, "%r:_(i64) = COPY %x(i64)",
        "%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %x(i64)\n%r:_(i64) = G_MERGE_VALUES %a(i32), %b(i32)", whole)
    for width, count in ((96, 3), (128, 4)):
        parts = ", ".join(f"%p{k}:_(i32)" for k in range(count))
        uses = ", ".join(f"%p{k}(i32)" for k in range(count))
        add(f"unmerge_merge_i{width}", "PROVED", ins(f"i{width}"),
            f"{parts} = G_UNMERGE_VALUES %x(i{width})\n%r:_(i{width}) = G_MERGE_VALUES {uses}",
            f"%r:_(i{width}) = COPY %x(i{width})", outs(("r", f"i{width}")))
    narrow = "%t:_(i{0}) = G_TRUNC %x(i32)\n{1}\n%r:_(i32) = G_ZEXT %m(i{0})"
    add("unmerge_merge_i24", "PROVED", ins("i32"),
        narrow.format(24, "%a:_(i8), %b:_(i8), %c:_(i8) = G_UNMERGE_VALUES %t(i24)\n"
                          "%m:_(i24) = G_MERGE_VALUES %a(i8), %b(i8), %c(i8)"),
        narrow.format(24, "%m:_(i24) = COPY %t(i24)"), one)
    add("unmerge_merge_i16", "PROVED", ins("i32"),
        narrow.format(16, "%a:_(i8), %b:_(i8) = G_UNMERGE_VALUES %t(i16)\n%m:_(i16) = G_MERGE_VALUES %a(i8), %b(i8)"),
        narrow.format(16, "%m:_(i16) = COPY %t(i16)"), one)
    add("unmerge_merge_i2", "PROVED", ins("i32"),
        narrow.format(2, "%a:_(i1), %b:_(i1) = G_UNMERGE_VALUES %t(i2)\n%m:_(i2) = G_MERGE_VALUES %a(i1), %b(i1)"),
        narrow.format(2, "%m:_(i2) = COPY %t(i2)"), one)

    # D12. Merge, then the matching unmerge, gives each part back, also several of them together.
    add("merge_unmerge", "PROVED", i32x2,
        "%p:_(i64) = G_MERGE_VALUES %x(i32), %y(i32)\n%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %p(i64)",
        "%a:_(i32) = COPY %x(i32)\n%b:_(i32) = COPY %y(i32)", halves)
    four = "\n".join(f"%t{k}:_(i8) = G_TRUNC %{v}(i32)" for k, v in enumerate("xyzw"))
    wide = "\n".join(f"%r{k}:_(i32) = G_ZEXT %{{0}}{k}(i8)" for k in range(4))
    add("merge_unmerge_i8", "PROVED", ins("i32", "i32", "i32", "i32"),
        four + "\n%m:_(i32) = G_MERGE_VALUES %t0(i8), %t1(i8), %t2(i8), %t3(i8)\n"
        "%u0:_(i8), %u1:_(i8), %u2:_(i8), %u3:_(i8) = G_UNMERGE_VALUES %m(i32)\n" + wide.format("u"),
        four + "\n" + wide.format("t"), outs(*((f"r{k}", "i32") for k in range(4))))
    add("merge_unmerge_i128", "PROVED", ins("i32", "i32", "i32", "i32"),
        "%m:_(i128) = G_MERGE_VALUES %x(i32), %y(i32), %z(i32), %w(i32)\n"
        "%a:_(i64), %b:_(i64) = G_UNMERGE_VALUES %m(i128)\n%c:_(i32), %d:_(i32) = G_UNMERGE_VALUES %b(i64)",
        "%c:_(i32) = COPY %z(i32)\n%d:_(i32) = COPY %w(i32)", outs(("c", "i32"), ("d", "i32")))

    # D13. Exchanged parts are observable.
    add("swap_merge", "REFUTED", i32x2,
        "%p:_(i64) = G_MERGE_VALUES %x(i32), %y(i32)\n%r:_(i64) = COPY %p(i64)",
        "%p:_(i64) = G_MERGE_VALUES %y(i32), %x(i32)\n%r:_(i64) = COPY %p(i64)", whole)
    add("swap_unmerge", "REFUTED", i64, "%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %x(i64)",
        "%b:_(i32), %a:_(i32) = G_UNMERGE_VALUES %x(i64)", halves)
    add("swap_middle", "REFUTED", ins("i96"),
        "%a:_(i32), %b:_(i32), %c:_(i32) = G_UNMERGE_VALUES %x(i96)\n%r:_(i96) = G_MERGE_VALUES %a(i32), %b(i32), %c(i32)",
        "%a:_(i32), %b:_(i32), %c:_(i32) = G_UNMERGE_VALUES %x(i96)\n%r:_(i96) = G_MERGE_VALUES %a(i32), %c(i32), %b(i32)",
        outs(("r", "i96")))

    # D14. An extraction of an inserted field gives the field.
    add("insert_extract", "PROVED", i64_32,
        "%q:_(i64) = G_INSERT %x(i64), %y(i32), 16\n%r:_(i32) = G_EXTRACT %q(i64), 16", "%r:_(i32) = COPY %y(i32)", one)
    add("insert_extract_i16", "PROVED", i32x2,
        "%t:_(i16) = G_TRUNC %y(i32)\n%q:_(i32) = G_INSERT %x(i32), %t(i16), 8\n%e:_(i16) = G_EXTRACT %q(i32), 8\n"
        "%r:_(i32) = G_ZEXT %e(i16)", "%t:_(i16) = G_TRUNC %y(i32)\n%r:_(i32) = G_ZEXT %t(i16)", one)

    # D15. The bits outside a field stay.
    add("insert_keeps_low", "PROVED", i64_32,
        "%q:_(i64) = G_INSERT %x(i64), %y(i32), 32\n%r:_(i32) = G_EXTRACT %q(i64), 0", "%r:_(i32) = G_TRUNC %x(i64)", one)
    add("insert_keeps_high", "PROVED", i64_32,
        "%t:_(i16) = G_TRUNC %y(i32)\n%q:_(i64) = G_INSERT %x(i64), %t(i16), 0\n%r:_(i32) = G_EXTRACT %q(i64), 32",
        "%a:_(i32), %r:_(i32) = G_UNMERGE_VALUES %x(i64)", one)
    add("inserts_commute", "PROVED", ins("i64", "i32", "i32"),
        "%t:_(i16) = G_TRUNC %z(i32)\n%p:_(i64) = G_INSERT %x(i64), %y(i32), 0\n%r:_(i64) = G_INSERT %p(i64), %t(i16), 40",
        "%t:_(i16) = G_TRUNC %z(i32)\n%p:_(i64) = G_INSERT %x(i64), %t(i16), 40\n%r:_(i64) = G_INSERT %p(i64), %y(i32), 0",
        whole)

    # D16. A wrong offset of an extraction or an insertion has a counterexample.
    add("extract_offset_wrong", "REFUTED", i64, "%r:_(i32) = G_EXTRACT %x(i64), 32", "%r:_(i32) = G_EXTRACT %x(i64), 16",
        one)
    add("insert_offset_wrong", "REFUTED", i64_32, "%r:_(i64) = G_INSERT %x(i64), %y(i32), 32",
        "%r:_(i64) = G_INSERT %x(i64), %y(i32), 16", whole)
    add("inserts_overlap", "REFUTED", ins("i64", "i32", "i32"),
        "%t:_(i16) = G_TRUNC %z(i32)\n%p:_(i64) = G_INSERT %x(i64), %y(i32), 0\n%r:_(i64) = G_INSERT %p(i64), %t(i16), 24",
        "%t:_(i16) = G_TRUNC %z(i32)\n%p:_(i64) = G_INSERT %x(i64), %t(i16), 24\n%r:_(i64) = G_INSERT %p(i64), %y(i32), 0",
        whole)

    # D17. A scalar G_BITCAST changes the type and keeps the bits.
    add("bitcast_f32", "PROVED", ins("i32"), "%f:_(f32) = G_BITCAST %x(i32)\n%r:_(i32) = G_BITCAST %f(f32)",
        "%r:_(i32) = COPY %x(i32)", one)
    add("bitcast_f32_back", "PROVED", ins("i32"), "%r:_(i32) = COPY %x(i32)",
        "%f:_(f32) = G_BITCAST %x(i32)\n%r:_(i32) = G_BITCAST %f(f32)", one)
    add("bitcast_f64", "PROVED", i64, "%f:_(f64) = G_BITCAST %x(i64)\n%r:_(i64) = G_BITCAST %f(f64)",
        "%r:_(i64) = COPY %x(i64)", whole)
    for ty in ("f16", "bf16"):
        add(f"bitcast_{ty}", "PROVED", ins("i32"),
            f"%t:_(i16) = G_TRUNC %x(i32)\n%f:_({ty}) = G_BITCAST %t(i16)\n%u:_(i16) = G_BITCAST %f({ty})\n"
            "%r:_(i32) = G_ZEXT %u(i16)", "%t:_(i16) = G_TRUNC %x(i32)\n%r:_(i32) = G_ZEXT %t(i16)", one)
    # The output holds the bits of the floating-point value.
    add("bitcast_observed", "PROVED", ins("i32"),
        "%g:_(f32) = G_BITCAST %x(i32)\n%h:_(i32) = G_BITCAST %g(f32)\n%f:_(f32) = G_BITCAST %h(i32)",
        "%f:_(f32) = G_BITCAST %x(i32)", outs(("f", "f32")))
    add("bitcast_wrong_half", "REFUTED", ins("i32"),
        "%t:_(i16) = G_TRUNC %x(i32)\n%f:_(f16) = G_BITCAST %t(i16)\n%u:_(i16) = G_BITCAST %f(f16)\n%r:_(i32) = G_ZEXT %u(i16)",
        "%a:_(i16), %t:_(i16) = G_UNMERGE_VALUES %x(i32)\n%f:_(f16) = G_BITCAST %t(i16)\n%u:_(i16) = G_BITCAST %f(f16)\n"
        "%r:_(i32) = G_ZEXT %u(i16)", one)

    # D18. Poison and choices. A poison part makes the whole value poison, and each part of a poison value is poison
    # (the LLVM IR form of a merge: zext, shl and or). A choice gives each bit its own value.
    poison = "%k = G_CONSTANT i32 1\n%xp = nsw G_ADD %x, %k\n"
    add("merge_poison_removed", "PROVED", i32x2,
        poison + "%p:_(i64) = G_MERGE_VALUES %xp(i32), %y(i32)\n%a:_(i32), %r:_(i32) = G_UNMERGE_VALUES %p(i64)",
        "%r:_(i32) = COPY %y(i32)", one)
    add("merge_poison_added", "REFUTED", i32x2, "%r:_(i32) = COPY %y(i32)",
        poison + "%p:_(i64) = G_MERGE_VALUES %xp(i32), %y(i32)\n%a:_(i32), %r:_(i32) = G_UNMERGE_VALUES %p(i64)", one)
    add("extract_poison_added", "REFUTED", i32x2, "%r:_(i32) = COPY %y(i32)",
        poison + "%p:_(i64) = G_MERGE_VALUES %xp(i32), %y(i32)\n%r:_(i32) = G_EXTRACT %p(i64), 32", one)
    add("insert_poison_added", "REFUTED", i64_32, "%r:_(i32) = G_EXTRACT %x(i64), 32",
        "%k = G_CONSTANT i32 1\n%yp = nsw G_ADD %y, %k\n%q:_(i64) = G_INSERT %x(i64), %yp(i32), 0\n"
        "%r:_(i32) = G_EXTRACT %q(i64), 32", one)
    add("bitcast_poison_kept", "PROVED", ins("i32"), poison + "%r:_(i32) = COPY %xp(i32)",
        poison + "%f:_(f32) = G_BITCAST %xp(i32)\n%r:_(i32) = G_BITCAST %f(f32)", one)
    add("bitcast_poison_added", "REFUTED", ins("i32"), "%r:_(i32) = COPY %x(i32)",
        poison + "%f:_(f32) = G_BITCAST %xp(i32)\n%r:_(i32) = G_BITCAST %f(f32)", one)
    undef = "%t:_(i8) = G_TRUNC %x(i32)\n%u:_(i8) = G_IMPLICIT_DEF\n%m:_(i16) = G_MERGE_VALUES %t(i8), %u(i8)\n"
    add("undef_part_kept", "PROVED", ins("i32"), undef + "%a:_(i8), %b:_(i8) = G_UNMERGE_VALUES %m(i16)\n"
        "%r:_(i32) = G_ZEXT %a(i8)", "%t:_(i8) = G_TRUNC %x(i32)\n%r:_(i32) = G_ZEXT %t(i8)", one)
    add("undef_part_narrowed", "PROVED", ins("i32"), undef + "%r:_(i32) = G_ZEXT %m(i16)",
        "%t:_(i16) = G_TRUNC %x(i32)\n%h:_(i16) = G_CONSTANT i16 255\n%v:_(i16) = G_AND %t, %h\n%r:_(i32) = G_ZEXT %v(i16)",
        one)
    add("undef_part_expanded", "REFUTED", ins("i32"),
        "%t:_(i16) = G_TRUNC %x(i32)\n%h:_(i16) = G_CONSTANT i16 255\n%v:_(i16) = G_AND %t, %h\n%r:_(i32) = G_ZEXT %v(i16)",
        undef + "%r:_(i32) = G_ZEXT %m(i16)", one)

    # D19 and D20. Legalizations of the model pin, and wrong forms of them.
    s96 = ins("i96", "i96")
    legal = ("%a0:_(i32), %a1:_(i32), %a2:_(i32) = G_UNMERGE_VALUES %x(i96)\n"
             "%m0:_(i64) = G_MERGE_VALUES %a0(i32), %a1(i32)\n"
             "%a3:_(i32), %a4:_(i32), %a5:_(i32) = G_UNMERGE_VALUES %x(i96)\n"
             "%b0:_(i32), %b1:_(i32), %b2:_(i32) = G_UNMERGE_VALUES %y(i96)\n"
             "%m1:_(i64) = G_MERGE_VALUES %b0(i32), %b1(i32)\n"
             "%b3:_(i32), %b4:_(i32), %b5:_(i32) = G_UNMERGE_VALUES %y(i96)\n"
             "%v:_(i64) = G_{0} %m0, %m1\n%v1:_(i32) = G_{0} %a5, %b5\n"
             "%c0:_(i32), %c1:_(i32) = G_UNMERGE_VALUES %v(i64)\n"
             "%r:_(i96) = G_MERGE_VALUES {1}, %v1(i32)")
    for op in ("AND", "OR", "XOR"):
        add(f"llvm_{op.lower()}_s96", "PROVED", s96, f"%r:_(i96) = G_{op} %x, %y",
            legal.format(op, "%c0(i32), %c1(i32)"), outs(("r", "i96")))
    add("llvm_and_s96_swapped", "REFUTED", s96, "%r:_(i96) = G_AND %x, %y", legal.format("AND", "%c1(i32), %c0(i32)"),
        outs(("r", "i96")))
    add("llvm_and_s96_wrong_part", "REFUTED", s96, "%r:_(i96) = G_AND %x, %y",
        legal.format("AND", "%c0(i32), %c1(i32)").replace("G_AND %a5, %b5", "G_AND %a4, %b5"), outs(("r", "i96")))
    add("llvm_extract_s32_s64_offset32", "PROVED", i64, "%r:_(i32) = G_EXTRACT %x(i64), 32",
        "%a:_(i32), %r:_(i32) = G_UNMERGE_VALUES %x(i64)", one)
    add("llvm_extract_s32_s64_offset32_low", "REFUTED", i64, "%r:_(i32) = G_EXTRACT %x(i64), 32",
        "%r:_(i32), %b:_(i32) = G_UNMERGE_VALUES %x(i64)", one)
    insert = ("%e:_(i64) = G_ZEXT %y(i32)\n%c:_(i32) = G_CONSTANT i32 16\n%s:_(i64) = G_SHL %e, %c(i32)\n"
              "%c1:_(i64) = G_CONSTANT i64 {}\n%n:_(i64) = G_AND %x, %c1\n%o:_(i64) = G_OR %n, %s\n%r:_(i64) = COPY %o(i64)")
    add("llvm_insert_s64_s32_offset16", "PROVED", i64_32, "%r:_(i64) = G_INSERT %x(i64), %y(i32), 16",
        insert.format(-281474976645121), whole)
    add("llvm_insert_s64_s32_offset16_mask", "REFUTED", i64_32, "%r:_(i64) = G_INSERT %x(i64), %y(i32), 16",
        insert.format(-281474976645120), whole)
    # A 128-bit insertion of 64 bits at 32, split into 32-bit parts as `narrowScalarInsert` does.
    add("narrow_insert_s128", "PROVED", ins("i128", "i64"),
        "%r:_(i128) = G_INSERT %x(i128), %y(i64), 32",
        "%a:_(i32), %b:_(i32), %c:_(i32), %d:_(i32) = G_UNMERGE_VALUES %x(i128)\n"
        "%e:_(i32), %f:_(i32) = G_UNMERGE_VALUES %y(i64)\n%r:_(i128) = G_MERGE_VALUES %a(i32), %e(i32), %f(i32), %d(i32)",
        outs(("r", "i128")))
    add("narrow_insert_s128_wrong", "REFUTED", ins("i128", "i64"),
        "%r:_(i128) = G_INSERT %x(i128), %y(i64), 32",
        "%a:_(i32), %b:_(i32), %c:_(i32), %d:_(i32) = G_UNMERGE_VALUES %x(i128)\n"
        "%e:_(i32), %f:_(i32) = G_UNMERGE_VALUES %y(i64)\n%r:_(i128) = G_MERGE_VALUES %a(i32), %f(i32), %e(i32), %d(i32)",
        outs(("r", "i128")))

    # Composition: the unchanged unmerge stands between two changed regions, and both of its parts cross. The new
    # side exchanges the operands of the last G_XOR, so the second region reads both parts.
    first = "%a = G_AND %x, #255\n%b = G_AND %a, #15\n"
    middle = "%p:_(i64) = G_MERGE_VALUES %b(i32), %y(i32)\n%l:_(i32), %h:_(i32) = G_UNMERGE_VALUES %p(i64)\n"
    add("crossing", "PROVED", i32x2, first + middle + "%d = G_AND %l, #255\n%e = G_AND %d, #15\n%r = G_XOR %e, %h",
        "%b = G_AND %x, #15\n" + middle + "%e = G_AND %l, #15\n%r = G_XOR %h, %e", one)
    return p
