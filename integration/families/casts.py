"""Changes of the integer width, and the operations that keep each bit."""
from family import Family, Immediate, Operation, Strategy, clamp, node, same, signed


def narrower(outs, ins, extra):
    return ins[0] > outs[0]


def wider(outs, ins, extra):
    return ins[0] < outs[0]


def extended(back):
    """The extension of the result gives the operand again."""
    return lambda x: node("G_ICMP:eq", 1, x.a, node(back, x.iw, x.value))


def truncate(shape):
    w, out, nuw, nsw = shape.ins[0], shape.outs[0], "nuw" in shape.flags, "nsw" in shape.flags
    m = (1 << out) - 1
    return lambda a: None if nuw and a > m or nsw and signed(a, w) != signed(a & m, out) else a


def zero_extend(shape):
    w, nneg = shape.ins[0], "nneg" in shape.flags
    return lambda a: None if nneg and a >> (w - 1) else a


def saturate(low, high, read=signed):
    """`low` and `high` give the limits from the result width."""
    def run(shape):
        w, out = shape.ins[0], shape.outs[0]
        return lambda a: clamp(read(a, w), low(out), high(out))
    return run


def in_register(outs, ins, extra):
    return ins[0] == outs[0] and extra.isdecimal() and 0 < int(extra) < outs[0]


def sign_in_register(shape):
    n = int(shape.extra)
    return lambda a: signed(a & ((1 << n) - 1), n)


def changes_type(spelled):
    return None if len(spelled) == 2 and len(set(spelled)) == 2 else "bitcast must change the type"


def low_masks(dag):
    """Proper low masks in the statement, including masks on widened shift amounts."""
    for op, (w, *_), args in dag["nodes"]:
        if op == "G_AND" and args[1][0] == "lit":
            m = int(args[1][2], 16)
            if 0 < m < (1 << w) - 1 and not m & (m + 1):
                yield w, m


def masked_candidate(dag, layout):
    return (not (layout and "scalable" in layout) and dag["guard"][0] == "defined"
            and 1 <= len(dag["inputs"]) <= 3 and any(low_masks(dag)))


def masked_theorem(dag):
    """Project onto the retained bits only after splitting on poison and the shift bounds."""
    masks = ", ".join(f"MaskedCasts.low {m.bit_length()} {m}#{w} rfl" for w, m in sorted(set(low_masks(dag))))
    cases = " <;> ".join(f"cases h{i} : e.read {w} {i}" for i, w in enumerate(dag["inputs"]))
    return f"""
set_option linter.unusedSimpArgs false in
theorem verified : rewrite.Valid := by
  intro e he hg o ho
  simp only [rewrite, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with {" | ".join(["rfl"] * len(dag["outputs"]))}
  all_goals
    simp only [rewrite, Guard.holds, Expr.eval, Pieces.eval, Op.eval] at hg ⊢
    {cases} <;>
      simp (disch := decide +kernel) only [*, shift, Refines, resizeVal, requireBit, choose, Overflow.eval, uaddo, band, bor, add, sub,
        strict, compareVal, Bool.false_eq_true, ite_false, ite_true, {masks}, BitVec.setWidth_setWidth,
        BitVec.toNat_setWidth_of_le] at hg ⊢
  all_goals try simp at hg
  all_goals repeat' scalarSplit
  all_goals try simp (disch := decide +kernel) only [Refines, resizeVal, strict, ite_false, Bool.false_eq_true,
    {masks}, BitVec.setWidth_or, BitVec.setWidth_and, BitVec.setWidth_setWidth, BitVec.setWidth_shiftLeft_of_le,
    MaskedCasts.logical, MaskedCasts.signed, BitVec.sub_eq_add_neg, BitVec.setWidth_neg_of_le,
    BitVec.setWidth_add, BitVec.setWidth_mul, BitVec.setWidth_eq, BitVec.reduceSetWidth,
    BitVec.and_zero, BitVec.or_zero]
  all_goals omega
"""


UNSIGNED_MAX = (lambda out: (1 << out) - 1)

FAMILY = Family(
    name="casts",
    operations=(
        Operation("G_TRUNC", 1, narrower, ".resize false {0}", truncate, True, defined=True, transparent=True, formats=True,
                  flags=dict(nuw=extended("G_ZEXT"), nsw=extended("G_SEXT"))),
        Operation("G_ZEXT", 1, wider, ".resize false {0}", zero_extend, True, defined=True, transparent=True, formats=True,
                  flags=dict(nneg=lambda x: node("G_ICMP:sge", 1, x.a, x.zero))),
        Operation("G_SEXT", 1, wider, ".resize true {0}", lambda shape: lambda a, w=shape.ins[0]: signed(a, w), True, defined=True),
        Operation("G_SEXT_INREG", 1, in_register, ".sextInReg {extra} {0}", sign_in_register, True, defined=True,
                  immediate=Immediate("last", "([1-9][0-9]{0,2})", "[1-9][0-9]{0,2}")),
        Operation("G_TRUNC_SSAT_S", 1, narrower, ".truncSat .signed {0}",
                  saturate(lambda out: -(1 << (out - 1)), lambda out: (1 << (out - 1)) - 1), False, defined=True),
        Operation("G_TRUNC_SSAT_U", 1, narrower, ".truncSat .signedToUnsigned {0}",
                  saturate(lambda out: 0, UNSIGNED_MAX), False, defined=True),
        Operation("G_TRUNC_USAT_U", 1, narrower, ".truncSat .unsigned {0}",
                  saturate(lambda out: 0, UNSIGNED_MAX, lambda a, w: a), False, defined=True),
        Operation("COPY", 1, same, None, None, True, copy=True, planned=False, transparent=True),
        # A copy with "no other semantics" (GenericOpcode.md). The rule that a combine must not look through it is a
        # contract of the compiler passes, and no theorem here is about it.
        Operation("G_CONSTANT_FOLD_BARRIER", 1, same, None, None, True, copy=True, planned=False),
        # G_BITCAST between scalars of one width keeps each bit (LangRef: "no bits change"). The Lean instruction is the
        # copy of its operand, as for COPY. A local statement has the types of the payload, which are equal, so it says COPY.
        Operation("G_BITCAST", 1, same, None, None, True, copy=True, planned=False, formats=True,
                  declared=changes_type, statement="COPY"),
    ),
    strategies=(Strategy("maskedCasts", 30, masked_candidate, masked_theorem),),
    tests=("test_flags", "test_bits", "test_region_alignment"),
    document="docs/families/casts.md",
    lemmas=("GMIR/Narrow.lean", "GMIR/Flags.lean", "GMIR/MaskedCasts.lean"),
)
