"""MIR pairs for the scalar opcodes that the function model already had (Phase 2.7, 27B01 and 27B16).

For each opcode `PAIRS` has a correct rewrite to other operations and a wrong variant. A name is the opcode without
`G_` and an optional suffix. The other families have their own files: field_cases.py, fixed_cases.py, flag_cases.py,
shift_cases.py and division_cases.py.
"""
from flag_cases import OPEN, PROVED, REFUTED, TAIL, VALID, add

NOT = "%nx = G_XOR %x, #-1\n%ny = G_XOR %y, #-1\n"
SIGN = "%q:_(i1) = G_ICMP intpred(slt), %x(i32), #0\n"


def order(pred, a="%x", b="%y"):
    return f"%c:_(i1) = G_ICMP intpred({pred}), %x(i32), %y\n%r = G_SELECT %c(i1), {a}, {b}"


def compare(pred, a="%x", b="%y"):
    return f"%c:_(i1) = G_ICMP intpred({pred}), {a}(i32), {b}\n%r = G_ZEXT %c(i1)"


def three(kind):
    return (f"%c:_(i1) = G_ICMP intpred({kind}gt), %x(i32), %y\n%d:_(i1) = G_ICMP intpred({kind}lt), %x(i32), %y\n"
            "%e = G_ZEXT %c(i1)\n%f = G_ZEXT %d(i1)\n%r = G_SUB %e, %f")


def narrow(op, v, ext="Z"):
    return f"%h:_(i{v}) = {op} %x(i32)\n%r = G_{ext}EXT %h(i{v})"


def average(ext, up):
    """The average in 64 bits. The sum keeps its carry there."""
    shift = "ASHR" if ext == "S" else "LSHR"
    add_up = "%t:_(i64) = G_ADD %u, %i\n" if up else "%t:_(i64) = COPY %u(i64)\n"
    return (f"%a:_(i64) = G_{ext}EXT %x(i32)\n%b:_(i64) = G_{ext}EXT %y(i32)\n%i:_(i64) = G_CONSTANT i64 1\n"
            f"%u:_(i64) = G_ADD %a, %b\n{add_up}%h:_(i64) = G_{shift} %t, %i(i64)\n%r = G_TRUNC %h(i64)")


def high(ext, shift=32):
    return (f"%a:_(i64) = G_{ext}EXT %x(i32)\n%b:_(i64) = G_{ext}EXT %y(i32)\n%m:_(i64) = G_MUL %a, %b\n"
            f"%h:_(i64) = G_LSHR %m, #{shift}\n%r = G_TRUNC %h(i64)")


SWAPPED = dict(eq="eq", ne="ne", slt="sgt", sgt="slt", ult="ugt", ugt="ult", sle="sge", sge="sle", ule="uge", uge="ule")
WRONG = dict(eq="ule", ne="ugt", slt="ult", sgt="ugt", ult="slt", ugt="sgt", sle="slt", sge="sgt", ule="ult", uge="ugt")

# name: (code, correct rewrite, wrong variant)
PAIRS = {
    "CONSTANT": ("%c = G_ADD #3, #4\n%r = G_XOR %x, %c", "%r = G_XOR %x, #7", "%r = G_XOR %x, #8"),
    "ADD": ("%r = G_ADD %x, %x", "%r = G_SHL %x, #1", "%r = G_SHL %x, #2"),
    "SUB": ("%r = G_SUB %x, %y", "%n = G_SUB #0, %y\n%r = G_ADD %x, %n", "%r = G_SUB %y, %x"),
    "MUL": ("%r = G_MUL %x, #5", "%a = G_SHL %x, #2\n%r = G_ADD %a, %x", "%a = G_SHL %x, #3\n%r = G_ADD %a, %x"),
    "ABS": ("%r = G_ABS %x", "%n = G_SUB #0, %x\n%r = G_SMAX %x, %n", "%n = G_SUB #0, %x\n%r = G_UMAX %x, %n"),
    "AND": ("%r = G_AND %x, %y", NOT + "%o = G_OR %nx, %ny\n%r = G_XOR %o, #-1", "%r = G_OR %x, %y"),
    "OR": ("%r = G_OR %x, %y", NOT + "%o = G_AND %nx, %ny\n%r = G_XOR %o, #-1", "%r = G_ADD %x, %y"),
    "XOR": ("%r = G_XOR %x, %y", NOT + "%r = G_XOR %nx, %ny", "%r = G_SUB %x, %y"),
    "ABDS": ("%r = G_ABDS %x, %y", "%a = G_SMAX %x, %y\n%b = G_SMIN %x, %y\n%r = G_SUB %a, %b", "%r = G_ABDU %x, %y"),
    "ABDU": ("%r = G_ABDU %x, %y", "%a = G_UMAX %x, %y\n%b = G_UMIN %x, %y\n%r = G_SUB %a, %b", "%r = G_ABDS %x, %y"),
    "SMIN": ("%r = G_SMIN %x, %y", order("slt"), order("ult")),
    "SMAX": ("%r = G_SMAX %x, %y", order("sgt"), order("ugt")),
    "UMIN": ("%r = G_UMIN %x, %y", order("ult"), order("slt")),
    "UMAX": ("%r = G_UMAX %x, %y", order("ugt"), order("sgt")),
    "SAVGFLOOR": ("%r = G_SAVGFLOOR %x, %y", average("S", False), "%r = G_SAVGCEIL %x, %y"),
    "SAVGCEIL": ("%r = G_SAVGCEIL %x, %y", average("S", True), "%r = G_SAVGFLOOR %x, %y"),
    # The sum of the operands can lose its carry.
    "UAVGFLOOR": ("%r = G_UAVGFLOOR %x, %y", average("Z", False), "%a = G_ADD %x, %y\n%r = G_LSHR %a, #1"),
    "UAVGCEIL": ("%r = G_UAVGCEIL %x, %y", average("Z", True), "%r = G_UAVGFLOOR %x, %y"),
    "SCMP": ("%r = G_SCMP %x(i32), %y", three("s"), three("u")),
    "UCMP": ("%r = G_UCMP %x(i32), %y", three("u"), three("s")),
    "UCMP_i2": ("%u:_(i2) = G_UCMP %x(i32), %y\n%r = G_SEXT %u(i2)", three("u"),
                "%u:_(i2) = G_UCMP %x(i32), %y\n%r = G_ZEXT %u(i2)"),
    "SELECT": (order("ult"), order("uge", "%y", "%x"), order("ule", "%y", "%x")),
    "UDIV": ("%r = G_UDIV %x, #8", "%r = G_LSHR %x, #3", "%r = G_ASHR %x, #3"),
    "UREM": ("%r = G_UREM %x, #8", "%r = G_AND %x, #7", "%r = G_SREM %x, #8"),
    "TRUNC": (narrow("G_TRUNC", 16), "%r = G_AND %x, #65535", "%r = G_AND %x, #32767"),
    "TRUNC_i7": (narrow("G_TRUNC", 7), "%r = G_AND %x, #127", "%r = G_AND %x, #255"),
    "ZEXT": (narrow("G_TRUNC", 24), "%a = G_SHL %x, #8\n%r = G_LSHR %a, #8", "%a = G_SHL %x, #8\n%r = G_ASHR %a, #8"),
    "SEXT": (narrow("G_TRUNC", 24, "S"), "%a = G_SHL %x, #8\n%r = G_ASHR %a, #8", "%a = G_SHL %x, #8\n%r = G_LSHR %a, #8"),
    "SEXT_INREG": ("%r = G_SEXT_INREG %x, 8", "%a = G_SHL %x, #24\n%r = G_ASHR %a, #24", "%r = G_AND %x, #255"),
    "TRUNC_SSAT_S": (narrow("G_TRUNC_SSAT_S", 8), "%a = G_SMAX %x, #-128\n%b = G_SMIN %a, #127\n%r = G_AND %b, #255",
                     narrow("G_TRUNC", 8)),
    "TRUNC_SSAT_U": (narrow("G_TRUNC_SSAT_U", 8), "%a = G_SMAX %x, #0\n%r = G_UMIN %a, #255", "%r = G_UMIN %x, #255"),
    "TRUNC_USAT_U": (narrow("G_TRUNC_USAT_U", 8), "%r = G_UMIN %x, #255", "%a = G_SMAX %x, #0\n%r = G_UMIN %a, #255"),
    "ASSERT_ZEXT": ("%r = G_ASSERT_ZEXT %x, 8", "%r = G_AND %x, #255", "%r = G_AND %x, #127"),
    "ASSERT_SEXT": ("%r = G_ASSERT_SEXT %x, 8", "%r = G_SEXT_INREG %x, 8", "%r = G_AND %x, #255"),
    "ASSERT_ALIGN": ("%r = G_ASSERT_ALIGN %x, 16", "%r = G_AND %x, #-16", "%r = G_AND %x, #-32"),
    "SHL": ("%r = G_SHL %x, #3", "%r = G_MUL %x, #8", "%r = G_MUL %x, #4"),
    "LSHR": ("%r = G_LSHR %x, #31", SIGN + "%r = G_ZEXT %q(i1)", SIGN + "%r = G_SEXT %q(i1)"),
    "ASHR": ("%r = G_ASHR %x, #31", SIGN + "%r = G_SEXT %q(i1)", SIGN + "%r = G_ZEXT %q(i1)"),
    "FSHL": ("%r = G_FSHL %x, %y, #8", "%a = G_SHL %x, #8\n%b = G_LSHR %y, #24\n%r = G_OR %a, %b", "%r = G_FSHL %y, %x, #8"),
    "FSHR": ("%r = G_FSHR %x, %y, #8", "%a = G_SHL %x, #24\n%b = G_LSHR %y, #8\n%r = G_OR %a, %b", "%r = G_FSHR %y, %x, #8"),
    "ROTL": ("%r = G_ROTL %x, #8", "%r = G_FSHL %x, %x, #8", "%r = G_ROTR %x, #8"),
    "ROTR": ("%r = G_ROTR %x, #8", "%r = G_ROTL %x, #24", "%r = G_ROTL %x, #8"),
    "CTPOP": ("%r = G_CTPOP %x(i32)", "%b = G_BITREVERSE %x\n%r = G_CTPOP %b(i32)",
              "%b = G_SHL %x, #1\n%r = G_CTPOP %b(i32)"),
    "CTLZ": ("%r = G_CTLZ %x(i32)", "%b = G_BITREVERSE %x\n%r = G_CTTZ %b(i32)", "%r = G_CTTZ %x(i32)"),
    "CTTZ": ("%r = G_CTTZ %x(i32)", "%b = G_BITREVERSE %x\n%r = G_CTLZ %b(i32)", "%r = G_CTLZ %x(i32)"),
    "CTLS": ("%r = G_CTLS %x(i32)", "%g = G_ASHR %x, #31\n%b = G_XOR %x, %g\n%c = G_CTLZ %b(i32)\n%r = G_SUB %c, #1",
             "%g = G_ASHR %x, #31\n%b = G_XOR %x, %g\n%r = G_CTLZ %b(i32)"),
    "CTLZ_ZERO_POISON": ("%r = G_CTLZ_ZERO_POISON %x(i32)", "%r = G_CTLZ %x(i32)", "%r = G_CTTZ %x(i32)"),
    "CTTZ_ZERO_POISON": ("%r = G_CTTZ_ZERO_POISON %x(i32)", "%r = G_CTTZ %x(i32)", "%r = G_CTLZ %x(i32)"),
    "BITREVERSE": ("%a = G_BITREVERSE %x\n%r = G_LSHR %a, #31", "%r = G_AND %x, #1", "%r = G_LSHR %x, #31"),
    "BSWAP": ("%a = G_BSWAP %x\n%r = G_AND %a, #255", "%r = G_LSHR %x, #24", "%r = G_AND %x, #255"),
    "UMULH": ("%r = G_UMULH %x, %y", high("Z"), high("S")),
    "SMULH": ("%r = G_SMULH %x, %y", high("S"), high("Z")),
    "UMULH_shift": ("%r = G_UMULH %x, #16", "%r = G_LSHR %x, #28", "%r = G_LSHR %x, #27"),
    "UADDSAT": ("%r = G_UADDSAT %x, %y", "%a = G_ADD %x, %y\n%c:_(i1) = G_ICMP intpred(ult), %a(i32), %x\n"
                "%r = G_SELECT %c(i1), #-1, %a", "%r = G_ADD %x, %y"),
    "SADDSAT": ("%r = G_SADDSAT %x, #1", "%m = G_SMIN %x, #2147483646\n%r = G_ADD %m, #1", "%r = G_ADD %x, #1"),
    "USUBSAT": ("%r = G_USUBSAT %x, %y", "%m = G_UMAX %x, %y\n%r = G_SUB %m, %y", "%r = G_SUB %x, %y"),
    "SSUBSAT": ("%r = G_SSUBSAT %x, #1", "%r = G_SADDSAT %x, #-1", "%r = G_SUB %x, #1"),
    "USHLSAT": ("%r = G_USHLSAT %x, #1", "%r = G_UADDSAT %x, %x", "%r = G_SHL %x, #1"),
    "SSHLSAT": ("%r = G_SSHLSAT %x, #1", "%r = G_SADDSAT %x, %x", "%r = G_SHL %x, #1"),
    "CLMUL": ("%r = G_CLMUL %x, #3", "%a = G_SHL %x, #1\n%r = G_XOR %a, %x", "%r = G_MUL %x, #3"),
    "CLMULH": ("%r = G_CLMULH %x, #2", "%r = G_LSHR %x, #31", "%r = G_LSHR %x, #30"),
    "CLMULR": ("%r = G_CLMULR %x, #2", "%r = G_LSHR %x, #30", "%r = G_LSHR %x, #31"),
    # Both sides read both inputs, so the poison of an unused half does not count.
    "MERGE_VALUES": ("%w:_(i64) = G_MERGE_VALUES %x(i32), %y(i32)\n%h:_(i64) = G_LSHR %w, #16\n%r = G_TRUNC %h(i64)",
                     "%r = G_FSHR %y, %x, #16", "%r = G_FSHR %x, %y, #16"),
}
PAIRS |= {f"ICMP_{p}": (compare(p), compare(SWAPPED[p], "%y", "%x"), compare(WRONG[p])) for p in SWAPPED}
# The meaning of these opcodes can depend on the LLVM revision (`Operation.stable` of the family). `gmir diff` on two
# supplied files does not know the revision that wrote them, so it gives no proof. The correct pairs are VALID.
# `pinned` has the same pairs for a capture whose record names the pinned compiler. They have a proof there.
NEWER = set("""ABDS ABDU CLMUL CLMULH CLMULR CTLS CTLZ_ZERO_POISON CTTZ_ZERO_POISON SAVGCEIL SAVGFLOOR SCMP TRUNC_SSAT_S
TRUNC_SSAT_U TRUNC_USAT_U UAVGCEIL UAVGFLOOR UCMP""".split())
# The operation has no result for zero, or for a wrong promise. So the correct rewrite has one direction only.
ONE_WAY = {"CTLZ_ZERO_POISON", "CTTZ_ZERO_POISON", "ASSERT_ZEXT", "ASSERT_SEXT", "ASSERT_ALIGN"}
# Widths from one bit to more than 64 bits, on opcodes with a carry, a sign or an order (27B16).
WIDTHS = (1, 7, 8, 24, 64, 96, 128)

# 27B09: rotates and funnel shifts take the count modulo the width. An ordinary shift by the width or more is poison.
COUNTS = {
    "rotl_32": ("%r = G_ROTL %x, #32", "%r = G_XOR %x, #0", PROVED), "rotr_33": ("%r = G_ROTR %x, #33", "%r = G_ROTR %x, #1", PROVED),
    "rotl_31": ("%r = G_ROTL %x, #31", "%r = G_ROTR %x, #1", PROVED),
    "fshl_32": ("%r = G_FSHL %x, %y, #32", "%r = G_XOR %x, #0", PROVED), "fshr_32": ("%r = G_FSHR %x, %y, #32", "%r = G_XOR %y, #0", PROVED),
    "fshl_33": ("%r = G_FSHL %x, %y, #33", "%r = G_FSHL %x, %y, #1", PROVED),
    "fshl_0_wrong": ("%r = G_FSHL %x, %y, #0", "%r = G_FSHR %x, %y, #0", REFUTED),
    "rotl_33_wrong": ("%r = G_ROTL %x, #33", "%r = G_SHL %x, #33", REFUTED),
    # The count of a register, in its width and as eight bits.
    "rotl_mask": ("%r = G_ROTL %x, %y", "%m = G_AND %y, #31\n%r = G_ROTL %x, %m", PROVED),
    "rotl_mask_wrong": ("%r = G_ROTL %x, %y", "%m = G_AND %y, #15\n%r = G_ROTL %x, %m", REFUTED),
    "fshl_narrow_count": ("%n:_(i8) = G_TRUNC %y(i32)\n%r = G_FSHL %x, %y, %n(i8)",
                          "%m = G_AND %y, #31\n%r = G_FSHL %x, %y, %m", PROVED)}


def sized(w, *code):
    """`code` on the operands %a and %b of `w` bits. The result has 32 bits."""
    cast = (lambda n, x: f"%{n} = G_XOR {x}, #0") if w == 32 else (
        lambda n, x: f"%{n}:_(i{w}) = G_{'TRUNC' if w < 32 else 'SEXT'} {x}(i32)")
    return "\n".join([cast("a", "%x"), cast("b", "%y"), *(c.replace("$w", str(w)) for c in code),
                      f"%r = G_{'ZEXT' if w < 32 else 'TRUNC'} %q(i{w})"])


def build():
    out = {}
    for name, (code, good, bad) in PAIRS.items():
        key, correct = name.lower(), VALID if name.removesuffix("_i2") in NEWER else PROVED
        add(out, key, code + TAIL, good + TAIL, correct)
        add(out, key + "_back", good + TAIL, code + TAIL, REFUTED if name in ONE_WAY else correct)
        add(out, key + "_wrong", code + TAIL, bad + TAIL, REFUTED)
    for name, (source, target, expected) in COUNTS.items():
        add(out, name, source + TAIL, target + TAIL, expected)
    for w in WIDTHS:
        plain = "%q:_(i$w) = G_{} %a, %b"
        add(out, f"sub_i{w}", sized(w, plain.format("SUB")) + TAIL,
            sized(w, "%z:_(i$w) = G_XOR %a, %a", "%n:_(i$w) = G_SUB %z, %b", "%q:_(i$w) = G_ADD %a, %n") + TAIL, PROVED)
        add(out, f"or_i{w}", sized(w, plain.format("OR")) + TAIL,
            sized(w, "%m:_(i$w) = G_AND %a, %b", "%e:_(i$w) = G_XOR %a, %b", "%q:_(i$w) = G_OR %m, %e") + TAIL, PROVED)
        add(out, f"or_i{w}_wrong", sized(w, plain.format("OR")) + TAIL, sized(w, plain.format("AND")) + TAIL, REFUTED)
        add(out, f"smax_i{w}", sized(w, plain.format("SMAX")) + TAIL,
            sized(w, "%c:_(i1) = G_ICMP intpred(sgt), %a(i$w), %b", "%q:_(i$w) = G_SELECT %c(i1), %a, %b") + TAIL, PROVED)
        add(out, f"smax_i{w}_wrong", sized(w, plain.format("SMAX")) + TAIL, sized(w, plain.format("UMAX")) + TAIL, REFUTED)
    # Choices of each execution. The search finds a plan for the high bits of the extension only.
    for op, code, expected in (("IMPLICIT_DEF", "%r = G_IMPLICIT_DEF", OPEN), ("FREEZE", "%r = G_FREEZE %x", OPEN),
                               ("ANYEXT", "%h:_(i16) = G_TRUNC %x(i32)\n%r = G_ANYEXT %h(i16)", PROVED)):
        add(out, op.lower(), code + TAIL, "%r = G_XOR %x, #0" + TAIL, expected)
    return out


def pinned():
    """The pairs of the opcodes in `NEWER`, with the verdict for a capture that names the pinned compiler."""
    keys = {k.lower() + end for k in PAIRS if k.removesuffix("_i2") in NEWER for end in ("", "_back", "_wrong")}
    return {n: (a, b, PROVED if want == VALID else want) for n, (a, b, want) in build().items() if n in keys}


CARRY = "%c:_(i1) = G_ICMP intpred(ult), %x(i32), %y\n"
FROZEN = "%f = G_FREEZE %x\n"
BYTE = "%t:_(i8) = G_TRUNC %x(i32)\n%f:_(i8) = G_FREEZE %t\n"


def several():
    """Pairs with the second result of an operation, and with a free value of G_FREEZE, G_ANYEXT or G_IMPLICIT_DEF."""
    out = {}

    def pair(name, source, target, expected):
        add(out, name, source + TAIL, target + TAIL, expected)
    for op, plain in (("SADDE", "ADD"), ("SSUBE", "SUB")):
        key, first = op.lower(), CARRY + f"%r:_(i32), %o:_(i1) = G_{op} %x, %y, %c"
        parts = CARRY + f"%z = G_ZEXT %c(i1)\n%v = G_{plain} %x, %y\n%r = G_{plain} %v, %z"
        pair(f"{key}_value", first, parts, PROVED)
        pair(f"{key}_value_back", parts, first, PROVED)
        pair(f"{key}_value_wrong", first, CARRY + f"%r = G_{plain} %x, %y", REFUTED)
        second = CARRY + f"%v:_(i32), %o:_(i1) = G_{op} %x, %y, %c\n%r = G_ZEXT %o(i1)"
        pair(f"{key}_unsigned", second, second.replace("G_S", "G_U", 1), REFUTED)
        pair(f"{key}_exchanged", second, second.replace("%x, %y, %c", "%y, %x, %c"), PROVED if op == "SADDE" else REFUTED)
    pair("freeze_one_value", FROZEN + "%r = G_XOR %f, %f", "%r = G_CONSTANT i32 0", PROVED)
    pair("freeze_twice", FROZEN + "%r = G_ADD %f, %f", FROZEN + "%r = G_SHL %f, #1", PROVED)
    # The search visits each value of the freeze, so the register has 8 bits.
    pair("freeze_byte_wrong", BYTE + "%r = G_ZEXT %f(i8)", "%a = G_AND %x, #127\n%f = G_FREEZE %a\n%r = G_ADD %f, #0", REFUTED)
    product = "%v:_(i32), %o:_(i1) = G_{}MULO %x, %y\n%r = G_ZEXT %o(i1)"
    pair("umulo_signed", product.format("U"), product.format("S"), REFUTED)
    # A free value covers the upper bits only, and a lower bit is wrong in each execution. The free part has 8 bits.
    pair("anyext_low_part", "%t:_(i24) = G_TRUNC %x(i32)\n%r = G_ANYEXT %t(i24)", "%r = G_AND %x, #65535", REFUTED)
    pair("implicit_def_low_part", "%t:_(i8) = G_TRUNC %x(i32)\n%u:_(i8) = G_IMPLICIT_DEF\n%m:_(i16) = G_MERGE_VALUES %t(i8), %u(i8)\n"
         "%r = G_ZEXT %m(i16)", "%r = G_AND %x, #15", REFUTED)
    return out


def copies():
    """A COPY of 16 bits from a 32-bit register (`BRIDGE.COPY.class`). A register class of AMDGPU has both, so LLVM accepts it.

    The other tables have full copies. `AMB.COPY_PHYS_BITS`: the pin does not say which bits of the register the value has. Both sides read the
    register with one type, so they have one value, and no verdict here depends on its place.
    """
    out = {}
    for bank, name in (("vgpr", "$vgpr0"), ("sgpr", "$sgpr0")):
        def side(*code, name=name):
            return ["bb.0:", f"%0:_(i16) = COPY {name}", *code, "$vgpr1 = COPY %3(i32)", "S_ENDPGM 0, implicit $vgpr1"]
        extended = side("%3:_(i32) = G_ZEXT %0(i16)")
        masked = side("%1:_(i32) = G_ANYEXT %0(i16)", "%2:_(i32) = G_CONSTANT i32 65535", "%3:_(i32) = G_AND %1, %2")
        out[f"class_{bank}"] = extended, masked, PROVED
        out[f"class_{bank}_wrong"] = extended, side("%3:_(i32) = G_SEXT %0(i16)"), REFUTED
    return out
