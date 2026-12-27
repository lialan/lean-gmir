"""MIR pairs for the arithmetic flags (I01, acceptance cases B01 to B08).

Each entry is name: (source, target, expected). `expected` is PROVED or REFUTED
for a verdict about the function, and OPEN for a pair that must get neither.
VALID is a correct pair that the tool does not have to prove. It must not be refuted.
"""
import region_fixtures as fx

PROVED, REFUTED, OPEN, VALID = "PROVED", "REFUTED", "OPEN", "VALID"
TAIL = "\n%s = G_XOR %r, %y"


def add(out, name, source, target, expected, outputs="%s"):
    out[name] = fx.block(source, outputs), fx.block(target, outputs), expected


def shift_folds():
    out = {}
    # The intervening instruction has its own live result on both sides.
    separate = "%a = G_USHLSAT %x, #9\n%b = G_XOR %y, #13\n%s = G_USHLSAT %a, #7"
    combined = "%b = G_XOR %y, #13\n%s = G_USHLSAT %x, #16"
    add(out, "separated", separate, combined, PROVED, "%s %b")
    add(out, "wrong_exponent", separate, combined.replace("#16", "#15"), REFUTED, "%s %b")
    add(out, "wrong_live_result", separate, combined.replace("#13", "#12"), REFUTED, "%s %b")
    chain = "%a = G_SSHLSAT %x, #20\n%s = G_SSHLSAT %a, #20"
    add(out, "signed_endpoint", chain, "%s = G_SSHLSAT %x, #31", PROVED)
    add(out, "illegal_sum", chain, "%s = G_SSHLSAT %x, #40", REFUTED)
    add(out, "wrong_saturation", chain, "%s = G_USHLSAT %x, #31", REFUTED)
    add(out, "left_funnel", "%s = G_FSHL %x, %x, %y", "%s = G_ROTL %x, %y", PROVED)
    add(out, "right_funnel", "%s = G_FSHR %x, %x, %y", "%s = G_ROTR %x, %y", PROVED)
    # The self-funnel lemma alone leaves a goal for the general scalar strategies.
    add(out, "split_funnel", "%s = G_FSHL %x, %x, #8",
        "%a = G_SHL %x, #8\n%b = G_LSHR %x, #24\n%s = G_OR %a, %b", PROVED)
    add(out, "wrong_rotation", "%s = G_FSHR %x, %x, %y", "%s = G_ROTL %x, %y", REFUTED)
    add(out, "invented_exact", "%s = G_LSHR %x, #4", "%s = exact G_LSHR %x, #4", REFUTED)
    return out


def directions(out, name, code, flag, prefix="", right=TAIL):
    """`flag` can be dropped. It cannot be introduced without a reason."""
    plain, flagged = (prefix + code.format(f) + right for f in ("", flag + " "))
    add(out, f"{name}_drop", flagged, plain, PROVED)
    add(out, f"{name}_add", plain, flagged, REFUTED)


def build():
    out = {}
    # B01, B02, B03 and B05: one flag on each operation.
    for op in ("ADD", "SUB", "MUL"):
        for flag in ("nuw", "nsw"):
            directions(out, f"{op.lower()}_{flag}", f"%r = {{}}G_{op} %x, %y", flag)
        # B04: each of the two conditions counts.
        code = f"%r = {{}}G_{op} %x, %y" + TAIL
        nuw, nsw, both, none = (code.format(f) for f in ("nuw ", "nsw ", "nuw nsw ", ""))
        key = op.lower()
        add(out, f"{key}_both_drop", both, none, PROVED)
        add(out, f"{key}_both_to_nuw", both, nuw, PROVED)
        add(out, f"{key}_both_to_nsw", both, nsw, PROVED)
        add(out, f"{key}_nuw_to_nsw", nuw, nsw, REFUTED)
        add(out, f"{key}_nsw_to_nuw", nsw, nuw, REFUTED)
        add(out, f"{key}_nuw_to_both", nuw, both, REFUTED)
        add(out, f"{key}_nsw_to_both", nsw, both, REFUTED)
    # B06: truncation, extension, OR and exact division.
    trunc = "%h:_(i16) = {}G_TRUNC %x(i32)\n%r = G_ZEXT %h(i16)"
    directions(out, "trunc_nuw", trunc, "nuw")
    directions(out, "trunc_nsw", trunc, "nsw")
    directions(out, "trunc_both", trunc, "nuw nsw")
    add(out, "trunc_nuw_to_nsw", trunc.format("nuw ") + TAIL, trunc.format("nsw ") + TAIL, REFUTED)
    add(out, "trunc_nsw_to_nuw", trunc.format("nsw ") + TAIL, trunc.format("nuw ") + TAIL, REFUTED)
    zext = "%h:_(i16) = G_TRUNC %x(i32)\n%r = {}G_ZEXT %h(i16)"
    directions(out, "zext_nneg", zext, "nneg")
    # With `nneg` the two extensions agree. Without it they do not.
    sext = zext.format("").replace("G_ZEXT", "G_SEXT")
    add(out, "zext_nneg_is_sext", zext.format("nneg ") + TAIL, sext + TAIL, PROVED)
    add(out, "zext_is_not_sext", zext.format("") + TAIL, sext + TAIL, REFUTED)
    directions(out, "or_disjoint", "%r = {}G_OR %x, %y", "disjoint")
    for to in ("ADD", "XOR"):
        new = f"%r = G_{to} %x, %y" + TAIL
        add(out, f"or_disjoint_is_{to.lower()}", "%r = disjoint G_OR %x, %y" + TAIL, new, PROVED)
        add(out, f"or_is_not_{to.lower()}", "%r = G_OR %x, %y" + TAIL, new, REFUTED)
    directions(out, "udiv_exact", "%r = {}G_UDIV %x, #12", "exact")
    directions(out, "sdiv_exact", "%r = {}G_SDIV %x, #12", "exact")
    # An exact division by a power of two is a shift. An ordinary signed one rounds to zero.
    ashr = "%r = G_ASHR %x, #2" + TAIL
    add(out, "sdiv_exact_is_ashr", "%r = exact G_SDIV %x, #4" + TAIL, ashr, VALID)
    add(out, "sdiv_is_not_ashr", "%r = G_SDIV %x, #4" + TAIL, ashr, REFUTED)
    # Width one and a width that is no power of two.
    bits = "%p:_({0}) = G_TRUNC %x(i32)\n%q:_({0}) = G_TRUNC %y(i32)\n%o:_({0}) = {{}}{1} %p, %q\n%r = G_ZEXT %o({0})"
    for ty in ("i1", "i7"):
        for op, flag in (("G_ADD", "nuw"), ("G_ADD", "nsw"), ("G_MUL", "nsw"), ("G_OR", "disjoint")):
            directions(out, f"{ty}_{op[2:].lower()}_{flag}", bits.format(ty, op), flag)
    # The limits of the narrow type decide: 64 to 127 fit in seven unsigned bits and not in seven signed bits.
    narrow = "%h:_(i7) = {}G_TRUNC %x(i32)\n%r = G_ZEXT %h(i7)" + TAIL
    add(out, "i7_trunc_nuw_to_nsw", narrow.format("nuw "), narrow.format("nsw "), REFUTED)
    # Other legal widths. The operands get their high bits from the inputs, so each limit can be reached.
    top = ("%p:_({0}) = G_ZEXT %x(i32)\n%q:_({0}) = G_ZEXT %y(i32)\n%k:_({0}) = G_CONSTANT {0} {2}\n"
           "%a:_({0}) = G_SHL %p, %k\n%b:_({0}) = G_SHL %q, %k\n%o:_({0}) = {{}}{1} %a, %b\n"
           "%l:_({0}) = G_LSHR %o, %k\n%r = G_TRUNC %l({0})")
    for ty, at in (("i64", 32), ("i96", 64)):
        for op, flag in (("G_ADD", "nuw"), ("G_ADD", "nsw"), ("G_SUB", "nsw"), ("G_OR", "disjoint")):
            directions(out, f"{ty}_{op[2:].lower()}_{flag}", top.format(ty, op, at), flag)
    for op, flag in (("G_ADD", "nsw"), ("G_MUL", "nuw")):
        directions(out, f"i8_{op[2:].lower()}_{flag}", bits.format("i8", op), flag)
    # The same limits in one arm of a branch.
    split = ("bb.0:\n%x:_(i32) = COPY $vgpr0\n%y:_(i32) = COPY $vgpr1\n%c:_(i1) = G_ICMP intpred(ult), %x(i32), %y\n"
             "G_BRCOND %c(i1), %bb.2\nG_BR %bb.1\n"
             "bb.1:\n%r = {}G_ADD %x, %y\n$vgpr0 = COPY %r(i32)\nS_ENDPGM 0, implicit $vgpr0\n"
             "bb.2:\n$vgpr0 = COPY %y(i32)\nS_ENDPGM 0, implicit $vgpr0")
    for name, old, new, expected in (("drop", "nsw ", "", PROVED), ("add", "", "nsw ", REFUTED)):
        out[f"arm_add_nsw_{name}"] = *(fx.number(split.format(f).splitlines()) for f in (old, new)), expected
    # An unsigned product of two bits always fits.
    add(out, "i1_mul_nuw_add", bits.format("i1", "G_MUL").format("") + TAIL,
        bits.format("i1", "G_MUL").format("nuw ") + TAIL, VALID)
    # B08: a fact about the operands justifies a flag only if it is about these operands and wide enough.
    masked = "%a = G_AND %x, #{}\n%b = G_AND %y, #{}\n%r = {}{} {}" + TAIL
    for name, low, high, flag, op, args, expected in (
            ("or_masked", 15, 240, "disjoint", "G_OR", "%a, %b", PROVED),
            ("or_masks_meet", 31, 240, "disjoint", "G_OR", "%a, %b", REFUTED),
            ("or_other_operand", 15, 240, "disjoint", "G_OR", "%a, %y", REFUTED),
            ("add_masked", 255, 255, "nuw nsw", "G_ADD", "%a, %b", VALID),
            ("add_mask_unsigned", 2**31 - 1, 2**31 - 1, "nuw", "G_ADD", "%a, %b", VALID),
            ("add_mask_signed", 2**31 - 1, 2**31 - 1, "nsw", "G_ADD", "%a, %b", REFUTED),
            ("add_other_operand", 255, 255, "nuw", "G_ADD", "%a, %y", REFUTED)):
        add(out, name, masked.format(low, high, "", op, args), masked.format(low, high, flag + " ", op, args), expected)
    # A value that a flag made poison supports no fact, and poison itself is not undefined behavior.
    unused = "%u = {}G_ADD %x, %y\n%r = G_ADD %x, #1" + TAIL
    add(out, "unused_poison", unused.format(""), unused.format("nuw nsw "), PROVED)
    # The boundary to I04 (division_cases.py). `exact` does not hide a trap: a division by zero is undefined
    # behavior, also if the program does not use the result.
    for name, divisor, expected in (("register", "%y", REFUTED), ("four", "#4", PROVED), ("zero", "#0", REFUTED)):
        for op in ("G_UDIV", "G_SDIV"):
            code = "%r = G_ADD %x, #1\n{}" + TAIL[1:]
            add(out, f"unused_exact_{op[2:].lower()}_{name}", code.format(""),
                code.format(f"%u = exact {op} %x, {divisor}\n"), expected)
    add(out, "unused_exact_sdiv_minus_one", code.format(""), code.format("%u = exact G_SDIV %x, #-1\n"), REFUTED)
    # B07: an illegal flag, or a flag that the function model does not state. The pairs are equal
    # without the flag, so a checker that omits it would give a proof.
    for name, code in dict(
            xor_nuw="%r = {}G_XOR %x, %y|nuw", add_exact="%r = {}G_ADD %x, %y|exact",
            add_disjoint="%r = {}G_ADD %x, %y|disjoint", and_nneg="%r = {}G_AND %x, %y|nneg",
            sext_nneg="%h:_(i16) = G_TRUNC %x(i32)\n%r = {}G_SEXT %h(i16)|nneg",
            zext_nuw="%h:_(i16) = G_TRUNC %x(i32)\n%r = {}G_ZEXT %h(i16)|nuw",
            udiv_nuw="%r = {}G_UDIV %x, #12|nuw", urem_exact="%r = {}G_UREM %x, #12|exact",
            or_mixed="%r = {}G_OR %x, %y|nuw disjoint").items():
        text, _, flag = code.partition("|")
        plain, flagged = (text.format(f) + TAIL for f in ("", flag + " "))
        add(out, f"illegal_{name}_add", plain, flagged, OPEN)
        add(out, f"illegal_{name}_drop", flagged, plain, OPEN)
    less = "%c:_(i1) = {}G_ICMP intpred(ult), %x(i32), %y\n%r = G_ZEXT %c(i1)" + TAIL
    add(out, "icmp_samesign_add", less.format(""), less.format("samesign "), REFUTED)
    add(out, "icmp_samesign_drop", less.format("samesign "), less.format(""), PROVED)
    return out
