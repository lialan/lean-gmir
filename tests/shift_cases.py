"""MIR pairs for the shifts and their flags (I02, acceptance cases B09 to B14).

The format and the four expectations are those of flag_cases.py.
"""
from flag_cases import OPEN, PROVED, REFUTED, TAIL, VALID, add, directions

FLAGS = {"SHL": ("nuw", "nsw", "nuw nsw"), "LSHR": ("exact",), "ASHR": ("exact",)}

# Three functions of `combine-simplify-demanded-bits.mir` in LLVM, before and after the AMDGPU post-legalizer
# combiner. The registers have numbers here, and nothing else is different.
HEAD = ["bb.0:", "liveins: $vgpr0_vgpr1", "%0:_(i64) = COPY $vgpr0_vgpr1", "%1:_(i32) = G_CONSTANT i32 8"]
END = ["$vgpr0_vgpr1 = COPY %9(i64)"]
REAL = {
    "shl_i64_i32": (["%2:_(i64) = G_CONSTANT i64 72057594037927935", "%3:_(i64) = G_AND %0, %2",
                     "%9:_(i64) = nuw nsw G_SHL %3, %1(i32)"], ["%9:_(i64) = G_SHL %0, %1(i32)"]),
    "lshr_i64_i32": (["%2:_(i64) = G_CONSTANT i64 -256", "%3:_(i64) = G_AND %0, %2",
                      "%9:_(i64) = exact G_LSHR %3, %1(i32)"], ["%9:_(i64) = G_LSHR %0, %1(i32)"]),
    "ashr_to_lshr_i64_i32": (["%2:_(i64) = G_CONSTANT i64 65535", "%3:_(i64) = exact G_ASHR %0, %1(i32)",
                              "%9:_(i64) = G_AND %3, %2"],
                             ["%2:_(i64) = G_CONSTANT i64 65535", "%3:_(i64) = G_LSHR %0, %1(i32)",
                              "%9:_(i64) = G_AND %3, %2"])}


def both(out, name, source, target, there, back):
    """The two directions of one pair."""
    add(out, name, source, target, there)
    add(out, name + "_back", target, source, back)


def build():
    out = {}
    for op, flags in FLAGS.items():
        key, code = op.lower(), f"%r = {{}}G_{op} %x, {{}}"
        plain = code.format("", "%y") + TAIL
        # B12: each legal flag can be dropped, and none can be introduced without a reason.
        for flag in flags:
            directions(out, f"{key}_{flag.replace(' ', '_')}", f"%r = {{}}G_{op} %x, %y", flag)
        # B09: the amounts 0, w-1, w and w+1. An amount of w or more gives poison, so each target is correct.
        # The reverse direction is wrong: the source has a value there.
        both(out, f"{key}_by_0", code.format("", "#0") + TAIL, "%r = G_XOR %x, #0" + TAIL, PROVED, PROVED)
        for amount in (32, 33):
            over = code.format("", f"#{amount}") + TAIL
            both(out, f"{key}_by_{amount}_is_7", over, "%r = G_XOR %y, %y\n%s = G_ADD %r, #7", PROVED, REFUTED)
            # B14: a machine that uses only the low five bits of the amount has another result.
            both(out, f"{key}_by_{amount}_wraps", over, code.format("", f"#{amount - 32}") + TAIL, PROVED, REFUTED)
        # B14: the same for an unknown amount, and for a host that gives zero for a large amount.
        both(out, f"{key}_masked_amount", plain, "%m = G_AND %y, #31\n" + code.format("", "%m") + TAIL, PROVED, REFUTED)
        clamp = (f"%v = G_{op} %x, %y\n%c:_(i1) = G_ICMP intpred(ult), %y(i32), #32\n"
                 "%z = G_XOR %y, %y\n%r = G_SELECT %c(i1), %v, %z" + TAIL)
        both(out, f"{key}_large_is_zero", plain, clamp, PROVED, REFUTED)
        # Poison: an unused large shift does nothing, and a poison amount or value gives a poison result.
        rest = "%r = G_ADD %x, #1" + TAIL
        both(out, f"{key}_unused_large", rest, f"%u = G_{op} %x, #32\n" + rest, PROVED, PROVED)
        for name, text in dict(amount=f"%k = {{}}G_ADD %y, #1\n%r = G_{op} %x, %k",
                               value=f"%k = {{}}G_ADD %x, #1\n%r = G_{op} %k, %y").items():
            directions(out, f"{key}_poison_{name}", text, "nuw")
        # The amount has its own type. A truncation of the amount can hide a large amount.
        for name, w, aw in (("i32_i64", "i32", "i64"), ("i16_i32", "i16", "i32"), ("i32_i16", "i32", "i16")):
            value = "%p:_(i32) = G_XOR %x, #0" if w == "i32" else "%p:_(i16) = G_TRUNC %x(i32)"
            wide = "%k:_(i64) = G_ZEXT %y(i32)" if aw == "i64" else (
                "%k:_(i32) = G_XOR %y, #0" if aw == "i32" else "%k:_(i16) = G_TRUNC %y(i32)")
            last = "%r = G_XOR %o, #0" if w == "i32" else "%r = G_ZEXT %o(i16)"
            full = f"{value}\n{wide}\n%o:_({w}) = G_{op} %p, %k({aw})\n{last}" + TAIL
            short = (f"{value}\n{wide}\n%l:_(i8) = G_TRUNC %k({aw})\n%o:_({w}) = G_{op} %p, %l(i8)\n{last}" + TAIL)
            both(out, f"{key}_{name}_short_amount", full, short, PROVED, REFUTED)
        # Other widths. The amount has the type of the value, as in LLVM IR.
        small = ("%p:_({0}) = G_TRUNC %x(i32)\n%q:_({0}) = G_TRUNC %y(i32)\n"
                 f"%o:_({{0}}) = {{{{}}}}G_{op} %p, %q({{0}})\n%r = G_ZEXT %o({{0}})")
        for ty in ("i7", "i8", "i16"):
            for flag in flags[:2]:
                directions(out, f"{ty}_{key}_{flag}", small.format(ty), flag)
        # Width one: the only amount that is not too large is zero.
        both(out, f"i1_{key}", small.format("i1").format("") + TAIL,
             "%p:_(i1) = G_TRUNC %x(i32)\n%r = G_ZEXT %p(i1)" + TAIL, PROVED, REFUTED)
        for ty, at in (("i64", 32), ("i96", 64)):
            large = (f"%p:_({ty}) = G_ZEXT %x(i32)\n%k:_(i32) = G_CONSTANT i32 {at}\n%a:_({ty}) = G_SHL %p, %k(i32)\n"
                     f"%o:_({ty}) = {{}}G_{op} %a, %y(i32)\n%l:_({ty}) = G_LSHR %o, %k(i32)\n%r = G_TRUNC %l({ty})")
            directions(out, f"{ty}_{key}_{flags[0]}", large, flags[0])
    # B12: `nuw` and `nsw` are two conditions.
    left = "%r = {}G_SHL %x, %y" + TAIL
    for old, new, expected in (("nuw nsw", "nuw", PROVED), ("nuw nsw", "nsw", PROVED), ("nuw", "nsw", REFUTED),
                               ("nsw", "nuw", REFUTED), ("nuw", "nuw nsw", REFUTED), ("nsw", "nuw nsw", REFUTED)):
        name = "_to_".join(x.replace("nuw nsw", "both") for x in (old, new))
        add(out, "shl_" + name, left.format(old + " "), left.format(new + " "), expected)
    # B09 at w-1: only one bit of the operand is left.
    bit = "%b = G_LSHR %x, #31\n%c:_(i1) = G_TRUNC %b(i32)\n%r = {} %c(i1)" + TAIL
    both(out, "lshr_by_31", "%r = G_LSHR %x, #31" + TAIL, bit.format("G_ZEXT"), PROVED, PROVED)
    both(out, "ashr_by_31", "%r = G_ASHR %x, #31" + TAIL, bit.format("G_SEXT"), PROVED, PROVED)
    both(out, "shl_by_31", "%r = G_SHL %x, #31" + TAIL, "%b = G_AND %x, #1\n%r = G_SHL %b, #31" + TAIL, PROVED, PROVED)
    # B10: the right shifts differ exactly for a negative operand.
    right = "{}%r = G_{}SHR {}, #4" + TAIL
    both(out, "ashr_is_not_lshr", right.format("", "A", "%x"), right.format("", "L", "%x"), REFUTED, REFUTED)
    positive, negative = "%a = G_AND %x, #2147483647\n", "%a = G_OR %x, #-2147483648\n"
    both(out, "ashr_is_lshr_positive", right.format(positive, "A", "%a"), right.format(positive, "L", "%a"), PROVED, PROVED)
    both(out, "ashr_is_not_lshr_negative", right.format(negative, "A", "%a"), right.format(negative, "L", "%a"),
         REFUTED, REFUTED)
    # B11: with the flag, the inverse shift gives the operand back. The wrong flag does not help.
    for name, first, second, good in (
            ("lshr", "LSHR", "SHL", "exact"), ("ashr", "ASHR", "SHL", "exact"),
            ("shl_nuw", "SHL", "LSHR", "nuw"), ("shl_nsw", "SHL", "ASHR", "nsw")):
        trip = f"%a = {{}}G_{first} %x, #4\n%r = G_{second} %a, #4" + TAIL
        same = "%r = G_XOR %x, #0" + TAIL
        add(out, f"round_trip_{name}", trip.format(good + " "), same, PROVED)
        add(out, f"round_trip_{name}_plain", trip.format(""), same, REFUTED)
        if first == "SHL":
            add(out, f"round_trip_{name}_other", trip.format("nsw " if good == "nuw" else "nuw "), same, REFUTED)
    # A fact about the operand can justify a flag.
    for name, op, low, high, flag, expected in (
            ("lshr_exact", "LSHR", -16, -8, "exact", PROVED), ("ashr_exact", "ASHR", -16, -8, "exact", PROVED),
            ("shl_nuw", "SHL", 2**28 - 1, 2**29 - 1, "nuw", PROVED),
            ("shl_nsw", "SHL", 2**27 - 1, 2**28 - 1, "nsw", PROVED)):
        for suffix, mask, want in (("", low, expected), ("_too_weak", high, REFUTED)):
            text = f"%a = G_AND %x, #{mask}\n%r = {{}}G_{op} %a, #4" + TAIL
            add(out, f"justified_{name}{suffix}", text.format(""), text.format(flag + " "), want)
    # B12 and B07: a flag that is not legal for the shift. Without the flag, the two sides are equal.
    for op, flag in (("SHL", "exact"), ("LSHR", "nuw"), ("LSHR", "nsw"), ("ASHR", "nuw"), ("ASHR", "disjoint")):
        both(out, f"illegal_{op.lower()}_{flag}", f"%r = G_{op} %x, %y" + TAIL, f"%r = {flag} G_{op} %x, %y" + TAIL,
             OPEN, OPEN)
    # B13: real cases, and the same cases with a wrong target.
    for name, (old, new) in REAL.items():
        out["real_" + name] = HEAD + old + END, HEAD + new + END, PROVED
        # The mask makes the `exact` flag of the logical shift correct for each input. The other flags can fail.
        out[f"real_{name}_back"] = HEAD + new + END, HEAD + old + END, PROVED if name == "lshr_i64_i32" else REFUTED
    sign = [HEAD + ["%2:_(i64) = G_CONSTANT i64 -9223372036854775808", f"%3:_(i64) = G_{op} %0, %1(i32)",
                    "%9:_(i64) = G_AND %3, %2"] + END for op in ("ASHR", "LSHR")]
    out["real_ashr_preserve_sign_wrong"] = *sign, REFUTED
    return out


__all__ = ["REAL", "VALID", "build"]
