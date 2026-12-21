"""MIR pairs for division and remainder (I04, acceptance cases B15 to B20).

The format and the four expectations are those of flag_cases.py. A zero test is `ult 1`, because the
reference in test_flags.py has only that predicate.
"""
import region_fixtures as fx
from flag_cases import OPEN, PROVED, REFUTED, TAIL, VALID, add, directions
from shift_cases import both

OPS = ("UDIV", "SDIV", "UREM", "SREM")
MIN = -2**31

# Functions of `combine-urem-pow-2.mir` and `combine-intdiv.mir` in LLVM, before and after the AMDGPU
# combiners. The registers have numbers here and the types have the new spelling. Nothing else is different.
REAL = {
    "urem_s32_var_const2": (
        ["bb.0:", "liveins: $vgpr0", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = G_CONSTANT i32 2",
         "%2:_(i32) = G_UREM %0, %1", "$vgpr0 = COPY %2(i32)"],
        ["bb.0:", "liveins: $vgpr0", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = G_CONSTANT i32 1",
         "%2:_(i32) = G_AND %0, %1", "$vgpr0 = COPY %2(i32)"], PROVED),
    "urem_s32_var_shl1": (
        ["bb.0:", "liveins: $vgpr0, $vgpr1", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
         "%2:_(i32) = G_CONSTANT i32 1", "%3:_(i32) = G_SHL %2, %1(i32)", "%4:_(i32) = G_UREM %0, %3",
         "$vgpr0 = COPY %4(i32)"],
        ["bb.0:", "liveins: $vgpr0, $vgpr1", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
         "%2:_(i32) = G_CONSTANT i32 1", "%3:_(i32) = G_SHL %2, %1(i32)", "%5:_(i32) = G_CONSTANT i32 -1",
         "%6:_(i32) = G_ADD %3, %5", "%4:_(i32) = G_AND %0, %6", "$vgpr0 = COPY %4(i32)"], REFUTED),
    "urem_s64_var_shl1": (
        ["bb.0:", "liveins: $vgpr0_vgpr1, $vgpr2", "%0:_(i64) = COPY $vgpr0_vgpr1", "%1:_(i32) = COPY $vgpr2",
         "%2:_(i64) = G_CONSTANT i64 1", "%3:_(i64) = G_SHL %2, %1(i32)", "%4:_(i64) = G_UREM %0, %3",
         "$vgpr0_vgpr1 = COPY %4(i64)"],
        ["bb.0:", "liveins: $vgpr0_vgpr1, $vgpr2", "%0:_(i64) = COPY $vgpr0_vgpr1", "%1:_(i32) = COPY $vgpr2",
         "%2:_(i64) = G_CONSTANT i64 1", "%3:_(i64) = G_SHL %2, %1(i32)", "%5:_(i64) = G_CONSTANT i64 -1",
         "%6:_(i64) = G_ADD %3, %5", "%4:_(i64) = G_AND %0, %6", "$vgpr0_vgpr1 = COPY %4(i64)"], REFUTED),
    "udiv_shifted_zero": (
        ["bb.0:", "liveins: $vgpr0, $vgpr1", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
         "%2:_(i32) = G_CONSTANT i32 0", "%3:_(i32) = G_SHL %2, %1(i32)", "%4:_(i32) = G_UDIV %0, %3",
         "$vgpr0 = COPY %4(i32)"],
        ["bb.0:", "liveins: $vgpr0, $vgpr1", "%0:_(i32) = COPY $vgpr0", "%2:_(i32) = G_CONSTANT i32 0",
         "%4:_(i32) = G_UDIV %0, %2", "$vgpr0 = COPY %4(i32)"], VALID)}

# A function with an arm in which the changed code is. The entry block can compute the divisor.
ARM = ("bb.0:\n%x:_(i32) = COPY $vgpr0\n%y:_(i32) = COPY $vgpr1\n{}%c:_(i1) = G_ICMP intpred(ult), %x(i32), %y\n"
       "G_BRCOND %c(i1), %bb.2\nG_BR %bb.1\n"
       "bb.1:\n$vgpr0 = COPY %y(i32)\nS_ENDPGM 0, implicit $vgpr0\n"
       "bb.2:\n{}$vgpr0 = COPY %r(i32)\nS_ENDPGM 0, implicit $vgpr0")


def arm(entry, code):
    return fx.number(ARM.format(*("".join(line + "\n" for line in part.splitlines()) for part in (entry, code))).splitlines())


def lowered(op, x="%x", y="%y", start="%q"):
    """The remainder from the quotient, as LegalizerHelper writes it."""
    return f"{start} = G_{op[0]}DIV {x}, {y}\n%m = G_MUL {start}, {y}\n%r = G_SUB {x}, %m"


def build():
    out = {}
    for op in OPS:
        key, signed = op.lower(), op[0] == "S"
        plain = f"%r = G_{op} %x, %y" + TAIL
        rest = "%r = G_ADD %x, #1" + TAIL
        # B16 and B17: an unused division. The target cannot add one that can be exceptional. Each one can be deleted.
        for name, divisor, there in (("register", "%y", REFUTED), ("zero", "#0", REFUTED), ("seven", "#7", PROVED),
                                     ("minus_one", "#-1", REFUTED if signed else PROVED)):
            both(out, f"{key}_unused_{name}", rest, f"%u = G_{op} %x, {divisor}\n" + rest, there, PROVED)
        # A poison divisor is undefined. A poison dividend is not, but it can be the signed minimum.
        for name, code, there in (
                ("divisor", f"%k = {{}}G_ADD %y, #1\n%u = G_{op} %x, %k\n%r = G_ADD %x, #1", REFUTED),
                ("dividend", f"%k = {{}}G_ADD %x, #1\n%u = G_{op} %k, #3\n%r = G_XOR %x, #1", VALID),
                ("dividend_by_minus_one", f"%k = {{}}G_ADD %x, #2\n%u = G_{op} %k, #-1\n%r = G_ADD %x, #1",
                 REFUTED if signed else VALID)):
            both(out, f"{key}_poison_{name}", code.format("") + TAIL, code.format("nsw ") + TAIL, there, PROVED)
        directions(out, f"{key}_poison_result", f"%k = {{}}G_ADD %x, #1\n%r = G_{op} %k, #3", "nsw")
        # The operands count in their order, and the signed and the unsigned operation differ.
        both(out, f"{key}_swapped", plain, f"%r = G_{op} %y, %x" + TAIL, REFUTED, REFUTED)
        other = {"S": "U", "U": "S"}[op[0]] + op[1:]
        add(out, f"{key}_to_{other.lower()}", plain, f"%r = G_{other} %x, %y" + TAIL, REFUTED)
        add(out, f"{key}_by_3_to_{other.lower()}", plain.replace("%y" + TAIL, "#3" + TAIL),
            f"%r = G_{other} %x, #3" + TAIL, REFUTED)
        # B19: a changed region computes the divisor or the dividend, and the division is the same on both sides.
        for name, use in (("divisor", f"%r = G_{op} %x, %e"), ("dividend", f"%r = G_{op} %e, %x")):
            long, short = "%d = G_AND %y, #255\n%e = G_AND %d, #15\n", "%e = G_AND %y, #15\n"
            both(out, f"{key}_changed_{name}", long + use + TAIL, short + use + TAIL, PROVED, PROVED)
            add(out, f"{key}_wrong_{name}", long + use + TAIL, "%e = G_AND %y, #7\n" + use + TAIL, REFUTED)
        # A changed region before and one after the division.
        chain = f"%d = G_AND %y, #255\n%e = G_AND %d, #15\n%f = G_OR %e, #1\n%q = G_{op} %x, %f\n%g = G_AND %q, #255\n%r = G_AND %g, #15"
        both(out, f"{key}_between_regions", chain + TAIL,
             f"%e = G_AND %y, #15\n%f = G_OR %e, #1\n%q = G_{op} %x, %f\n%r = G_AND %q, #15" + TAIL, PROVED, PROVED)
        # A narrow operation in a wide type. For the signed ones, the wide type has no overflow.
        ext = "G_SEXT" if signed else "G_ZEXT"
        for ty in ("i8", "i16"):
            head = f"%p:_({ty}) = G_TRUNC %x(i32)\n%q:_({ty}) = G_TRUNC %y(i32)\n"
            wide = f"%a = {ext} %p({ty})\n%b = {ext} %q({ty})\n%w = G_{op} %a, %b\n%o:_({ty}) = G_TRUNC %w(i32)\n"
            tail = f"%r = {ext} %o({ty})" + TAIL
            both(out, f"{key}_widen_{ty}", head + f"%o:_({ty}) = G_{op} %p, %q\n" + tail, head + wide + tail, PROVED,
                 REFUTED if signed else PROVED)
        # Other widths: at width one, 1 by 1 is a signed overflow.
        for ty in ("i1", "i7"):
            head = f"%p:_({ty}) = G_TRUNC %x(i32)\n%q:_({ty}) = G_TRUNC %y(i32)\n"
            last = f"%r = G_ZEXT %p({ty})" + TAIL
            add(out, f"{key}_unused_{ty}", head + last, head + f"%u:_({ty}) = G_{op} %p, %q\n" + last, REFUTED)
        for ty, at in (("i64", 32), ("i96", 64)):
            head = (f"%p:_({ty}) = G_ZEXT %x(i32)\n%q:_({ty}) = G_ZEXT %y(i32)\n%k:_(i32) = G_CONSTANT i32 {at}\n"
                    f"%a:_({ty}) = G_SHL %p, %k(i32)\n")
            last = "%r = G_ADD %x, #1" + TAIL
            both(out, f"{key}_unused_{ty}", head + last, head + f"%u:_({ty}) = G_{op} %a, %q\n" + last, REFUTED, PROVED)
    # The remainder from the quotient. The reverse direction needs the shared product, so it is only a valid pair.
    for op in ("UREM", "SREM"):
        key = op.lower()
        add(out, f"{key}_lowered", f"%r = G_{op} %x, %y" + TAIL, lowered(op) + TAIL, PROVED)
        add(out, f"{key}_lowered_back", lowered(op) + TAIL, f"%r = G_{op} %x, %y" + TAIL, PROVED)
        add(out, f"{key}_lowered_by_7", f"%r = G_{op} %x, #7" + TAIL, lowered(op, y="#7") + TAIL, PROVED)
        # B19: the changed remainder reads a changed divisor.
        long, short = "%d = G_AND %y, #255\n%e = G_AND %d, #15\n", "%e = G_AND %y, #15\n"
        both(out, f"{key}_lowered_changed_divisor", long + f"%r = G_{op} %x, %e" + TAIL, short + lowered(op, y="%e") + TAIL,
             PROVED, PROVED)
        add(out, f"{key}_lowered_wrong_divisor", long + f"%r = G_{op} %x, %e" + TAIL,
            short.replace("15", "7") + lowered(op, y="%e") + TAIL, REFUTED)
        # B20: the product with the other operand, and the quotient of the other sign.
        wrong = lowered(op).replace("G_MUL %q, %y", "G_MUL %q, %x")
        add(out, f"{key}_lowered_wrong_product", f"%r = G_{op} %x, %y" + TAIL, wrong + TAIL, REFUTED)
        add(out, f"{key}_lowered_wrong_sign", f"%r = G_{op} %x, %y" + TAIL,
            lowered({"UREM": "SREM", "SREM": "UREM"}[op]) + TAIL, REFUTED)
        # The function keeps the quotient, and the remainder uses it.
        seen = "\n%s = G_XOR %r, %q"
        both(out, f"{key}_reuses_quotient", lowered(op) + seen, f"%q = G_{op[0]}DIV %x, %y\n%r = G_{op} %x, %y" + seen,
             PROVED, PROVED)
    # B18: `exact`. The flag can be dropped and not introduced, and it does not hide a trap.
    for op in ("UDIV", "SDIV"):
        key = op.lower()
        directions(out, f"{key}_exact", f"%r = {{}}G_{op} %x, %y", "exact")
        directions(out, f"{key}_exact_by_4", f"%r = {{}}G_{op} %x, #4", "exact")
        trip = f"%a = {{}}G_{op} %x, #4\n%r = G_SHL %a, #2" + TAIL
        add(out, f"{key}_exact_trip", trip.format("exact "), "%r = G_XOR %x, #0" + TAIL, VALID)
        add(out, f"{key}_ordinary_trip", trip.format(""), "%r = G_XOR %x, #0" + TAIL, REFUTED)
        both(out, f"{key}_unused_exact", "%r = G_ADD %x, #1" + TAIL, f"%u = exact G_{op} %x, #4\n%r = G_ADD %x, #1" + TAIL,
             PROVED, PROVED)
        add(out, f"illegal_exact_{op[0].lower()}rem", f"%r = G_{op[0]}REM %x, %y" + TAIL,
            f"%r = exact G_{op[0]}REM %x, %y" + TAIL, OPEN)
    # B16: the test for zero protects the division. It can be added and not removed.
    test = "%c:_(i1) = G_ICMP intpred(ult), %y(i32), #1\n"
    both(out, "udiv_zero_test", "%r = G_UDIV %x, %y" + TAIL, test + "%q = G_UDIV %x, %y\n%r = G_SELECT %c(i1), %x, %q" + TAIL,
         PROVED, PROVED)
    safe = test + "%d = G_SELECT %c(i1), {}, %y\n%r = G_UDIV %x, %d" + TAIL
    both(out, "udiv_safe_divisor", "%r = G_UDIV %x, %y" + TAIL, safe.format("#1"), PROVED, REFUTED)
    # Constants and equal operands.
    for name, code, value, back in (
            ("udiv_self", "%r = G_UDIV %x, %x", "%r = G_ADD #1, #0", REFUTED),
            ("sdiv_self", "%r = G_SDIV %x, %x", "%r = G_ADD #1, #0", REFUTED),
            ("sdiv_minus_one", "%r = G_SDIV %x, #-1", "%r = G_SUB #0, %x", REFUTED),
            ("srem_minus_one", "%r = G_SREM %x, #-1", "%r = G_AND %x, #0", REFUTED),
            ("urem_one", "%r = G_UREM %x, #1", "%r = G_AND %x, #0", PROVED),
            ("udiv_8", "%r = G_UDIV %x, #8", "%r = G_LSHR %x, #3", PROVED),
            ("urem_8", "%r = G_UREM %x, #8", "%r = G_AND %x, #7", PROVED),
            ("udiv_shl", "%k = G_SHL #1, %y\n%r = G_UDIV %x, %k", "%r = G_LSHR %x, %y", REFUTED),
            ("urem_shl", "%k = G_SHL #1, %y\n%r = G_UREM %x, %k", "%k = G_SHL #1, %y\n%m = G_ADD %k, #-1\n%r = G_AND %x, %m",
             REFUTED),
            ("sdiv_min_divisor", f"%r = G_SDIV %x, #{MIN}", f"%c:_(i1) = G_ICMP intpred(ult), %x(i32), #{MIN}\n"
             "%z = G_XOR %y, %y\n%r = G_SDIV %x, #-2147483648", VALID)):
        both(out, name, code + TAIL, value + TAIL, PROVED if name != "sdiv_min_divisor" else VALID, back)
    # B20: signed rounding. A shift rounds down and a mask is never negative.
    for name, op, target in (
            ("sdiv_4_is_no_shift", "%r = G_SDIV %x, #4", "%r = G_ASHR %x, #2"),
            ("sdiv_4_is_no_logical_shift", "%r = G_SDIV %x, #4", "%r = G_LSHR %x, #2"),
            ("srem_4_is_no_mask", "%r = G_SREM %x, #4", "%r = G_AND %x, #3"),
            # The bias of the correct expansion is 3 for a negative dividend.
            ("sdiv_4_wrong_bias", "%r = G_SDIV %x, #4", "%a = G_ASHR %x, #31\n%b = G_LSHR %a, #31\n%d = G_ADD %x, %b\n%r = G_ASHR %d, #2"),
            # The modulo with the sign of the divisor.
            ("srem_3_is_no_modulo", "%r = G_SREM %x, #3",
             "%a = G_SREM %x, #3\n%b = G_ASHR %a, #31\n%d = G_AND %b, #3\n%r = G_ADD %a, %d"),
            # The quotient of absolute values without the sign of the dividend.
            ("sdiv_3_forgets_the_sign", "%r = G_SDIV %x, #3", "%a = G_ASHR %x, #31\n%b = G_ADD %x, %a\n%d = G_XOR %b, %a\n%r = G_UDIV %d, #3"),
            ("srem_negative_divisor", "%r = G_SREM %x, #-3", "%a = G_SREM %x, #3\n%r = G_SUB #0, %a"),
            ("sdiv_negative_divisor", "%r = G_SDIV %x, #-3", "%r = G_SDIV %x, #3")):
        both(out, name, op + TAIL, target + TAIL, REFUTED, REFUTED)
    both(out, "sdiv_2_expanded", "%r = G_SDIV %x, #2" + TAIL, "%b = G_LSHR %x, #31\n%d = G_ADD %x, %b\n%r = G_ASHR %d, #1" + TAIL,
         VALID, VALID)
    # B19 with control flow. In the arm, the divisor is not zero. In `urem_from_entry`, the changed divisor of the entry
    # block and the changed remainder of the arm are two regions with a port between them.
    urem, udiv = "%r = G_UREM %x, %y", "%r = G_UDIV %x, %y"
    k = "%k = G_CONSTANT i32 {}\n"
    for name, old, new, expected in (
            ("urem_lowered", ("", urem), ("", lowered("UREM")), PROVED),
            ("srem_lowered", ("", "%r = G_SREM %x, %y"), ("", lowered("SREM")), PROVED),
            ("divisor_from_entry", ("%d = G_AND %y, %x", "%r = G_UDIV %x, %d"), ("%d = G_AND %x, %y", "%r = G_UDIV %x, %d"), PROVED),
            ("urem_from_entry", ("%d = G_AND %y, %x", "%r = G_UREM %x, %d"), ("%d = G_AND %x, %y", lowered("UREM", y="%d")), PROVED),
            ("urem_same_divisor", ("%d = G_ADD %y, %x", "%r = G_UREM %x, %d"), ("%d = G_ADD %y, %x", lowered("UREM", y="%d")), PROVED),
            ("unused_safe", ("", "%r = G_ADD %x, %y"), ("", k.format(7) + "%u = G_SDIV %y, %k\n%r = G_ADD %x, %y"), PROVED),
            ("unused_register", ("", "%r = G_ADD %x, %y"), ("", "%u = G_UDIV %y, %x\n%r = G_ADD %x, %y"), REFUTED),
            ("moved_up", ("", udiv), (udiv, ""), REFUTED),
            ("moved_down", (udiv, ""), ("", udiv), VALID),
            ("moved_up_safe", ("", k.format(3) + "%r = G_UDIV %x, %k"), (k.format(3) + "%r = G_UDIV %x, %k", ""), VALID),
            ("unsigned_to_signed",("", "%r = G_UREM %x, %y"), ("", "%r = G_SREM %x, %y"), REFUTED)):
        out["arm_" + name] = arm(*old), arm(*new), expected
    # Real cases. The reverse direction adds the division again.
    for name, (old, new, back) in REAL.items():
        out["real_" + name] = old, new, PROVED if name != "udiv_shifted_zero" else VALID
        out[f"real_{name}_back"] = new, old, back
    return out


__all__ = ["REAL", "VALID", "build"]
