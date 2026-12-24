"""MIR pairs for `G_EXTRACT`, `G_INSERT` and the bit fields (Phase 2.7, 27B02 to 27B04).

The format and the four expectations are those of flag_cases.py. An OPEN pair must get no verdict:
constant operands are outside the range that LLVM gives, nothing proves that operands from registers are inside it,
or the verdict depends on the meaning of a poison operand.
READS_MORE has pairs in which the new side reads one more input. An overflowing nsw addition makes that operand poison
and poisons the merged or inserted value (docs/phase26/bit-composition.md, F27-045).
"""
import region_fixtures as fx
from flag_cases import OPEN, PROVED, REFUTED, TAIL, VALID, add

READS_MORE = ("extract_high_back", "extract_i96_back", "insert_extract_0_back", "insert_extract_8_back",
              "insert_extract_24_back")

WIDE = "%w:_(i64) = G_MERGE_VALUES %x(i32), %y(i32)\n"
BYTE = "%b:_(i8) = G_TRUNC %y(i32)\n"
# test_insert_s64_s32_offset16 of llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-insert.mir, before and after the
# legalizer. The registers have numbers here, and nothing else is different.
HEAD = ["bb.0:", "liveins: $vgpr0_vgpr1, $vgpr2", "%0:_(i64) = COPY $vgpr0_vgpr1", "%1:_(i32) = COPY $vgpr2"]
END = ["$vgpr0_vgpr1 = COPY %9(i64)"]


def lowered(shift, mask):
    return HEAD + ["%2:_(i64) = G_ZEXT %1(i32)", f"%3:_(i32) = G_CONSTANT i32 {shift}", "%4:_(i64) = G_SHL %2, %3(i32)",
                   f"%5:_(i64) = G_CONSTANT i64 {mask}", "%6:_(i64) = G_AND %0, %5", "%7:_(i64) = G_OR %6, %4",
                   "%9:_(i64) = COPY %7(i64)"] + END


def both(out, name, source, target, expected, back=None):
    """The two directions of one pair. `back` is the other expectation, if it is different."""
    add(out, name, source + TAIL, target + TAIL, expected)
    if name + "_back" in READS_MORE:
        source = "%base = nsw G_ADD %x, #1\n" + source.replace("%x", "%base")
    add(out, name + "_back", target + TAIL, source + TAIL, back or expected)


def build():
    out = {}
    # 27B04: G_EXTRACT. The first and the last offset, one inside, and an offset that is wrong by one bit.
    both(out, "extract_low", WIDE + "%r = G_EXTRACT %w(i64), 0", "%r = G_XOR %x, #0", PROVED)
    both(out, "extract_high", WIDE + "%r = G_EXTRACT %w(i64), 32", "%r = G_XOR %y, #0", PROVED, REFUTED)
    both(out, "extract_high_off_by_one", WIDE + "%r = G_EXTRACT %w(i64), 31", "%r = G_XOR %y, #0", REFUTED)
    for at in (0, 8, 24):
        field = f"%e:_(i8) = G_EXTRACT %x(i32), {at}\n%r = G_ZEXT %e(i8)"
        both(out, f"extract_byte_{at}", field, f"%a = G_LSHR %x, #{at}\n%r = G_AND %a, #255", PROVED)
        wrong = at + 1 if at < 24 else at - 1
        both(out, f"extract_byte_{at}_off_by_one", field, f"%a = G_LSHR %x, #{wrong}\n%r = G_AND %a, #255", REFUTED)
    both(out, "extract_is_zero_extended", "%e:_(i8) = G_EXTRACT %x(i32), 8\n%r = G_ZEXT %e(i8)",
         "%e:_(i8) = G_EXTRACT %x(i32), 8\n%r = G_SEXT %e(i8)", REFUTED)
    # Other widths: a result of seven bits, a source of 24 bits and a source of 96 bits.
    odd = "%t:_(i24) = G_TRUNC %x(i32)\n%e:_(i7) = G_EXTRACT %t(i24), {}\n%r = G_ZEXT %e(i7)"
    both(out, "extract_i7_i24", odd.format(17), "%a = G_LSHR %x, #17\n%r = G_AND %a, #127", PROVED)
    both(out, "extract_i7_i24_off_by_one", odd.format(16), "%a = G_LSHR %x, #17\n%r = G_AND %a, #127", REFUTED)
    three = "%w:_(i96) = G_MERGE_VALUES %x(i32), %y(i32), %x(i32)\n%r = G_EXTRACT %w(i96), {}"
    both(out, "extract_i96", three.format(32), "%r = G_XOR %y, #0", PROVED, REFUTED)
    both(out, "extract_i96_off_by_one", three.format(33), "%r = G_XOR %y, #0", REFUTED)
    # 27B04: G_INSERT. Insertion then extraction gives the field, and the bits outside do not change.
    insert = BYTE + "%i = G_INSERT %x, %b(i8), {}\n"
    read = "%e:_(i8) = G_EXTRACT %i(i32), {}\n%r = G_ZEXT %e(i8)"
    field, given = "%r = G_ZEXT %b(i8)", "%e:_(i8) = G_EXTRACT %x(i32), {}\n%r = G_ZEXT %e(i8)"
    for at in (0, 8, 24):
        both(out, f"insert_extract_{at}", insert.format(at) + read.format(at), BYTE + field, PROVED, REFUTED)
    both(out, "insert_extract_off_by_one", insert.format(8) + read.format(9), BYTE + field, REFUTED)
    for name, at in (("below", 0), ("above", 16), ("top", 24)):
        both(out, f"insert_keeps_{name}", insert.format(8) + read.format(at), given.format(at), PROVED)
    both(out, "insert_changes_the_field", insert.format(8) + read.format(12), given.format(12), REFUTED)
    lower = BYTE + "%z = G_ZEXT %b(i8)\n%h = G_SHL %z, #{}\n%m = G_AND %x, #{}\n%r = G_OR %m, %h"
    whole = BYTE + "%r = G_INSERT %x, %b(i8), {}"
    both(out, "insert_lowered", whole.format(8), lower.format(8, -65281), PROVED)
    both(out, "insert_lowered_wrong_offset", whole.format(9), lower.format(8, -65281), REFUTED)
    both(out, "insert_lowered_wrong_mask", whole.format(8), lower.format(8, -65409), REFUTED)
    # The example of the assignment: 0xab at bit 8 of 0x12345678 gives 0x1234ab78.
    example = "%k:_(i8) = G_CONSTANT i8 -85\n%c = G_CONSTANT i32 305419896\n%i = G_INSERT %c, %k(i8), {}\n%r = G_XOR %i, %x"
    both(out, "insert_example", example.format(8), f"%r = G_XOR %x, #{0x1234ab78}", PROVED)
    both(out, "insert_example_off_by_one", example.format(9), f"%r = G_XOR %x, #{0x1234ab78}", REFUTED)
    # Poison in one operand makes the complete result poison.
    for name, code in (("base", "%p = {}G_ADD %x, #1\n" + BYTE + "%r = G_INSERT %p, %b(i8), 8"),
                       ("field", "%p = {}G_ADD %y, #1\n%b:_(i8) = G_TRUNC %p(i32)\n%r = G_INSERT %x, %b(i8), 8"),
                       ("source", "%p = {}G_ADD %x, #1\n%e:_(i8) = G_EXTRACT %p(i32), 8\n%r = G_ZEXT %e(i8)")):
        plain, flagged = code.format("") + TAIL, code.format("nuw ") + TAIL
        add(out, f"poison_{name}_drop", flagged, plain, PROVED)
        add(out, f"poison_{name}_add", plain, flagged, REFUTED)
    out["real_insert_s64_s32_16"] = HEAD + ["%9:_(i64) = G_INSERT %0, %1(i32), 16"] + END, \
        lowered(16, -281474976645121), PROVED
    out["real_insert_s64_s32_16_wrong_shift"] = out["real_insert_s64_s32_16"][0], lowered(17, -281474976645121), REFUTED
    # 27B02 with constant operands: the top bit, one bit, the full width, and the sign.
    for op, right in (("UBFX", "LSHR"), ("SBFX", "ASHR")):
        key, code = op.lower(), f"%r = G_{op} %x, #{{}}, #{{}}"
        both(out, f"{key}_top_bit", code.format(31, 1), f"%r = G_{right} %x, #31", PROVED)
        both(out, f"{key}_full_width", code.format(0, 32), "%r = G_XOR %x, #0", PROVED)
        both(out, f"{key}_inside", code.format(4, 4), f"%a = G_SHL %x, #24\n%r = G_{right} %a, #28", PROVED)
        both(out, f"{key}_off_by_one", code.format(4, 4), f"%a = G_SHL %x, #23\n%r = G_{right} %a, #28", REFUTED)
        # 27B03: LLVM gives no result outside the range. No verdict is permitted, also for two equal readings.
        for name, at, size in (("size_zero", 4, 0), ("offset_at_width", 32, 1), ("past_the_end", 31, 2),
                               ("sum_wraps", -1, 2)):
            both(out, f"{key}_{name}", code.format(at, size), "%r = G_XOR %x, %x", OPEN)
    both(out, "field_sign", "%r = G_UBFX %x, #4, #4", "%r = G_SBFX %x, #4, #4", REFUTED)
    dynamic(out)
    return out


# Operands of a field that are in the range for each input: an offset from 0 to 15 and a size from 1 to 16.
LOW = "%o = G_AND %y, #15\n"
SIZE = "%h = G_LSHR %y, #28\n%z = G_ADD %h, #1\n"
# The comparison of a branch bounds the offset in one of the two arms.
GUARD = """bb.0:
%x:_(i32) = COPY $vgpr0
%y:_(i32) = COPY $vgpr1
%k:_(i32) = G_CONSTANT i32 {}
%n:_(i32) = G_CONSTANT i32 4
%m:_(i32) = G_CONSTANT i32 15
%l:_(i32) = G_CONSTANT i32 28
%c:_(i1) = G_ICMP intpred({}), %y(i32), %k
G_BRCOND %c(i1), %bb.2
G_BR %bb.1
bb.1:
$vgpr0 = COPY %y(i32)
S_ENDPGM 0, implicit $vgpr0
bb.2:
{}
$vgpr0 = COPY %r(i32)
S_ENDPGM 0, implicit $vgpr0"""


def guarded(pred, limit, code):
    return fx.number(GUARD.format(limit, pred, code).splitlines())


# The offset and the size come from the arm that ran before: 0 and (y & 15) + 1, or two constants.
JOINED = """bb.0:
%x:_(i32) = COPY $vgpr0
%y:_(i32) = COPY $vgpr1
%k:_(i32) = G_CONSTANT i32 0
%m:_(i32) = G_CONSTANT i32 15
%i:_(i32) = G_CONSTANT i32 1
%w:_(i32) = G_CONSTANT i32 32
%c:_(i1) = G_ICMP intpred(slt), %y(i32), %k
G_BRCOND %c(i1), %bb.2
G_BR %bb.1
bb.1:
%h:_(i32) = G_AND %y, %m
%s1:_(i32) = G_ADD %h, %i
G_BR %bb.3
bb.2:
%o2:_(i32) = G_CONSTANT i32 {}
%s2:_(i32) = G_CONSTANT i32 {}
G_BR %bb.3
bb.3:
%o:_(i32) = G_PHI %k(i32), %bb.1, %o2(i32), %bb.2
%s:_(i32) = G_PHI %s1(i32), %bb.1, %s2(i32), %bb.2
{}
$vgpr0 = COPY %r(i32)
S_ENDPGM 0, implicit $vgpr0"""


def joined(at, size, code):
    return fx.number(JOINED.format(at, size, code).splitlines())


def branch_sizes(out, op, right):
    """27B02: a size whose bound comes from a branch, and an offset and a size that come from two arms."""
    key, field = op.lower() + "_dynamic", f"%r:_(i32) = G_{op} %x, %o(i32), %s"
    clear = f"""%q:_(i32) = G_SUB {{}}, %s
%a:_(i32) = G_{right} %x, %o(i32)
%b:_(i32) = G_SHL %a, %q(i32)
%r:_(i32) = G_{right} %b, %q(i32)"""
    parts = "%i:_(i32) = G_CONSTANT i32 1\n%w:_(i32) = G_CONSTANT i32 32\n%o:_(i32) = G_AND %x, %m\n%s:_(i32) = G_ADD %y, %i\n"
    # y <= 16 gives offset + size <= 15 + 17. With y <= 17 the sum can be 33.
    for name, limit, want in (("", 17, PROVED), ("_too_large", 18, OPEN)):
        out[f"{key}_guarded_size{name}"] = guarded("ult", limit, parts + field), guarded("ult", limit, parts + clear.format("%w")), want
    out[f"{key}_guarded_size_wrong"] = guarded("ult", 17, parts + field), guarded("ult", 17, parts + clear.format("%l")), REFUTED
    # The certificate has one interval for each value. In `_correlated` each arm is in the range, but the largest offset and
    # the largest size come from different arms, so there is no function proof.
    for name, at, size, want in (("", 16, 12, PROVED), ("_correlated", 20, 12, VALID), ("_too_large", 20, 13, OPEN)):
        out[f"{key}_joined{name}"] = joined(at, size, field), joined(at, size, clear.format("%w")), want
    out[f"{key}_joined_wrong"] = joined(16, 12, field), joined(16, 11, field), REFUTED


def dynamic(out):
    """27B02 and 27B03: an offset or a size from a register.

    A claim about such a function also says that no execution leaves the range (integration/region_partial.py). So a
    pair with an operand that the program does not bound is OPEN, also if the two sides are equal in each reading.
    A pair is also OPEN if only the new side has the field: its operand can be poison.
    """
    for op, right in (("UBFX", "LSHR"), ("SBFX", "ASHR")):
        key, code = op.lower() + "_dynamic", f"%r = G_{op} %x, {{}}, {{}}"
        clear = f"%n = G_SUB #32, {{1}}\n%a = G_{right} %x, {{0}}\n%b = G_SHL %a, %n\n%r = G_{right} %b, %n"
        any_bit, any_size = "%o = G_AND %y, #31\n", "%h = G_AND %y, #31\n%z = G_ADD %h, #1\n"
        for name, parts, at, size in (("offset", LOW, "%o", "#4"), ("one_bit", any_bit, "%o", "#1"),
                                      ("size", any_size, "#0", "%z"), ("inner_size", SIZE, "#7", "%z"),
                                      ("both", LOW + SIZE, "%o", "%z")):
            both(out, f"{key}_{name}", parts + code.format(at, size), parts + clear.format(at, size), PROVED, OPEN)
        # The same pairs without a bound, and with a bound that is too large.
        for name, parts, at, size in (("offset_unbounded", "", "%y", "#1"), ("size_unbounded", "", "#0", "%y"),
                                      ("offset_bound_too_large", LOW, "%o", "#18"),
                                      ("size_can_be_zero", "%z = G_AND %y, #15\n", "#0", "%z"),
                                      ("sum_too_large", any_bit + SIZE, "%o", "%z")):
            both(out, f"{key}_{name}", parts + code.format(at, size), parts + clear.format(at, size), OPEN)
            both(out, f"{key}_{name}_same", parts + "%a = G_ADD %x, #0\n" + code.format(at, size).replace("%x", "%a"),
                 parts + code.format(at, size), OPEN)
        # In each of these counterexamples, all operands are defined and in the range.
        both(out, f"{key}_offset_wrong_size", code.format("%y", "#1"), code.format("%y", "#2"), REFUTED)
        both(out, f"{key}_size_wrong_offset", code.format("#1", "%y"), code.format("#2", "%y"), REFUTED)
        both(out, f"{key}_operands_exchanged", code.format("%y", "#4"), code.format("#4", "%y"), REFUTED)
        both(out, f"{key}_off_by_one", LOW + code.format("%o", "#4"),
             LOW + "%w = G_ADD %o, #1\n" + code.format("%w", "#4"), REFUTED)
        both(out, f"{key}_wrong_shift", LOW + SIZE + code.format("%o", "%z"),
             LOW + SIZE + clear.format("%o", "%z").replace("#32", "#31"), REFUTED)
        # The change is in the producer of the offset, and the field is on both sides. If only one side has a producer,
        # the two conditions are equal but have other expressions, and the search has no proof.
        both(out, f"{key}_producer", LOW + "%w = G_ADD %o, #0\n" + code.format("%w", "#4"),
             LOW + "%w = G_XOR %o, #0\n" + code.format("%w", "#4"), PROVED)
        both(out, f"{key}_no_producer", LOW + "%w = G_ADD %o, #0\n" + code.format("%w", "#4"),
             LOW + code.format("%o", "#4"), VALID)
        both(out, f"{key}_producer_wrong", "%w = G_ADD %y, #1\n%o = G_AND %w, #15\n" + code.format("%o", "#4"),
             "%w = G_XOR %y, #1\n%o = G_AND %w, #15\n" + code.format("%o", "#4"), REFUTED)
        # A field that nothing reads. Only the old side can have it.
        dead = f"%d = G_{op} %x, {{}}, #1\n%r = G_XOR %x, #0"
        both(out, f"{key}_dead", LOW + dead.format("%o"), LOW + "%r = G_XOR %x, #0", PROVED, OPEN)
        both(out, f"{key}_dead_unbounded", dead.format("%y"), "%r = G_XOR %x, #0", OPEN)
        # The offset is 32 or more on each input, so the field of one side never has a result.
        both(out, f"{key}_never_in_range", "%r = G_XOR %x, #0", "%o = G_OR %y, #32\n" + code.format("%o", "#1"), OPEN)
        # The bound comes from an earlier block: y <= 28 in the arm with the field.
        new = f"%a:_(i32) = G_{right} %x, %y(i32)\n" + ("%r:_(i32) = G_AND %a, %m" if op == "UBFX" else
                                                       "%b:_(i32) = G_SHL %a, %l(i32)\n%r:_(i32) = G_ASHR %b, %l(i32)")
        old = f"%r:_(i32) = G_{op} %x, %y(i32), %n"
        for name, pred, limit, want in (("guard", "ule", 28, PROVED), ("guard_strict", "ult", 29, PROVED),
                                        ("guard_too_large", "ule", 29, OPEN), ("guard_other_arm", "ugt", 28, OPEN),
                                        ("guard_signed", "sle", 28, OPEN)):
            out[f"{key}_{name}"] = guarded(pred, limit, old), guarded(pred, limit, new), want
        branch_sizes(out, op, right)
        out[f"{key}_guard_wrong"] =guarded("ule", 28, old), guarded("ule", 28, new.replace("%y(i32)", "%n(i32)")), REFUTED
    both(out, "dynamic_field_sign", LOW + "%r = G_UBFX %x, %o, #4", LOW + "%r = G_SBFX %x, %o, #4", REFUTED)
    both(out, "dynamic_field_mask", LOW + "%r = G_UBFX %x, %o, #4", LOW + "%a = G_LSHR %x, %o\n%r = G_AND %a, #15",
         PROVED, OPEN)
    both(out, "dynamic_field_wrong_mask", LOW + "%r = G_UBFX %x, %o, #4", LOW + "%a = G_LSHR %x, %o\n%r = G_AND %a, #7",
         REFUTED)
    # AMDGPURegisterBankInfo::applyMappingBFE for a vector register of 64 bits and a size that is no constant. Five more
    # instructions bound the operands. Without them a correct pair has no verdict.
    head = ["bb.0:", "liveins: $vgpr0_vgpr1, $vgpr2, $vgpr3", "%0:_(i64) = COPY $vgpr0_vgpr1",
            "%1:_(i32) = COPY $vgpr2", "%2:_(i32) = COPY $vgpr3"]
    bound = ["%10:_(i32) = G_CONSTANT i32 31", "%11:_(i32) = G_AND %1, %10", "%12:_(i32) = G_AND %2, %10",
             "%13:_(i32) = G_CONSTANT i32 1", "%14:_(i32) = G_ADD %12, %13"]
    for op, right in (("UBFX", "LSHR"), ("SBFX", "ASHR")):
        for name, parts, at, size in (("", bound, "%11", "%14"), ("_unbounded", [], "%1", "%2")):
            new = head + parts + [f"%3:_(i64) = G_{right} %0, {at}(i32)", "%4:_(i32) = G_CONSTANT i32 {}",
                                  f"%5:_(i32) = G_SUB %4, {size}", "%6:_(i64) = G_SHL %3, %5(i32)",
                                  f"%9:_(i64) = G_{right} %6, %5(i32)"] + END
            old = head + parts + [f"%9:_(i64) = G_{op} %0, {at}(i32), {size}"] + END
            out[f"real_{op.lower()}_s64{name}"] = old, [x.format(64) for x in new], OPEN if name else PROVED
            out[f"real_{op.lower()}_s64{name}_wrong_width"] = old, [x.format(63) for x in new], REFUTED
