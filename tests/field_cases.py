"""MIR pairs for `G_EXTRACT`, `G_INSERT` and the bit fields (Phase 2.7, 27B02 to 27B04).

The format and the four expectations are those of flag_cases.py. An OPEN pair must get no verdict:
constant operands are outside the range that LLVM gives, or the verdict depends on the meaning of such operands.
READS_MORE is also OPEN: the new side reads one more input. The local statement is false, because this input can
be poison. The default contract of a function also permits poison at the entry, so the function does not refine
either. The search uses defined entry values only, so the tool gives no function verdict.
"""
from flag_cases import OPEN, PROVED, REFUTED, TAIL, add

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
    add(out, name + "_back", target + TAIL, source + TAIL, back or expected)


def build():
    out = {}
    # 27B04: G_EXTRACT. The first and the last offset, one inside, and an offset that is wrong by one bit.
    both(out, "extract_low", WIDE + "%r = G_EXTRACT %w(i64), 0", "%r = G_XOR %x, #0", PROVED)
    both(out, "extract_high", WIDE + "%r = G_EXTRACT %w(i64), 32", "%r = G_XOR %y, #0", PROVED, OPEN)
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
    both(out, "extract_i96", three.format(32), "%r = G_XOR %y, #0", PROVED, OPEN)
    both(out, "extract_i96_off_by_one", three.format(33), "%r = G_XOR %y, #0", REFUTED)
    # 27B04: G_INSERT. Insertion then extraction gives the field, and the bits outside do not change.
    insert = BYTE + "%i = G_INSERT %x, %b(i8), {}\n"
    read = "%e:_(i8) = G_EXTRACT %i(i32), {}\n%r = G_ZEXT %e(i8)"
    field, given = "%r = G_ZEXT %b(i8)", "%e:_(i8) = G_EXTRACT %x(i32), {}\n%r = G_ZEXT %e(i8)"
    for at in (0, 8, 24):
        both(out, f"insert_extract_{at}", insert.format(at) + read.format(at), BYTE + field, PROVED, OPEN)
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


def dynamic(out):
    """27B02 and 27B03: an offset or a size from a register.

    A pair whose verdict depends on the reading of an operand outside the range is OPEN
    (integration/region_partial.py). For example, only the new side has the field.
    """
    for op, right in (("UBFX", "LSHR"), ("SBFX", "ASHR")):
        key, code = op.lower() + "_dynamic", f"%r = G_{op} %x, {{}}, {{}}"
        clear = f"%n = G_SUB #32, {{1}}\n%a = G_{right} %x, {{0}}\n%b = G_SHL %a, %n\n%r = G_{right} %b, %n"
        for name, at, size in (("offset", "%y", "#1"), ("size", "#0", "%y"), ("inner_size", "#7", "%y")):
            both(out, f"{key}_{name}", code.format(at, size), clear.format(at, size), PROVED, OPEN)
        both(out, f"{key}_offset_wrong_size", code.format("%y", "#1"), code.format("%y", "#2"), REFUTED)
        both(out, f"{key}_size_wrong_offset", code.format("#1", "%y"), code.format("#2", "%y"), REFUTED)
        both(out, f"{key}_operands_exchanged", code.format("%y", "#4"), code.format("#4", "%y"), REFUTED)
        # The offset and the size come from other instructions, which the change does not touch.
        parts = "%o = G_AND %y, #31\n%z = G_LSHR %y, #16\n"
        both(out, f"{key}_both", parts + code.format("%o", "%z"), parts + clear.format("%o", "%z"), PROVED, OPEN)
        # The change is in the producer of the offset, and the field is on both sides.
        both(out, f"{key}_producer", "%o = G_ADD %y, #0\n" + code.format("%o", "#4"),
             "%o = G_XOR %y, #0\n" + code.format("%o", "#4"), PROVED)
        both(out, f"{key}_producer_wrong", "%o = G_ADD %y, #1\n" + code.format("%o", "#4"),
             "%o = G_XOR %y, #1\n" + code.format("%o", "#4"), REFUTED)
        # The new side adds a field that nothing reads, or a field in the place of a defined value.
        dead = f"%d = G_{op} %x, %y, #1\n%r = G_XOR %x, #0"
        both(out, f"{key}_dead", dead, "%r = G_XOR %x, #0", PROVED, OPEN)
        # The offset is 32 or more on each input, so the field of the new side never has a result.
        add(out, f"{key}_never_in_range", "%r = G_XOR %x, #0" + TAIL,
            "%o = G_OR %y, #32\n" + code.format("%o", "#1") + TAIL, OPEN)
    both(out, "dynamic_field_sign", "%r = G_UBFX %x, %y, #4", "%r = G_SBFX %x, %y, #4", REFUTED)
    # AMDGPURegisterBankInfo::applyMappingBFE for a vector register of 64 bits and a size that is no constant.
    head = ["bb.0:", "liveins: $vgpr0_vgpr1, $vgpr2, $vgpr3", "%0:_(i64) = COPY $vgpr0_vgpr1",
            "%1:_(i32) = COPY $vgpr2", "%2:_(i32) = COPY $vgpr3"]
    for op, right in (("UBFX", "LSHR"), ("SBFX", "ASHR")):
        new = head + [f"%3:_(i64) = G_{right} %0, %1(i32)", "%4:_(i32) = G_CONSTANT i32 {}", "%5:_(i32) = G_SUB %4, %2",
                      "%6:_(i64) = G_SHL %3, %5(i32)", f"%9:_(i64) = G_{right} %6, %5(i32)"] + END
        old = head + [f"%9:_(i64) = G_{op} %0, %1(i32), %2"] + END
        out[f"real_{op.lower()}_s64"] = old, [x.format(64) for x in new], PROVED
        out[f"real_{op.lower()}_s64_wrong_width"] = old, [x.format(63) for x in new], REFUTED
