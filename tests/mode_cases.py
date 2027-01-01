"""MIR pairs for 29A09 to 29A12. The expected verdicts come from LangRef.md, before any run of the product.

`build` maps a name to (cases of tests/data/float-ledger.json, attribute, old body, new body, expected). `attribute` is the text of
`denormal_fpenv`, or None for the default. `expected` is PROVED, REFUTED, the start of the reason for "no verdict", or None if the
answer depends on an open point of tests/data/float-forms.json.

The rules of LangRef.md, "denormal_fpenv": the first entry is the output mode and the second one is the input mode. A flushed
input "must" be zero. A flushed output "may" be zero. The entry `float:` is for f32 only.
"""
import re

import convert_cases
import region_fixtures as fx
from float_cases import KEYWORD, WIDTH, canonical, declared, keep, live, number, observed, trip

PROVED, REFUTED = "PROVED", "REFUTED"
KINDS = {"ieee": ".ieee", "preservesign": ".preserveSign", "positivezero": ".positiveZero"}     # The names of `GMIR.Flush`.
PAIRS = [(a, b) for a in WIDTH for b in WIDTH if WIDTH[a] != WIDTH[b]]


def converted(source, target, patterns, via=None, op=None):
    """Convert each constant pattern. Each result has its own output registers. `via` is a format between the two."""
    lines, copies = [], []

    def add(ty, text):
        lines.append(f"%{len(lines)}:_({ty}) = {text}")
        return f"%{len(lines) - 1}({ty})"
    for k, x in enumerate(patterns):
        value, last = add(source, f"G_FCONSTANT {KEYWORD[source]} f0x{x:0{WIDTH[source] // 4}X}"), source
        for ty in [via, target] if via else [target]:
            value, last = add(ty, f"{op or ('G_FPEXT' if WIDTH[last] < WIDTH[ty] else 'G_FPTRUNC')} {value}"), ty
        w = WIDTH[target]
        copies.append(f"{place(k, w)} = COPY " + add(f"i{max(w, 32)}", ("G_ZEXT " if w == 16 else "G_BITCAST ") + value))
    # The fixture observes the registers that the last instructions copy.
    return lines + copies


def place(k, w):
    return f"$vgpr{2 * k}_vgpr{2 * k + 1}" if w == 64 else f"$vgpr{k}"


def words(values, w=32):
    w = max(w, 32)
    return [f"%{k}:_(i{w}) = G_CONSTANT i{w} {number(x, w)}" for k, x in enumerate(values)] + [
        f"{place(k, w)} = COPY %{k}(i{w})" for k in range(len(values))]


# 29A09: the middle between 1 and the next value (even below), the middle after it (odd below), both with each sign, and the
# values directly below and above a middle.
TO_HALF = [0x3F801000, 0xBF801000, 0x3F803000, 0xBF803000, 0x3F802FFF, 0x3F803001, 0x3F800FFF, 0x3F801001]
TO_BFLOAT = [0x3F808000, 0xBF808000, 0x3F818000, 0xBF818000, 0x3F817FFF, 0x3F818001, 0x3F807FFF, 0x3F808001]
TO_SINGLE = [0x3FF0000010000000, 0xBFF0000010000000, 0x3FF0000030000000, 0xBFF0000030000000, 0x3FF000002FFFFFFF,
             0x3FF0000030000001, 0x3FF000000FFFFFFF, 0x3FF0000010000001]
# 29A10: the least and the largest subnormal value and the least normal value of f16 with both signs, and the same in f32.
HALF_EDGE = [0x0001, 0x8001, 0x03FF, 0x83FF, 0x0400, 0x8400]
HALF_WIDE = [0x33800000, 0xB3800000, 0x387FC000, 0xB87FC000, 0x38800000, 0xB8800000]
HALF_ZERO = [0x0000, 0x8000, 0x0000, 0x8000, 0x0400, 0x8400]
HALF_PLUS = [0x0000, 0x0000, 0x0000, 0x0000, 0x0400, 0x8400]
WIDE_ZERO = [0, 1 << 31, 0, 1 << 31, 0x38800000, 0xB8800000]
WIDE_PLUS = [0, 0, 0, 0, 0x38800000, 0xB8800000]
BFLOAT_EDGE = [0x0001, 0x8001, 0x007F, 0x807F, 0x0080, 0x8080]
BFLOAT_ZERO = [0x0000, 0x8000, 0x0000, 0x8000, 0x0080, 0x8080]
# The f64 value in the middle between the subnormal bf16 values 2 and 3.
MIDDLE, MINUS = 0x37B4000000000000, 1 << 63
# The f64 value in the middle between -0 and the least negative bf16 value.
LEAST = 0xB790000000000000

IN, IN_PLUS = "ieee|preservesign, float: ieee", "ieee|positivezero, float: ieee"
OUT, OUT_PLUS = "preservesign|ieee, float: ieee", "positivezero|ieee, float: ieee"
# 29A10.format_pairs: one mode for all formats, the modes of all formats except f32, and the modes of f32 only.
SPLITS = dict(all="preservesign", base="preservesign, float: ieee", single="float: preservesign", plus="positivezero")


# Named site results. The last three fields are the choice, answer and environment-independent answer.
# A lowered bf16 conversion reads the intermediate f32. A direct conversion has only one rounding.
IEEE, SIGN, PLUS = "ieee", "preservesign", "positivezero"
DIRECT = (False, False, False, False)
WIDE = (True, False, False, False)
STEPPED = (True, False, False, True)
VIA = (IEEE, SIGN, IEEE, IEEE)
SITES = {
    "input_sign": ("f16", "f32", 0x8001, (SIGN, SIGN, IEEE, IEEE), DIRECT, 0, 0x80000000, 0x80000000),
    "input_positive": ("f16", "f32", 0x8001, (PLUS, PLUS, IEEE, IEEE), DIRECT, 0, 0, 0),
    "output_kept": ("f32", "f16", 0xb3800000, (IEEE, IEEE, IEEE, SIGN), DIRECT, 0, 0x8001, 0x8001),
    "output_flushed": ("f32", "f16", 0xb3800000, (IEEE, IEEE, IEEE, SIGN), DIRECT, 1, 0x8000, 0x8000),
    "shift_keeps_bits": ("bf16", "f32", 1, (SIGN, IEEE, IEEE, IEEE), WIDE, 0, 0x10000, None),
    "direct_tie": ("f64", "bf16", MIDDLE, VIA, DIRECT, 0, 2, None),
    "intermediate_odd": ("f64", "bf16", MIDDLE, VIA, WIDE, 0, 3, None),
    "last_step_flush": ("f64", "bf16", MIDDLE, VIA, STEPPED, 0, 0, None),
    "first_step_flush": ("f64", "bf16", MIDDLE, (IEEE, IEEE, SIGN, IEEE), WIDE, 2, 0, None),
    "canon_optional": ("f16", None, 1, (IEEE, SIGN), DIRECT, 0, 1, None),
    "canon_mandated": ("f16", None, 1, (IEEE, SIGN), (False, True, False, False), 0, 0, None),
    "canon_sign": ("f16", None, 0x8001, (PLUS, IEEE), (False, False, True, False), 0, 0x8000, None),
}


# Each pair has a conversion whose meaning depends on the lowering only in the listed modes.
# For an integer shift the subnormal survives. The direct operation flushes it.
# For bf16 -> f64 only the lowered conversion reads the f32 mode.
# For f64 -> bf16 a flush of the intermediate f32 can lose the least bf16.
# For f64 -> f16 an integer lowering keeps the negative sign on underflow.
OPEN_CASTS = {
    ("bf16", "f32"): {"all": (1, 0x10000), "base": (1, 0x10000), "plus": (1, 0x10000)},
    ("f32", "bf16"): {"all": (0x10000, 1), "single": (0x10000, 1), "plus": (0x10000, 1)},
    ("bf16", "f64"): {"base": (1, 0x37A0000000000000), "single": (1, 0)},
    ("f64", "bf16"): {"all": (MIDDLE, 3), "single": (MIDDLE, 0), "plus": (MIDDLE, 3)},
    ("f64", "f16"): {"plus": (MINUS | 1, 0x8000)},
}


# A single multi-output function observes both ends of the subnormal range and
# the first normal. The powers in each row have the same exact value in both formats.
# Each row gives (least subnormal, greatest subnormal, least normal) of the narrower format.
EXTENDED = {
    ("f16", "f32"): (0x33800000, 0x387fc000, 0x38800000),
    ("f16", "f64"): (0x3e70000000000000, 0x3f0ff80000000000, 0x3f10000000000000),
    ("bf16", "f32"): (0x10000, 0x7f0000, 0x800000),
    ("bf16", "f64"): (0x37a0000000000000, 0x380fc00000000000, 0x3810000000000000),
    ("f32", "f64"): (0x36a0000000000000, 0x380fffffc0000000, 0x3810000000000000),
}


def format_pairs():
    """29A10. Specify simultaneous live-outs directly, including signs on underflow."""
    c = {}
    for a, b in PAIRS:
        narrow, wide = sorted((a, b), key=WIDTH.get)
        least, greatest, normal = EXTENDED[narrow, wide]
        step = 1 << dict(f16=10, bf16=7, f32=23)[narrow]
        for key, attribute in SPLITS.items():
            name = f"pair_{a}_{b}_{key}"
            sign, result_sign = 1 << (WIDTH[a] - 1), 1 << (WIDTH[b] - 1)
            base, single = key != "single", key != "base"
            flush = single if narrow == "f32" else base
            good = {}

            def both(x, y, lose_sign=False):
                good[x] = y
                good[sign | x] = 0 if lose_sign else result_sign | y

            if a == narrow:
                # A shifted bf16 can disagree with a flushed input. For extension
                # to f32 only, the output mode can still permit a common zero.
                if a != "bf16" or base == single or (b == "f32" and single):
                    zero = flush or (a == "bf16" and single)
                    both(1, 0 if zero else least, key == "plus")
                    both(step - 1, 0 if zero else greatest, key == "plus")
                both(step, normal)
            else:
                # Source underflow. Truncating f32 to bf16 can round the greatest
                # subnormal up to a normal unless f32 inputs have been flushed.
                positive = key == "plus"
                if positive and (a, b) in (("f64", "f16"), ("f32", "bf16")):
                    good[1] = 0  # An integer lowering can retain the negative sign.
                else:
                    both(1, 0, positive)
                if (a, b) == ("f32", "bf16"):
                    if not single:
                        both(0x7fffff, step)
                else:
                    source_normal = 1 << (23 if a == "f32" else 52)
                    if positive and (a, b) == ("f64", "f16"):
                        good[source_normal - 1] = 0
                    else:
                        both(source_normal - 1, 0, positive)
                    if positive and b == "bf16":
                        # Round-to-odd makes -minNormal64 a negative f32 subnormal.
                        # A final input flush can discard the sign of its rounded zero.
                        good[source_normal] = 0
                    else:
                        both(source_normal, 0)
                # Destination underflow. An intermediate flush in f32 alone
                # gives no common result for a nonzero bf16 subnormal.
                if b != "bf16" or not single or base:
                    both(least, 0 if flush else 1, positive)
                    both(greatest, 0 if flush else step - 1, positive)
                both(normal, step)
            ids = ("29A10.format_pairs",)
            c[name] = ids, attribute, converted(a, b, good), words(good.values(), WIDTH[b]), PROVED
            # A mandatory input flush excludes the exact widening. Otherwise the
            # low bit cannot survive a widening or appear on underflow to zero.
            exact = least if a == narrow else 0
            wrong = exact if a == narrow and flush and (a != "bf16" or b == "f64" and single) else exact ^ 1
            c[name + "_wrong"] = ids, attribute, converted(a, b, [1]), words([wrong], WIDTH[b]), REFUTED
            if key in OPEN_CASTS.get((a, b), {}):
                x, y = OPEN_CASTS[a, b][key]
                c[name + "_open"] = ids, attribute, converted(a, b, [x]), words([y], WIDTH[b]), None
    return c


def constant_read(second, op="G_FPEXT"):
    """Two reads of the conversion of the least bf16 value. `second` makes an own conversion for the second read."""
    other = [f"%2:_(f32) = {op} %0(bf16)"] if second else []
    return ["%0:_(bf16) = G_FCONSTANT bfloat f0x0001", f"%1:_(f32) = {op} %0(bf16)", *other, "%3:_(i32) = G_BITCAST %1(f32)",
            f"%4:_(i32) = G_BITCAST {'%2' if second else '%1'}(f32)", "$vgpr0 = COPY %3(i32)", "$vgpr1 = COPY %4(i32)"]


def canonicalized(ty, patterns):
    return converted(ty, ty, patterns, op="G_FCANONICALIZE")


def wide_trips():
    """29A11: the trips through `f64` of convert_cases.py in another mode. A flush of the operand changes the value."""
    cases = convert_cases.build()
    return {f"trip_{ty}_f64_{key}": (("29A11.changed",), attribute, *cases[f"trip_{ty}_f64"][1:3], want)
            for key, attribute, want, types in (("output", "preservesign|ieee", PROVED, ("f32", "f16", "bf16")),
                                                ("flush", "preservesign", REFUTED, ("f32", "f16", "bf16"))) for ty in types}


def build():
    c = dict(
        # 29A09: round to nearest, ties to even.
        round_half=(("29A09.ties", "29A09.near"), None, converted("f32", "f16", TO_HALF), words(
            [0x3C00, 0xBC00, 0x3C02, 0xBC02, 0x3C01, 0x3C02, 0x3C00, 0x3C01]), PROVED),
        round_bfloat=(("29A09.ties", "29A09.near"), None, converted("f32", "bf16", TO_BFLOAT), words(
            [0x3F80, 0xBF80, 0x3F82, 0xBF82, 0x3F81, 0x3F82, 0x3F80, 0x3F81]), PROVED),
        round_single=(("29A09.ties", "29A09.near"), None, converted("f64", "f32", TO_SINGLE), words(
            [0x3F800000, 0xBF800000, 0x3F800002, 0xBF800002, 0x3F800001, 0x3F800002, 0x3F800000, 0x3F800001]), PROVED),
        truncate_positive=(("29A09.truncation",), None, converted("f32", "f16", [0x3F803000]), words([0x3C01]), REFUTED),
        truncate_negative=(("29A09.truncation",), None, converted("f32", "f16", [0xBF803000]), words([0xBC01]), REFUTED),
        truncate_bfloat=(("29A09.truncation",), None, converted("f32", "bf16", [0x3F818000]), words([0x3F81]), REFUTED),
        truncate_single=(("29A09.truncation",), None, converted("f64", "f32", [0x3FF0000030000000]), words([0x3F800001]), REFUTED),
        away_from_even=(("29A09.ties",), None, converted("f32", "f16", [0x3F801000]), words([0x3C01]), REFUTED),
        # f64 to f16 or bf16 is one rounding, and through f32 there are two.
        one_rounding=(("29A09.near",), None, converted("f64", "bf16", [0x3FF0100000000001]), words([0x3F81]), PROVED),
        two_roundings=(("29A09.near",), None, converted("f64", "f16", [0x3FF0020000000001]),
                       converted("f64", "f16", [0x3FF0020000000001], via="f32"), REFUTED),
        # 29A10, input: the operand is zero, and the mode gives the sign.
        input_default=(("29A10.input",), None, converted("f16", "f32", HALF_EDGE), words(HALF_WIDE), PROVED),
        input_preserve=(("29A10.input",), IN, converted("f16", "f32", HALF_EDGE), words(WIDE_ZERO), PROVED),
        input_positive=(("29A10.input",), IN_PLUS, converted("f16", "f32", HALF_EDGE), words(WIDE_PLUS), PROVED),
        input_kept=(("29A10.input",), IN, converted("f16", "f32", [0x0001]), words([0x33800000]), REFUTED),
        input_kept_largest=(("29A10.input",), IN, converted("f16", "f32", [0x83FF]), words([0xB87FC000]), REFUTED),
        input_normal=(("29A10.input",), IN, converted("f16", "f32", [0x0400]), words([0]), REFUTED),
        input_sign=(("29A10.input",), IN, converted("f16", "f32", [0x8001]), words([0]), REFUTED),
        double_input=(("29A10.input",), IN_PLUS, converted("f64", "f32", [0x8000000000000001, 0x800FFFFFFFFFFFFF]), words([0, 0]),
                      PROVED),
        # 29A10, output: a flush is permitted and not mandatory.
        output_preserve=(("29A10.output",), OUT, converted("f32", "f16", HALF_WIDE), words(HALF_ZERO), PROVED),
        output_kept=(("29A10.output",), OUT, converted("f32", "f16", HALF_WIDE), words(HALF_EDGE), PROVED),
        output_positive=(("29A10.output",), OUT_PLUS, converted("f32", "f16", HALF_WIDE), words(HALF_PLUS), PROVED),
        output_sign=(("29A10.output",), OUT_PLUS, converted("f32", "f16", [0xB3800000]), words([0x8000]), REFUTED),
        output_normal=(("29A10.output",), OUT, converted("f32", "f16", [0x38800000]), words([0]), REFUTED),
        # The new side can flush, and the old side cannot.
        output_choice=(("29A10.output",), OUT, words([0x0001]), converted("f32", "f16", [0x33800000]), REFUTED),
        # Two operations have two choices, also without a NaN. One operation has one.
        output_split=(("29A10.output",), "float: preservesign|ieee", constant_read(False), constant_read(True), REFUTED),
        output_merge=(("29A10.output",), "float: preservesign|ieee", constant_read(True), constant_read(False), PROVED),
        # The output mode of f16 does not change an f16 operand, and the input mode does not change an f16 result.
        output_mode_reads=(("29A10.separate",), OUT, converted("f16", "f32", HALF_EDGE), words(HALF_WIDE), PROVED),
        output_mode_no_read=(("29A10.separate",), OUT, converted("f16", "f32", [0x0001]), words([0]), REFUTED),
        input_mode_writes=(("29A10.separate",), IN, converted("f32", "f16", HALF_WIDE), words(HALF_EDGE), PROVED),
        input_mode_no_write=(("29A10.separate",), IN, converted("f32", "f16", [0x33800000]), words([0]), REFUTED),
        # G_FCANONICALIZE. With an input flush the two texts of `flush-canonicalize` agree.
        canonicalize_flush=(("29A10.input",), "preservesign", canonicalized("f16", HALF_EDGE), words(HALF_ZERO), PROVED),
        canonicalize_default=(("29A10.input",), None, canonicalized("f16", HALF_EDGE), words(HALF_EDGE), PROVED),
        canonicalize_kept=(("29A10.input",), "preservesign", canonicalized("f16", [0x0001]), words([0x0001]), REFUTED),
        canonicalize_output=(("29A10.output",), OUT, canonicalized("f16", HALF_EDGE), words(HALF_ZERO), PROVED),
        canonicalize_output_kept=(("29A10.output",), OUT, canonicalized("f16", [0x0001]), words([0x0001]), None),
        canonicalize_sign=(("29A10.output",), "positivezero", canonicalized("f16", [0x8001]), words([0x0000]), None),
        # The operation of bf16 goes through f32, and each of its three steps has a flush of its own. So it has a meaning only if the
        # modes of bf16 and f32 are the default ones. The first refused pair is correct: the G_FPEXT flushes its result to +0.
        canonicalize_bfloat=(("29A10.input",), None, canonicalized("bf16", BFLOAT_EDGE), words(BFLOAT_EDGE), PROVED),
        canonicalize_bfloat_wrong=(("29A10.input",), None, canonicalized("bf16", [0x8001]), words([0x0000]), REFUTED),
        **{f"canonicalize_bfloat_{key}": (("29A10.format_pairs",), attribute, canonicalized("bf16", xs), words(ys),
                                          "fp-environment-open: G_FCANONICALIZE of bf16")
           for key, attribute, xs, ys in (
               ("path", "positivezero|preservesign", [0x8001], [0x0000]), ("flush", "preservesign", BFLOAT_EDGE, BFLOAT_ZERO),
               ("plus", "positivezero", [0x8001], [0x0001]), ("input", "ieee|preservesign", [0x0001], [0x0001]),
               ("output", "preservesign|ieee", BFLOAT_EDGE, BFLOAT_EDGE), ("base", "preservesign, float: ieee", [0x0001], [0x0000]),
               ("single", "float: preservesign", [0x0001], [0x0001]), ("normal", "preservesign", [0x3F80], [0x3F80]))},
        canonicalize_bfloat_merge=(("29A10.format_pairs",), "positivezero|ieee", canonical(True, "bf16"), canonical(False, "bf16"),
                                   "fp-environment-open: G_FCANONICALIZE of bf16"),
        canonicalize_bfloat_dynamic=(("29A12.dynamic",), "float: dynamic", canonicalized("bf16", [0x3F80]), words([0x3F80]),
                                     "fp-environment: a dynamic"),
        canonicalize_merge=(("29A10.output",), "preservesign", canonical(True, "f16"), canonical(False, "f16"), PROVED),
        # `flush-widened`: a direct conversion between bf16 and f32 is a shift in the lowering, so it keeps a subnormal operand.
        **{f"shift_{key}_{name}": (("29A10.format_pairs",), attribute, converted(a, b, [x]), words([y]), want)
           for key, attribute, zero in (("input", "ieee|preservesign", None), ("all", "preservesign", PROVED))
           for name, a, b, x, y, want in (
               ("kept", "bf16", "f32", 0x0001, 0x00010000, None), ("zero", "bf16", "f32", 0x0001, 0, zero),
               ("wrong", "bf16", "f32", 0x0001, 0x00020000, REFUTED), ("normal", "bf16", "f32", 0x0080, 0x00800000, PROVED),
               ("narrow_kept", "f32", "bf16", 0x00010000, 0x0001, None), ("narrow_zero", "f32", "bf16", 0x00010000, 0, zero),
               ("narrow_wrong", "f32", "bf16", 0x00010000, 0x0002, REFUTED))},
        # `flush-widened`: the lowering of f64 to bf16 has an f32 value, and it is subnormal here. The first operand is the middle
        # between the bf16 values 2 and 3. An input flush of f32 makes the comparison of the lowering wrong, so it returns the odd
        # value, or a zero if its last step also reads f32 in that mode. An output flush of f32 gives a zero.
        **{f"via_{key}_{name}": (("29A10.format_pairs",), attribute, converted("f64", "bf16", [x]), words([y]), want)
           for key, attribute, rows in (
               ("input", "float: ieee|preservesign", (
                   ("even", MIDDLE, 0x0002, None), ("odd", MIDDLE, 0x0003, None), ("wrong", MIDDLE, 0x0004, REFUTED),
                   ("zero", MIDDLE, 0x0000, None), ("minus_even", MIDDLE | MINUS, 0x8002, None),
                   ("minus_odd", MIDDLE | MINUS, 0x8003, None), ("minus_wrong", MIDDLE | MINUS, 0x0003, REFUTED),
                   # The f32 result of a value directly below the middle is the middle itself.
                   ("below", MIDDLE - 1, 0x0002, None), ("above", MIDDLE + 1, 0x0003, None), ("above_wrong", MIDDLE + 1, 0x0002, REFUTED),
                   ("exact", 0x37B0000000000000, 0x0002, None), ("exact_wrong", 0x37B0000000000000, 0x0003, REFUTED),
                   # The f32 value is a zero or normal, so each step is the exact one.
                   ("normal", 0x3FF0100000000000, 0x3F80, PROVED), ("least", 0x3810000000000000, 0x0080, PROVED))),
               ("output", "float: preservesign|ieee", (
                   ("even", MIDDLE, 0x0002, PROVED), ("odd", MIDDLE, 0x0003, REFUTED), ("zero", MIDDLE, 0x0000, None),
                   ("normal", 0x3FF0100000000000, 0x3F80, PROVED))),
               ("both", "float: preservesign", (
                   ("even", MIDDLE, 0x0002, None), ("odd", MIDDLE, 0x0003, None), ("zero", MIDDLE, 0x0000, None),
                   ("wrong", MIDDLE, 0x0004, REFUTED))),
               # Two choices: the f32 result and the bf16 result. LangRef.md rounds LEAST to -0. The lowering has 0x8001, and it
               # can keep the f32 value and flush the bf16 value to +0.
               ("two", "positivezero|ieee, float: preservesign", (
                   ("kept", LEAST, 0x8001, None), ("last", LEAST, 0x0000, None), ("first", LEAST, 0x8000, PROVED),
                   ("wrong", LEAST, 0x8002, REFUTED), ("sign", LEAST, 0x0001, REFUTED), ("middle_even", MIDDLE | MINUS, 0x8002, None),
                   ("middle_odd", MIDDLE | MINUS, 0x8003, None), ("middle_last", MIDDLE | MINUS, 0x0000, None),
                   ("middle_first", MIDDLE | MINUS, 0x8000, None), ("middle_wrong", MIDDLE | MINUS, 0x8001, REFUTED))),
               ("swapped", "preservesign|ieee, float: positivezero", (
                   ("kept", LEAST, 0x8001, None), ("last", LEAST, 0x8000, None), ("first", LEAST, 0x0000, None),
                   ("wrong", LEAST, 0x0001, REFUTED))),
               ("base", "preservesign, float: ieee", (
                   ("even", MIDDLE, 0x0002, PROVED), ("zero", MIDDLE, 0x0000, PROVED), ("odd", MIDDLE, 0x0003, REFUTED))))
           for name, x, y, want in rows},
        # 29A11: one pair of functions, and another answer in another environment.
        trip_f16_default=(("29A11.changed",), None, trip("f16"), keep("f16"), PROVED),
        trip_f16_flush32=(("29A11.changed",), "float: preservesign", trip("f16"), keep("f16"), PROVED),
        trip_f16_output=(("29A11.changed",), "preservesign|ieee", trip("f16"), keep("f16"), PROVED),
        trip_f16_flush=(("29A11.changed",), "preservesign", trip("f16"), keep("f16"), REFUTED),
        trip_f16_plus=(("29A11.changed",), "positivezero", trip("f16"), keep("f16"), REFUTED),
        trip_bf16_default=(("29A11.changed",), None, trip("bf16"), keep("bf16"), PROVED),
        trip_bf16_output=(("29A11.changed",), "preservesign|ieee", trip("bf16"), keep("bf16"), PROVED),
        # The text demands the flush of the `f32` operand. The lowering of the pin is `(x << 16) >> 16`, which keeps the value.
        trip_bf16_flush32=(("29A11.changed",), "float: preservesign", trip("bf16"), keep("bf16"), None),
        trip_bf16_flush=(("29A11.changed",), "preservesign", trip("bf16"), keep("bf16"), None),
        merge_flush32=(("29A11.changed",), "float: preservesign", observed(True), observed(False), PROVED),
        split_flush32=(("29A11.changed",), "float: preservesign", observed(False), observed(True), REFUTED),
        dynamic=(("29A12.dynamic",), "dynamic", trip("f16"), keep("f16"), "fp-environment: a dynamic"),
        dynamic_single=(("29A12.dynamic",), "float: ieee|dynamic", trip("f16"), keep("f16"), "fp-environment: a dynamic"),
    )
    c = {name: (ids, attribute, *live(old, new), want) for name, (ids, attribute, old, new, want) in {**c, **format_pairs()}.items()}
    return {**c, **wide_trips()}


# 29A12: a function has an instruction whose meaning is not only its result, and nothing uses that result.
LIMITS = {
    "strict_add": ("strict", "fp-strict: G_STRICT_FADD", "%2:_(f32) = G_STRICT_FADD %1, %1"),
    "strict_add_quiet": ("strict", "fp-strict: G_STRICT_FADD", "%2:_(f32) = nofpexcept G_STRICT_FADD %1, %1"),
    "strict_sqrt": ("strict", "fp-strict: G_STRICT_FSQRT", "%2:_(f32) = G_STRICT_FSQRT %1"),
    "get_rounding": ("rounding", "fp-environment-access: G_GET_ROUNDING", "%2:_(i32) = G_GET_ROUNDING"),
    "set_rounding": ("rounding", "fp-environment-access: G_SET_ROUNDING", "G_SET_ROUNDING %0(i32)"),
    "get_mode": ("rounding", "fp-environment-access: G_GET_FPMODE", "%2:_(i32) = G_GET_FPMODE"),
    "set_mode": ("rounding", "fp-environment-access: G_SET_FPMODE", "G_SET_FPMODE %0(i32)"),
    "reset_mode": ("rounding", "fp-environment-access: G_RESET_FPMODE", "G_RESET_FPMODE"),
    "get_environment": ("rounding", "fp-environment-access: G_GET_FPENV", "%2:_(i64) = G_GET_FPENV"),
    "set_environment": ("rounding", "fp-environment-access: G_SET_FPENV", "G_SET_FPENV %4(i64)"),
    "reset_environment": ("rounding", "fp-environment-access: G_RESET_FPENV", "G_RESET_FPENV"),
    "round_upward": ("rounding", "fp-rounding-mode: G_INTRINSIC_FPTRUNC_ROUND", "%2:_(f16) = G_INTRINSIC_FPTRUNC_ROUND %1(f32), 2"),
}


# A known limit (docs/supported.md): AMDGPU does not support `positivezero`, so the product gives no verdict in this mode. The tables
# keep the verdict of LangRef.md.
POSITIVE_ZERO = "unsupported floating-point environment"


def undecided(attribute):
    return "positivezero" in (attribute or "")


def limited(line=None, twice=False):
    """A function that negates `$vgpr0`, with one more instruction. `twice` gives another correct form of the negation."""
    code = ["%5:_(f32) = G_FNEG %1", "%6:_(f32) = G_FNEG %5", "%3:_(f32) = G_FNEG %6"] if twice else ["%3:_(f32) = G_FNEG %1"]
    return live(["%0:_(i32) = COPY $vgpr0", "%4:_(i64) = G_CONSTANT i64 0", "%1:_(f32) = G_BITCAST %0(i32)", *([line] if line else []),
                 *code, "$vgpr0 = COPY %3(f32)"])[0]


def machine_mode(attribute):
    """`machineFunctionInfo` for `denormal_fpenv(attribute)`. SIMachineFunctionInfo.h, SIMode: a field is false for
    `preservesign` only, and LLVM does not print a true field."""
    base, single = "ieee|ieee", None
    for part in (attribute or base).split(", "):
        if part.startswith("float: "):
            single = part.removeprefix("float: ")
        else:
            base = part
    fields = []
    for key, pair in (("fp32", single or base), ("fp64-fp16", base)):
        output, _, given = pair.partition("|")
        fields += [f"    {key}-{side}-denormals: false\n" for side, kind in (("input", given or output), ("output", output))
                   if kind == "preservesign"]
    return "machineFunctionInfo:\n  mode:\n" + "".join(fields) if fields else ""


def moded(functions):
    """A snapshot from before the legalizer, as LLVM prints it. `functions` maps a name to (body, attribute)."""
    text = fx.module({name: body for name, (body, _) in functions.items()}, legalized=False)
    head, *parts = text.split("---\nname:")
    group = re.search(r"  attributes #0 = \{ (.*) \}\n", head)
    groups = ""
    for k, (name, (_, attribute)) in enumerate(functions.items(), 1):
        head = head.replace(f"define void @{name}() #0 ", f"define void @{name}() #{k} ")
        extra = f"denormal_fpenv({attribute}) " if attribute else ""
        groups += f"  attributes #{k} = {{ {extra}{group[1]} }}\n"
        parts[k - 1] = parts[k - 1].replace("body:", machine_mode(attribute) + "body:", 1)
    return declared("---\nname:".join([head.replace(group[0], groups), *parts]))
