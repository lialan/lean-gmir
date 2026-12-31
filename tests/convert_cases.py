"""MIR pairs and tables for 29C01 to 29C07. The expected results come from LangRef.md, before any run.

`ROWS` has single conversions (purpose, operation, FP format, integer width, operand, result). The result None is poison.
`CASES` maps a name to (IDs of tests/data/float-ledger.json, old body, new body, expected), as in float_cases.py. `expected` is
PROVED, REFUTED, the start of the reason for "no verdict", or None for a correct pair that gets no verdict (`OPEN`).
"""
from float_cases import KEYWORD, WIDTH, live, number

PROVED, REFUTED = "PROVED", "REFUTED"
TWICE = 0x3FF0020008000000      # 1 + 2^-11 + 2^-25 in f64: above the point between two f16 values, and f32 rounds it to that point
# The same for bf16: 1 + 2^-8 + 2^-29, the text of 29C03.bf16, and 1 + 2^-8 + 2^-25, its frozen vector in the ledger.
TWICE_BF16, TWICE_BF16_VECTOR = 0x3FF0100000800000, 0x3FF0100008000000


def size(ty):
    return WIDTH.get(ty) or int(ty[1:])


def constant(ty, value, name="%0"):
    w = size(ty)
    if ty in WIDTH:
        return f"{name}:_({ty}) = G_FCONSTANT {KEYWORD[ty]} f0x{value:0{w // 4}X}"
    return f"{name}:_({ty}) = G_CONSTANT {ty} {number(value % (1 << w), w)}"


def leave(result, ty):
    """The output has another register than the input, because `$vgpr0` is a part of a 64-bit input."""
    w = size(ty)
    if w >= 32:
        return [f"$vgpr{'4_vgpr5' if w == 64 else 4} = COPY {result}({ty})"]
    return [f"%91:_(i32) = G_ZEXT {result}({ty})", "$vgpr4 = COPY %91(i32)"]


def function(source, *code, result, ty):
    """A function of `%0` of type `source`. `result` has type `ty`."""
    w = size(source)
    if w >= 32:
        head = [f"%0:_({source}) = COPY $vgpr{'0_vgpr1' if w == 64 else 0}"]
    else:
        head = ["%90:_(i32) = COPY $vgpr0", f"%0:_({source}) = G_TRUNC %90(i32)"]
    return [*head, *code, *leave(result, ty)]


def conversion(op, source, ty):
    return function(source, f"%1:_({ty}) = {op} %0({source})", result="%1", ty=ty)


def round_trip(there, middle, back, ty):
    return function(ty, f"%1:_({middle}) = {there} %0({ty})", f"%2:_({ty}) = {back} %1({middle})", result="%2", ty=ty)


def same(ty):
    return function(ty, result="%0", ty=ty)


def resize(at, to):
    return "G_FPEXT" if WIDTH[to] > WIDTH[at] else "G_FPTRUNC"


def steps(ty, path):
    """The conversions from `%0` of type `ty` to each type of `path`: the lines and the last register."""
    code, at, value = [], ty, "%0"
    for k, to in enumerate(path, 1):
        code.append(f"%{k}:_({to}) = {resize(at, to)} {value}({at})")
        at, value = to, f"%{k}"
    return code, value


def resized(ty, *path):
    code, value = steps(ty, path)
    return function(ty, *code, result=value, ty=path[-1])


def of_constant(ty, bits, *path):
    code, value = steps(ty, path)
    return [constant(ty, bits), *code, *leave(value, (ty, *path)[-1])]


def folded(op, source, value, ty):
    return [constant(source, value), f"%1:_({ty}) = {op} %0({source})", *leave("%1", ty)]


def literal(ty, value):
    return [constant(ty, value), *leave("%0", ty)]


def fold(op, source, value, ty, result):
    return folded(op, source, value, ty), literal(ty, result)


def bounded(sign, bound, *, ty="i32", middle="f32", sat=""):
    """The trip of a value that `bound` computes from `%0`, and the value itself. `bound` is one instruction or two."""
    head = [s.replace("TY", ty) for s in bound]
    there, back = f"%8:_({middle}) = G_{sign}ITOFP %7({ty})", f"%9:_({ty}) = G_FPTO{sign}I{sat} %8({middle})"
    return function(ty, *head, there, back, result="%9", ty=ty), function(ty, *head, result="%7", ty=ty)


def masked(mask):
    return [f"%6:_(TY) = G_CONSTANT TY {mask}", "%7:_(TY) = G_AND %0, %6"]


def shifted(amount):
    return [f"%6:_(TY) = G_CONSTANT TY {amount}", "%7:_(TY) = G_LSHR %0, %6(TY)"]


def extended(op, sign, middle="f32", narrow="i16", ty="i32"):
    """The bound is the width of a narrower integer. The extension is another instruction than the trip."""
    head = [f"%6:_({narrow}) = G_TRUNC %0({ty})", f"%7:_({ty}) = {op} %6({narrow})"]
    return bounded(sign, head, ty=ty, middle=middle)


def guarded(limit):
    """i32 to f32 and back below a branch on `%0 <u limit`. The other instructions keep the block."""
    def side(code, value):
        return "\n".join(["bb.0:", "successors: %bb.1, %bb.2", "%0:_(i32) = COPY $vgpr0", f"%1:_(i32) = G_CONSTANT i32 {limit}",
                          "%2:_(i1) = G_ICMP intpred(ult), %0(i32), %1", "G_BRCOND %2(i1), %bb.2", "G_BR %bb.1",
                          "bb.1:", "successors: %bb.3", "%6:_(i32) = COPY %1(i32)", "G_BR %bb.3",
                          "bb.2:", "successors: %bb.3", *code, f"%7:_(i32) = COPY {value}(i32)", "G_BR %bb.3",
                          "bb.3:", "%5:_(i32) = G_PHI %6(i32), %bb.1, %7(i32), %bb.2", "$vgpr0 = COPY %5(i32)",
                          "S_ENDPGM 0, implicit $vgpr0"])
    return side(["%3:_(f32) = G_UITOFP %0(i32)", "%4:_(i32) = G_FPTOUI %3(f32)"], "%4"), side([], "%0")


def guarded_phi(limit):
    """The same pair with three blocks: the PHI has the limit itself on the other path. tests/RegionTripFact.lean has its theorems."""
    head = ["bb.0:", "successors: %bb.1, %bb.2", "%0:_(i32) = COPY $vgpr0", f"%1:_(i32) = G_CONSTANT i32 {limit}",
            "%2:_(i1) = G_ICMP intpred(ult), %0(i32), %1", "G_BRCOND %2(i1), %bb.1", "G_BR %bb.2", "bb.1:", "successors: %bb.2"]
    trip = ["%3:_(f32) = G_UITOFP %0(i32)", "%4:_(i32) = G_FPTOUI %3(f32)"]

    def side(code, value):
        return "\n".join([*head, *code, "G_BR %bb.2", "bb.2:", f"%5:_(i32) = G_PHI %1(i32), %bb.0, {value}(i32), %bb.1", "$vgpr4 = COPY %5(i32)"])
    return side(trip, "%4"), side([], "%0")


SPECIAL = {     # +infinity, -infinity, a quiet NaN and a signaling NaN
    "f16": (0x7C00, 0xFC00, 0x7E00, 0x7C01), "bf16": (0x7F80, 0xFF80, 0x7FC0, 0x7F81),
    "f32": (0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001),
    "f64": (0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0x7FF0000000000001)}
# The last value in the range of the type and the first one outside it: (signed, width, format, last, its result, first).
LIMITS = [
    ("S", 8, "f32", 0x42FFFFFF, 127, 0x43000000), ("S", 8, "f32", 0xC300FFFF, -128, 0xC3010000),             # 128, -129
    ("U", 8, "f32", 0x437FFFFF, 255, 0x43800000), ("U", 8, "f32", 0xBF7FFFFF, 0, 0xBF800000),                # 256, -1
    ("S", 16, "f32", 0x46FFFFFF, 32767, 0x47000000), ("S", 16, "f32", 0xC70000FF, -32768, 0xC7000100),
    ("U", 16, "f32", 0x477FFFFF, 65535, 0x47800000), ("U", 16, "f32", 0xBF7FFFFF, 0, 0xBF800000),
    ("S", 16, "f16", 0x77FF, 32752, 0x7800), ("S", 16, "f16", 0xF800, -32768, 0xF801),
    ("S", 32, "f32", 0x4EFFFFFF, 2147483520, 0x4F000000), ("S", 32, "f32", 0xCF000000, -(1 << 31), 0xCF000001),
    ("U", 32, "f32", 0x4F7FFFFF, 4294967040, 0x4F800000), ("U", 32, "f32", 0xBF7FFFFF, 0, 0xBF800000),
    ("S", 32, "f64", 0x41DFFFFFFFFFFFFF, (1 << 31) - 1, 0x41E0000000000000), ("S", 32, "f64", 0xC1E00000001FFFFF, -(1 << 31), 0xC1E0000000200000),
    ("U", 32, "f64", 0x41EFFFFFFFFFFFFF, (1 << 32) - 1, 0x41F0000000000000),
    ("S", 64, "f64", 0x43DFFFFFFFFFFFFF, (1 << 63) - 1024, 0x43E0000000000000), ("S", 64, "f64", 0xC3E0000000000000, -(1 << 63), 0xC3E0000000000001),
    ("U", 64, "f64", 0x43EFFFFFFFFFFFFF, (1 << 64) - 2048, 0x43F0000000000000), ("U", 64, "f64", 0xBFEFFFFFFFFFFFFF, 0, 0xBFF0000000000000)]
ROWS = [
    # 29C04. Truncate toward zero before testing representability.
    ("positive_fraction", "G_FPTOSI", "f32", 32, 0x3FE00000, 1),
    ("negative_fraction", "G_FPTOSI", "f32", 32, 0xBFE00000, -1),
    ("unsigned_fraction", "G_FPTOUI", "f32", 32, 0x3FE00000, 1),
    ("negative_unsigned_poison", "G_FPTOUI", "f32", 32, 0xBFE00000, None),
    ("negative_zero", "G_FPTOSI", "f32", 32, 0x80000000, 0),
    ("negative_zero", "G_FPTOUI", "f32", 32, 0x80000000, 0),
    ("negative_half", "G_FPTOUI", "f32", 32, 0xBF000000, 0),
    ("negative_half", "G_FPTOUI", "f16", 16, 0xB800, 0),
    ("negative_half", "G_FPTOUI", "f64", 32, 0xBFE0000000000000, 0),
    ("truncate_positive_limit", "G_FPTOSI", "f32", 8, 0x42FF0000, 127),
    ("truncate_negative_limit", "G_FPTOSI", "f32", 8, 0xC3008000, -128),
    ("negative_fraction_above_minus_one", "G_FPTOUI", "f32", 32, 0xBF7FFFFF, 0),
    ("minus_one_poison", "G_FPTOUI", "f32", 32, 0xBF800000, None),
    ("signed_maximum", "G_FPTOSI", "f64", 32, 0x41DFFFFFFFE00000, 2147483647),
    ("largest_finite", "G_FPTOUI", "f16", 16, 0x7BFF, 65504),
    ("largest_finite", "G_FPTOSI", "f16", 32, 0x7BFF, 65504),
    ("signed_minimum", "G_FPTOSI", "f16", 16, 0xF800, -32768),
    ("truncate_positive_fraction", "G_FPTOSI", "bf16", 32, 0x3FE0, 1),
    ("below_one", "G_FPTOSI", "bf16", 32, 0x3C00, 0),
    ("signed_minimum", "G_FPTOSI", "bf16", 16, 0xC700, -32768),
    *((purpose, f"G_FPTO{s}I", f, w, x, want) for s, w, f, last, result, first in LIMITS
      for purpose, x, want in (("last_representable", last, result), ("first_poison", first, None))),
    *((purpose, op, f, 32, x, None) for op in ("G_FPTOSI", "G_FPTOUI") for f, (plus, minus, quiet, signaling) in SPECIAL.items()
      for purpose, x in (("positive_infinity", plus), ("negative_infinity", minus), ("quiet_nan", quiet), ("signaling_nan", signaling))),
    # 29C05. Saturation clamps 300 and -200 instead of retaining their low bits.
    ("clamp_high", "G_FPTOSI_SAT", "f32", 8, 0x43960000, 127),
    ("clamp_low", "G_FPTOSI_SAT", "f32", 8, 0xC3480000, -128),
    ("clamp_high", "G_FPTOUI_SAT", "f32", 8, 0x43960000, 255),
    ("clamp_low", "G_FPTOUI_SAT", "f32", 8, 0xC3480000, 0),
    ("exact_high", "G_FPTOSI_SAT", "f32", 8, 0x42FE0000, 127),
    ("exact_low", "G_FPTOSI_SAT", "f32", 8, 0xC3000000, -128),
    ("exact_high", "G_FPTOUI_SAT", "f32", 8, 0x437F0000, 255),
    ("negative_half", "G_FPTOUI_SAT", "f32", 8, 0xBF000000, 0),
    *((purpose, f"G_FPTO{s}I_SAT", f, w, x, want) for f, (plus, minus, quiet, signaling) in SPECIAL.items()
      for w in (8, 16, 32, 64) for s in "SU"
      for purpose, x, want in (("positive_infinity", plus, (1 << (w - 1 if s == "S" else w)) - 1),
                               ("negative_infinity", minus, -(1 << (w - 1)) if s == "S" else 0),
                               ("quiet_nan", quiet, 0), ("signaling_nan", signaling, 0))),
    # 29C06. The first missing integer ties to the even significand.
    ("exact_power", "G_SITOFP", "f32", 32, 1 << 24, 0x4B800000),
    ("tie_even", "G_SITOFP", "f32", 32, (1 << 24) + 1, 0x4B800000),
    ("exact_successor", "G_SITOFP", "f32", 32, (1 << 24) + 2, 0x4B800001),
    ("tie_odd", "G_SITOFP", "f32", 32, (1 << 24) + 3, 0x4B800002),
    ("exact_negative", "G_SITOFP", "f32", 32, -8, 0xC1000000),
    ("negative_tie_even", "G_SITOFP", "f32", 32, -(1 << 24) - 1, 0xCB800000),
    ("tie_even", "G_UITOFP", "f32", 32, (1 << 24) + 1, 0x4B800000),
    ("exact_power", "G_SITOFP", "f64", 64, 1 << 53, 0x4340000000000000),
    ("tie_even", "G_SITOFP", "f64", 64, (1 << 53) + 1, 0x4340000000000000),
    ("exact_successor", "G_SITOFP", "f64", 64, (1 << 53) + 2, 0x4340000000000001),
    ("negative_tie_even", "G_SITOFP", "f64", 64, -(1 << 53) - 1, 0xC340000000000000),
    ("negative_tie_odd", "G_SITOFP", "f64", 64, -(1 << 53) - 3, 0xC340000000000002),
    ("signed_all_ones", "G_SITOFP", "f32", 32, -1, 0xBF800000),
    ("unsigned_all_ones", "G_UITOFP", "f32", 32, -1, 0x4F800000),
    ("signed_all_ones", "G_SITOFP", "f64", 8, -1, 0xBFF0000000000000),
    ("unsigned_all_ones", "G_UITOFP", "f64", 8, -1, 0x406FE00000000000),
    ("tie_even", "G_SITOFP", "f16", 16, 2049, 0x6800),
    ("tie_odd", "G_SITOFP", "f16", 16, 2051, 0x6802),
    ("signed_minimum", "G_SITOFP", "f16", 16, -32768, 0xF800),
    ("below_overflow", "G_UITOFP", "f16", 32, 65519, 0x7BFF),
    ("overflow_tie", "G_UITOFP", "f16", 32, 65520, 0x7C00),
    ("negative_overflow_tie", "G_SITOFP", "f16", 32, -65520, 0xFC00),
    ("tie_even", "G_SITOFP", "bf16", 16, 257, 0x4380),
    ("tie_odd", "G_SITOFP", "bf16", 16, 259, 0x4382),
    ("exact_unsigned_maximum", "G_UITOFP", "bf16", 8, 255, 0x437F),
    ("signed_minimum", "G_SITOFP", "bf16", 8, -128, 0xC300),
    ("round_up_to_power", "G_UITOFP", "bf16", 24, (1 << 24) - 1, 0x4B80),
    # 2^24 + 2^16 + 1 is above the bf16 midpoint. Rounding to f32 first loses the unit.
    ("above_double_rounding_tie", "G_SITOFP", "bf16", 32, 0x1010001, 0x4B81),
    ("above_double_rounding_tie", "G_UITOFP", "bf16", 64, 0x1010001, 0x4B81),
    ("negative_double_rounding", "G_SITOFP", "bf16", 32, -0x1010001, 0xCB81),
    ("tie_even_at_large_exponent", "G_SITOFP", "bf16", 32, 0x1010000, 0x4B80),
    ("below_tie", "G_SITOFP", "bf16", 32, 0x100FFFF, 0x4B80),
    ("unsigned_all_ones", "G_UITOFP", "bf16", 64, -1, 0x5F80),
    *(("exact_zero", op, f, w, 0, 0) for op in ("G_SITOFP", "G_UITOFP") for f in WIDTH for w in (8, 16, 32)),
    ("signed_one_bit", "G_SITOFP", "f32", 1, 1, 0xBF800000),
    ("unsigned_one_bit", "G_UITOFP", "f32", 1, 1, 0x3F800000),
]


def precision(c):
    """29C01 to 29C03."""
    for narrow, wide in ("f16", "f32"), ("bf16", "f32"), ("f16", "f64"), ("bf16", "f64"), ("f32", "f64"):
        c[f"trip_{narrow}_{wide}"] = ("29C01.trip",), resized(narrow, wide, narrow), same(narrow), PROVED
        c[f"narrow_{wide}_{narrow}"] = ("29C01.reverse",), resized(wide, narrow, wide), same(wide), REFUTED
    for ty in ("f16", "bf16"):
        c[f"narrow_{ty}_at_1_ulp"] = ("29C01.reverse",), of_constant("f32", 0x3F800001, ty, "f32"), literal("f32", 0x3F800001), REFUTED
    # The point between 1 and the next value, and the f32 values next to it. Each tie goes to the even value.
    for ty, points in ("f16", ((0x3F801000, 0x3C00), (0x3F801001, 0x3C01), (0x3F800FFF, 0x3C00), (0x3F803000, 0x3C02))), (
            "bf16", ((0x3F808000, 0x3F80), (0x3F808001, 0x3F81), (0x3F807FFF, 0x3F80), (0x3F818000, 0x3F82))):
        for name, (x, want) in zip(("tie", "above", "below", "odd_tie"), points, strict=True):
            c[f"{name}_{ty}"] = (f"29C02.{ty}",), of_constant("f32", x, ty), literal(ty, want), PROVED
        c[f"tie_{ty}_up"] = (f"29C02.{ty}",), of_constant("f32", points[0][0], ty), literal(ty, points[1][1]), REFUTED
    c["f16_point_for_bf16"] = ("29C02.shared",), of_constant("f32", 0x3F801001, "bf16"), literal("bf16", 0x3F81), REFUTED
    c["bf16_point_for_f16"] = ("29C02.shared",), of_constant("f32", 0x3F808000, "f16"), literal("f16", 0x3C00), REFUTED
    for ty, item, points in ("f16", "29C03.twice", dict(point=TWICE)), ("bf16", "29C03.bf16", dict(point=TWICE_BF16, vector=TWICE_BF16_VECTOR)):
        c[f"round_twice_{ty}"] = (item,), resized("f64", ty), resized("f64", "f32", ty), REFUTED
        c[f"round_once_{ty}"] = (item,), resized("f64", "f32", ty), resized("f64", ty), REFUTED
        for at, x in points.items():
            c[f"round_twice_{ty}_at_{at}"] = (item,), of_constant("f64", x, ty), of_constant("f64", x, "f32", ty), REFUTED
            c[f"round_once_{ty}_at_{at}"] = (item,), of_constant("f64", x, "f32", ty), of_constant("f64", x, ty), REFUTED
    # The same with an integer: the f32 value below 2 gives 1, and f16 rounds it to 2 first.
    c["narrow_then_integer"] = (), conversion("G_FPTOSI", "f32", "i32"), function(
        "f32", "%1:_(f16) = G_FPTRUNC %0(f32)", "%2:_(i32) = G_FPTOSI %1(f16)", result="%2", ty="i32"), REFUTED


def to_integer(c):
    """29C04 and 29C05."""
    values = [("G_FPTOSI", "f32", 0x3FE00000, "i32", 1), ("G_FPTOSI", "f32", 0xBFE00000, "i32", -1), ("G_FPTOSI", "f32", 1 << 31, "i32", 0),
              ("G_FPTOUI", "f32", 1 << 31, "i32", 0), ("G_FPTOUI", "f32", 0xBF000000, "i32", 0), ("G_FPTOSI", "f16", 0xBF00, "i16", -1),
              ("G_FPTOSI", "bf16", 0xBFE0, "i32", -1), ("G_FPTOUI", "bf16", 0xBF00, "i32", 0)]
    for k, row in enumerate(values):
        c[f"value_{k}"] = ("29C04.values",), *fold(*row), PROVED
    # Rounding to minus infinity, and 0x3C00, which is 1 in f16 and 2^-7 in bf16
    for name, row in dict(floor=("G_FPTOSI", "f32", 0xBFE00000, "i32", -2), minus_half=("G_FPTOUI", "f32", 0xBF000000, "i32", 1),
                          bf16_floor=("G_FPTOSI", "bf16", 0xBFE0, "i32", -2), bf16_one=("G_FPTOSI", "bf16", 0x3C00, "i32", 1)).items():
        c["wrong_" + name] = ("29C04.values",), *fold(*row), REFUTED
    c["truncated_up"] = ("29C04.truncated",), *fold("G_FPTOSI", "f32", 0x42FF0000, "i8", 127), PROVED
    c["truncated_down"] = ("29C04.truncated",), *fold("G_FPTOSI", "f32", 0xC3008000, "i8", -128), PROVED
    c["negative_to_unsigned"] = ("29C04.poison",), *fold("G_FPTOUI", "f32", 0xBFE00000, "i32", 7), PROVED      # -1.75
    for k, (s, w, f, last, result, first) in enumerate(LIMITS):
        op = f"G_FPTO{s}I"
        c[f"limit_{k}_last"] = ("29C04.limits",), *fold(op, f, last, f"i{w}", result), PROVED
        c[f"limit_{k}_first"] = ("29C04.limits", "29C04.poison"), *fold(op, f, first, f"i{w}", 7), PROVED
        c[f"limit_{k}_new_poison"] = ("29C04.new_poison",), *fold(op, f, first, f"i{w}", 7)[::-1], REFUTED
    for f, points in SPECIAL.items():
        for name, x in zip(("inf", "minus_inf", "qnan", "snan"), points, strict=True):
            c[f"{name}_{f}"] = ("29C04.poison",), *fold("G_FPTOSI", f, x, "i32", 5), PROVED
            c[f"{name}_{f}_new_poison"] = ("29C04.new_poison",), *fold("G_FPTOUI", f, x, "i32", 5)[::-1], REFUTED
            for s, limits in ("S", (127, -128, 0, 0)), ("U", (255, 0, 0, 0)):
                want = dict(inf=limits[0], minus_inf=limits[1]).get(name, 0)
                c[f"sat_{s.lower()}_{name}_{f}"] = ("29C05.special",), *fold(f"G_FPTO{s}I_SAT", f, x, "i8", want), PROVED
    # Both give 0 for -0.5. For -1.75 the source gives -1 and the target gives poison.
    c["si_to_ui"] = ("29C04.new_poison",), conversion("G_FPTOSI", "f32", "i32"), conversion("G_FPTOUI", "f32", "i32"), REFUTED
    for f, up, down in ("f32", 0x43960000, 0xC3480000), ("bf16", 0x4396, 0xC348), ("f16", 0x5CB0, 0xDA40):
        for s, high, low in ("S", 127, -128), ("U", 255, 0):
            for name, x, want, bits in ("300", up, high, 44), ("minus_200", down, low, 56):
                op = f"G_FPTO{s}I_SAT"
                c[f"sat_{s.lower()}_{name}_{f}"] = ("29C05.limits",), *fold(op, f, x, "i8", want), PROVED
                c[f"sat_{s.lower()}_{name}_{f}_low_bits"] = ("29C05.modular",), *fold(op, f, x, "i8", bits), REFUTED
    for s in "SU":
        op = f"G_FPTO{s}I"
        c[f"sat_{s.lower()}_modular"] = ("29C05.modular",), conversion(op + "_SAT", "f32", "i8"), function(
            "f32", f"%1:_(i32) = {op}_SAT %0(f32)", "%2:_(i8) = G_TRUNC %1(i32)", result="%2", ty="i8"), REFUTED
        for f, ty in ("f32", "i8"), ("f16", "i16"), ("f64", "i32"), ("bf16", "i32"), ("f64", "i64"):
            pair = conversion(op, f, ty), conversion(op + "_SAT", f, ty)
            c[f"{s.lower()}_to_sat_{f}_{ty}"] = ("29C05.to_sat",), *pair, PROVED
            c[f"{s.lower()}_from_sat_{f}_{ty}"] = ("29C05.from_sat",), *pair[::-1], REFUTED
    c["half_i64_zext"] = ("29C05.half_i64",), conversion("G_FPTOSI_SAT", "f16", "i64"), function(
        "f16", "%1:_(i32) = G_FPTOSI_SAT %0(f16)", "%2:_(i64) = G_ZEXT %1(i32)", result="%2", ty="i64"), REFUTED
    # The result of -1.0 is -1 in 64 bits, and not the zero extension of a 32-bit result.
    c["half_i64_value"] = (), *fold("G_FPTOSI_SAT", "f16", 0xBC00, "i64", -1), PROVED
    c["half_i64_wrong_value"] = ("29C05.half_i64",), *fold("G_FPTOSI_SAT", "f16", 0xBC00, "i64", (1 << 32) - 1), REFUTED
    c["bf16_or_f16"] = (), conversion("G_FPTOSI_SAT", "bf16", "i32"), conversion("G_FPTOSI_SAT", "f16", "i32"), REFUTED


def from_integer(c):
    """29C06."""
    ties = [("G_SITOFP", "i32", 1 << 24, "f32", 0x4B800000), ("G_SITOFP", "i32", (1 << 24) + 1, "f32", 0x4B800000),
            ("G_UITOFP", "i32", (1 << 24) + 2, "f32", 0x4B800001), ("G_SITOFP", "i64", 1 << 53, "f64", 0x4340000000000000),
            ("G_SITOFP", "i64", (1 << 53) + 1, "f64", 0x4340000000000000), ("G_UITOFP", "i64", (1 << 53) + 2, "f64", 0x4340000000000001),
            ("G_SITOFP", "i32", 0x1010001, "bf16", 0x4B81), ("G_UITOFP", "i64", 0x1010001, "bf16", 0x4B81),
            ("G_SITOFP", "i16", 257, "bf16", 0x4380), ("G_UITOFP", "i16", 259, "bf16", 0x4382), ("G_SITOFP", "i16", 2049, "f16", 0x6800),
            ("G_SITOFP", "i32", (1 << 24) + 2, "f32", 0x4B800001)]
    for k, row in enumerate(ties):
        c[f"tie_{k}"] = ("29C06.ties",), *fold(*row), PROVED
    c["tie_up_f32"] = ("29C06.ties",), *fold("G_SITOFP", "i32", (1 << 24) + 1, "f32", 0x4B800001), REFUTED
    c["tie_up_f64"] = ("29C06.ties",), *fold("G_SITOFP", "i64", (1 << 53) + 1, "f64", 0x4340000000000001), REFUTED
    # Two roundings, through binary32
    c["tie_twice_bf16"] = ("29C06.ties",), *fold("G_SITOFP", "i32", 0x1010001, "bf16", 0x4B80), REFUTED
    c["twice_bf16"] = ("29C06.ties",), conversion("G_UITOFP", "i32", "bf16"), function(
        "i32", "%1:_(f32) = G_UITOFP %0(i32)", "%2:_(bf16) = G_FPTRUNC %1(f32)", result="%2", ty="bf16"), REFUTED
    for k, row in enumerate((("G_SITOFP", "i32", -8, "f32", 0xC1000000), ("G_SITOFP", "i32", -(1 << 24) - 1, "f32", 0xCB800000),
                             ("G_SITOFP", "i64", -(1 << 53) - 1, "f64", 0xC340000000000000), ("G_SITOFP", "i8", -128, "bf16", 0xC300),
                             ("G_SITOFP", "i32", -0x1010001, "bf16", 0xCB81))):
        c[f"negative_{k}"] = ("29C06.negative",), *fold(*row), PROVED
    for s, mine, other in ("S", 0xBF800000, 0x4F800000), ("U", 0x4F800000, 0xBF800000):    # The pattern of -1 and of 2^32 - 1
        c[f"ones_{s.lower()}i"] = ("29C06.signed",), *fold(f"G_{s}ITOFP", "i32", -1, "f32", mine), PROVED
        c[f"ones_{s.lower()}i_wrong"] = ("29C06.signed",), *fold(f"G_{s}ITOFP", "i32", -1, "f32", other), REFUTED
    for w, f in (32, "f32"), (16, "f16"), (64, "f64"), (16, "bf16"), (32, "bf16"):
        pair = conversion("G_SITOFP", f"i{w}", f), conversion("G_UITOFP", f"i{w}", f)
        c[f"si_or_ui_i{w}_{f}"], c[f"ui_or_si_i{w}_{f}"] = (("29C06.signed",), *pair, REFUTED), (("29C06.signed",), *pair[::-1], REFUTED)
    for name, ty, first, ext, second, want in (
            ("zext_ui", "i16", "U", "Z", "U", PROVED), ("zext_si", "i16", "U", "Z", "S", PROVED), ("sext_si", "i16", "S", "S", "S", PROVED),
            ("sext_ui", "i16", "S", "S", "U", REFUTED)):
        c[name] = ("29C06.signed",), conversion(f"G_{first}ITOFP", ty, "f32"), function(
            ty, f"%1:_(i32) = G_{ext}EXT %0({ty})", f"%2:_(f32) = G_{second}ITOFP %1(i32)", result="%2", ty="f32"), want
    c["bf16_zext_ui"] = ("29C06.signed",), conversion("G_UITOFP", "i8", "bf16"), function(
        "i8", "%1:_(i16) = G_ZEXT %0(i8)", "%2:_(bf16) = G_UITOFP %1(i16)", result="%2", ty="bf16"), PROVED
    # The site of a wide integer in a larger function: other code changes, and the site has a partner.
    site, tail = "%1:_(bf16) = G_SITOFP %0(i32)", ["%3:_(i32) = G_ZEXT %1(bf16)", "$vgpr0 = COPY %3(i32)", "$vgpr1 = COPY %2(i32)"]
    head = ["%0:_(i32) = COPY $vgpr0", "%8:_(i32) = COPY $vgpr1", "%7:_(i32) = G_CONSTANT i32 15"]
    code = ["%6:_(i32) = G_CONSTANT i32 255", "%5:_(i32) = G_AND %8, %6", "%2:_(i32) = G_AND %5, %7"]
    c["site_and_masks"] = (), [*head, *code, site, *tail], [*head, "%2:_(i32) = G_AND %8, %7", site, *tail], PROVED
    c["site_of_other_value"] = (), [*head, *code, site, *tail], [
        *head, "%2:_(i32) = G_AND %8, %7", site.replace("%0(", "%8("), *tail], REFUTED
    # Conversions of an integer and the arithmetic of 29B in one function. For bf16 both are sites.
    for ty, minus_zero in ("f32", 0x80000000), ("bf16", 0x8000):
        head, zero = [f"%1:_({ty}) = G_SITOFP %0(i32)", f"%2:_({ty}) = G_UITOFP %0(i32)"], constant(ty, minus_zero, "%4")
        c[f"mixed_neutral_{ty}"] = (), function("i32", head[0], zero, f"%3:_({ty}) = G_FADD %1, %4", result="%3", ty=ty), function(
            "i32", head[0], result="%1", ty=ty), PROVED
        c[f"mixed_sub_{ty}"] = (), *(function("i32", *head, f"%3:_({ty}) = G_FSUB {x}, {y}", result="%3", ty=ty)
                                     for x, y in (("%1", "%2"), ("%2", "%1"))), REFUTED


def trips(c):
    """29C07."""
    for name, there, middle, back, ty in (
            ("si_i16_f32", "S", "f32", "", "i16"), ("ui_i8_f16", "U", "f16", "", "i8"), ("si_i32_f64", "S", "f64", "", "i32"),
            ("ui_i32_f64", "U", "f64", "", "i32"), ("sat_i32_f64", "S", "f64", "_SAT", "i32"), ("ui_i8_bf16", "U", "bf16", "", "i8"),
            ("si_i8_bf16", "S", "bf16", "", "i8")):
        c["trip_" + name] = ("29C07.bounded",), round_trip(f"G_{there}ITOFP", middle, f"G_FPTO{there}I{back}", ty), same(ty), PROVED
    # The bound comes from an integer fact of Phase 2.7: known bits of a mask or of a shift, or the range of an extension.
    for name, pair, want in (
            ("mask_ui", bounded("U", masked(16777215)), PROVED), ("mask_si", bounded("S", masked(65535)), PROVED),
            ("mask_ui_f16", bounded("U", masked(2047), middle="f16"), PROVED), ("mask_bf16", bounded("S", masked(255), ty="i16", middle="bf16"), PROVED),
            ("mask_ui_sat", bounded("U", masked(16777215), sat="_SAT"), PROVED), ("mask_i64_f64", bounded("U", masked((1 << 53) - 1), ty="i64", middle="f64"), PROVED),
            ("shift_ui", bounded("U", shifted(8)), PROVED), ("shift_si", bounded("S", shifted(8)), PROVED),
            ("zext_ui", extended("G_ZEXT", "U"), PROVED), ("zext_si", extended("G_ZEXT", "S"), PROVED), ("sext_si", extended("G_SEXT", "S"), PROVED),
            ("zext_bf16", extended("G_ZEXT", "U", "bf16", "i8", "i16"), PROVED),
            # One bit more than the format has
            ("mask_wide", bounded("U", masked(33554431)), REFUTED), ("shift_wide", bounded("U", shifted(7)), REFUTED),
            ("mask_bf16_wide", bounded("S", masked(511), ty="i16", middle="bf16"), REFUTED), ("zext_f16_wide", extended("G_ZEXT", "U", "f16"), REFUTED),
            ("mask_f16_wide", bounded("U", masked(4095), middle="f16"), REFUTED)):
        c["fact_" + name] = ("29C07.bounded" if want == PROVED else "29C07.unbounded",), *pair, want
    for name, there, middle, ty in (("ui_i32_f32", "U", "f32", "i32"), ("si_i32_f32", "S", "f32", "i32"), ("si_i16_f16", "S", "f16", "i16"),
                                    ("si_i16_bf16", "S", "bf16", "i16"), ("ui_i64_f64", "U", "f64", "i64")):
        c["trip_" + name] = ("29C07.unbounded",), round_trip(f"G_{there}ITOFP", middle, f"G_FPTO{there}I", ty), same(ty), REFUTED
    c["trip_at_2_24_1"] = ("29C07.unbounded",), [
        constant("i32", (1 << 24) + 1), "%1:_(f32) = G_UITOFP %0(i32)", "%2:_(i32) = G_FPTOUI %1(f32)", *leave("%2", "i32")], literal(
            "i32", (1 << 24) + 1), REFUTED


def more(c):
    """Other widths, formats and values of the same items."""
    for name, item, row in (
            ("si_nan", "poison", ("G_FPTOSI", "f32", 0x7FC00000, "i32", 0)),
            ("si_inf_i64", "poison", ("G_FPTOSI", "f64", 0x7FF0000000000000, "i64", 0)), ("si_nan_bf16", "poison", ("G_FPTOSI", "bf16", 0x7FC0, "i32", 0))):
        c[name + "_is_poison"] = (f"29C04.{item}",), *fold(*row), PROVED
        c[name + "_gives_poison"] = ("29C04.new_poison",), *fold(*row)[::-1], REFUTED
    c["sat_nan_i32"] = ("29C05.special",), *fold("G_FPTOSI_SAT", "f32", 0x7FC00000, "i32", 0), PROVED
    c["sat_nan_i32_wrong"] = ("29C05.special",), *fold("G_FPTOSI_SAT", "f32", 0x7FC00000, "i32", 1), REFUTED
    c["sat_nan_bf16_i32"] = ("29C05.special",), *fold("G_FPTOUI_SAT", "bf16", 0x7FC0, "i32", 0), PROVED
    pair = conversion("G_FPTOUI", "bf16", "i8"), conversion("G_FPTOUI_SAT", "bf16", "i8")
    c["u_to_sat_bf16_i8"], c["u_from_sat_bf16_i8"] = (("29C05.to_sat",), *pair, PROVED), (("29C05.from_sat",), *pair[::-1], REFUTED)
    c["tie_up_bf16"] = ("29C06.ties",), *fold("G_SITOFP", "i16", 257, "bf16", 0x4381), REFUTED
    c["negative_2_24"] = ("29C06.negative",), *fold("G_SITOFP", "i32", -(1 << 24), "f32", 0xCB800000), PROVED
    c["bf16_sext_ui"] = ("29C06.signed",), conversion("G_SITOFP", "i8", "bf16"), function(
        "i8", "%1:_(i16) = G_SEXT %0(i8)", "%2:_(bf16) = G_UITOFP %1(i16)", result="%2", ty="bf16"), REFUTED
    # With `nneg` a negative operand gives poison (29C15, tests/flag_ledger.py). Without the flag it is the pair `ui_or_si`.
    c["ui_nneg"] = (), function("i32", "%1:_(f32) = nneg G_UITOFP %0(i32)", result="%1", ty="f32"), conversion(
        "G_SITOFP", "i32", "f32"), PROVED


def refused(c):
    """Forms without a verdict. The first two are correct pairs, and the others have no meaning."""
    # The new side adds a conversion that no old conversion covers (docs/families/floats.md).
    c["si_through_f64"] = (), conversion("G_FPTOSI", "f32", "i32"), function(
        "f32", "%1:_(f64) = G_FPEXT %0(f32)", "%2:_(i32) = G_FPTOSI %1(f64)", result="%2", ty="i32"), None
    # An i32 value to bf16 is one site. The rules for a trip are for expressions, and the integer has 8 bits only by a fact.
    c["fact_zext_i32_bf16"] = (), *extended("G_ZEXT", "U", "bf16", "i8"), None
    c["type_s16"] = (), conversion("G_SITOFP", "i16", "s16"), function(
        "i16", "%1:_(i32) = G_SEXT %0(i16)", "%2:_(s16) = G_SITOFP %1(i32)", result="%2", ty="s16"), "fp-format-unknown"
    # An unused result of that type, in a function that has a verdict without it
    c["unused_s16"] = (), conversion("G_SITOFP", "i32", "f32"), function(
        "i32", "%1:_(s16) = G_SITOFP %0(i32)", "%2:_(f32) = G_SITOFP %0(i32)", result="%2", ty="f32"), "fp-format-unknown"
    # tests/fastmath_cases.py has `nneg` and the fast-math flags.
    c["ui_flag"] = (), function("i32", "%1:_(f32) = nofpexcept G_UITOFP %0(i32)", result="%1", ty="f32"), conversion(
        "G_SITOFP", "i32", "f32"), "fp-flags"


def build():
    c = {}
    for part in (precision, to_integer, from_integer, trips, more, refused):
        part(c)
    return {name: (ids, *live(old, new), want) for name, (ids, old, new, want) in c.items()}


# Operands that are counterexamples to a refuted pair. A pair of constants fails for each operand.
WITNESSES = {
    "narrow_f32_f16": 0x3F800001, "narrow_f32_bf16": 0x3F800001, "tie_f16_up": 0, "tie_bf16_up": 0, "f16_point_for_bf16": 0,
    "round_twice_f16": TWICE, "round_once_f16": TWICE, "round_twice_bf16": TWICE_BF16, "round_once_bf16": TWICE_BF16,
    "narrow_then_integer": 0x3FFFFFFF}
# The correct pairs without a verdict. The reason is at each pair.
OPEN = {"si_through_f64", "fact_zext_i32_bf16"}
# 29C07.guarded: the fact of an edge. The pairs `wide` have one bit more than the format. The narrow `guarded_phi` still lacks
# a block alignment. tests/RegionTripFact.lean has theorems about them.
GUARDED = {"guarded_trip": (*live(*guarded(1 << 24)), PROVED), "guarded_trip_wide": (*live(*guarded(1 << 25)), REFUTED),
           "guarded_phi": (*live(*guarded_phi(1 << 24)), PROVED), "guarded_phi_wide": (*live(*guarded_phi(1 << 25)), REFUTED)}
