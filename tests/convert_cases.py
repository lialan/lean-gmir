"""MIR pairs and tables for 29C01 to 29C07. The expected results come from LangRef.md, before any run.

`ROWS` has single conversions: (operation, FP format, integer width, operand, result). A result `None` is poison.
`PAIRS` has functions with integer conversions and bit operations only: (old body, new body, expected). The
production path gives them a function verdict. `expected` is True if the new side refines the old side.
`CASES` has functions with G_FPEXT or G_FPTRUNC: (old body, new body, expected, witness), as in float_site_cases.py.
tests/RegionConvert.lean has one theorem with the name of each. Their function verdict WAITS FOR 2.6 C2.
`OPEN` has pairs that must stay without a verdict, with the reason.
"""
from float_site_cases import narrow

KEYWORDS = {"f16": "half", "bf16": "bfloat", "f32": "float", "f64": "double"}
SIZES = {"f16": 16, "bf16": 16, "f32": 32, "f64": 64}


def size(ty):
    return SIZES.get(ty) or int(ty[1:])


def bits(x, w):
    return x % (1 << w)


def function(source, *code, result, ty):
    """A function of `%0` of type `source`. `result` has type `ty`. Inputs and outputs do not overlap."""
    w = size(source)
    if w == 64:
        head = [f"%0:_({source}) = COPY $vgpr0_vgpr1"]
    elif w == 32:
        head = [f"%0:_({source}) = COPY $vgpr0"]
    else:
        head = ["%90:_(i32) = COPY $vgpr0", f"%0:_({source}) = G_TRUNC %90(i32)"]
    return [*head, *code, *leave(result, ty)]


def leave(result, ty):
    w = size(ty)
    if w == 64:
        return [f"$vgpr2_vgpr3 = COPY {result}({ty})"]
    if w == 32:
        return [f"$vgpr4 = COPY {result}({ty})"]
    return [f"%91:_(i32) = G_ZEXT {result}({ty})", "$vgpr4 = COPY %91(i32)"]


def conversion(op, source, ty):
    return function(source, f"%1:_({ty}) = {op} %0({source})", result="%1", ty=ty)


def round_trip(there, middle, back, ty):
    return function(ty, f"%1:_({middle}) = {there} %0({ty})", f"%2:_({ty}) = {back} %1({middle})", result="%2", ty=ty)


def same(ty):
    return function(ty, result="%0", ty=ty)


def constant(ty, value):
    text = f"{KEYWORDS[ty]} f0x{value:0{size(ty) // 4}X}" if ty in SIZES else None
    if text:
        return f"%0:_({ty}) = G_FCONSTANT {text}"
    w = size(ty)
    value = bits(value, w)
    return f"%0:_({ty}) = G_CONSTANT {ty} {value - (1 << w) if value >> w - 1 else value}"


def folded(op, source, value, ty):
    """The conversion of a constant."""
    return [constant(source, value), f"%1:_({ty}) = {op} %0({source})", *leave("%1", ty)]


def literal(ty, value):
    return [constant(ty, value), *leave("%0", ty)]


F32_MAX_BELOW_2_31 = 0x4EFFFFFF  # 2147483520, the greatest f32 value below 2^31
ROWS = [
    # 29C04. Truncation toward zero, the two zeros, and the limits of the result type.
    ("G_FPTOSI", "f32", 32, 0x3FE00000, 1), ("G_FPTOSI", "f32", 32, 0xBFE00000, -1),   # 1.75, -1.75
    ("G_FPTOUI", "f32", 32, 0x3FE00000, 1), ("G_FPTOUI", "f32", 32, 0xBFE00000, None),
    ("G_FPTOSI", "f32", 32, 0x80000000, 0), ("G_FPTOUI", "f32", 32, 0x80000000, 0),    # -0
    ("G_FPTOUI", "f32", 32, 0xBF000000, 0), ("G_FPTOUI", "f32", 32, 0xBF7FFFFF, 0),    # -0.5, the value above -1
    ("G_FPTOUI", "f32", 32, 0xBF800000, None),                                         # -1
    ("G_FPTOUI", "f16", 16, 0xB800, 0), ("G_FPTOUI", "f64", 32, 0xBFE0000000000000, 0),
    ("G_FPTOSI", "f32", 8, 0x42FFCCCD, 127), ("G_FPTOSI", "f32", 8, 0x43000000, None),  # 127.9, 128
    ("G_FPTOSI", "f32", 8, 0xC300E666, -128), ("G_FPTOSI", "f32", 8, 0xC3010000, None),  # -128.9, -129
    ("G_FPTOUI", "f32", 8, 0x437FE666, 255), ("G_FPTOUI", "f32", 8, 0x43800000, None),  # 255.9, 256
    ("G_FPTOSI", "f32", 32, F32_MAX_BELOW_2_31, 2147483520), ("G_FPTOSI", "f32", 32, 0x4F000000, None),
    ("G_FPTOSI", "f32", 32, 0xCF000000, -(1 << 31)), ("G_FPTOSI", "f32", 32, 0xCF000001, None),
    ("G_FPTOUI", "f32", 32, 0x4F7FFFFF, 4294967040), ("G_FPTOUI", "f32", 32, 0x4F800000, None),
    ("G_FPTOSI", "f64", 32, 0x41DFFFFFFFE00000, 2147483647), ("G_FPTOSI", "f64", 32, 0x41E0000000000000, None),
    ("G_FPTOSI", "f64", 64, 0x43DFFFFFFFFFFFFF, (1 << 63) - 1024), ("G_FPTOSI", "f64", 64, 0x43E0000000000000, None),
    ("G_FPTOUI", "f64", 64, 0x43EFFFFFFFFFFFFF, (1 << 64) - 2048), ("G_FPTOUI", "f64", 64, 0x43F0000000000000, None),
    ("G_FPTOSI", "f16", 16, 0x77FF, 32752), ("G_FPTOSI", "f16", 16, 0x7800, None), ("G_FPTOSI", "f16", 16, 0xF800, -32768),
    ("G_FPTOUI", "f16", 16, 0x7BFF, 65504), ("G_FPTOSI", "f16", 32, 0x7BFF, 65504),
    *((op, f, 32, x, None) for op in ("G_FPTOSI", "G_FPTOUI") for f, values in (
        ("f16", (0x7C00, 0xFC00, 0x7E00, 0x7C01)), ("bf16", (0x7F80, 0xFF80, 0x7FC0, 0x7F81)),
        ("f32", (0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001)),
        ("f64", (0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0x7FF0000000000001))) for x in values),
    ("G_FPTOSI", "bf16", 32, 0x3FE0, 1), ("G_FPTOSI", "bf16", 32, 0x3C00, 0), ("G_FPTOSI", "bf16", 16, 0xC700, -32768),
    # 29C05. 300 and -200 separate saturation from truncation of the bits (44 and 56).
    ("G_FPTOSI_SAT", "f32", 8, 0x43960000, 127), ("G_FPTOSI_SAT", "f32", 8, 0xC3480000, -128),
    ("G_FPTOUI_SAT", "f32", 8, 0x43960000, 255), ("G_FPTOUI_SAT", "f32", 8, 0xC3480000, 0),
    ("G_FPTOSI_SAT", "f32", 8, 0x42FE0000, 127), ("G_FPTOSI_SAT", "f32", 8, 0xC3000000, -128),
    ("G_FPTOUI_SAT", "f32", 8, 0x437F0000, 255), ("G_FPTOUI_SAT", "f32", 8, 0xBF000000, 0),
    *((f"G_FPTO{s}I_SAT", f, w, x, r) for f, plus, minus, quiet, signaling in (
        ("f16", 0x7C00, 0xFC00, 0x7E00, 0x7C01), ("bf16", 0x7F80, 0xFF80, 0x7FC0, 0x7F81),
        ("f32", 0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001),
        ("f64", 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0x7FF0000000000001))
      for w in (8, 16, 32, 64) for s in "SU" for x, r in (
          (plus, (1 << w - 1) - 1 if s == "S" else (1 << w) - 1), (minus, -(1 << w - 1) if s == "S" else 0),
          (quiet, 0), (signaling, 0))),
    # 29C06. The first integers without an exact value, ties to even, and one pattern with two values.
    ("G_SITOFP", "f32", 32, 1 << 24, 0x4B800000), ("G_SITOFP", "f32", 32, (1 << 24) + 1, 0x4B800000),
    ("G_SITOFP", "f32", 32, (1 << 24) + 2, 0x4B800001), ("G_SITOFP", "f32", 32, (1 << 24) + 3, 0x4B800002),
    ("G_SITOFP", "f32", 32, -(1 << 24) - 1, 0xCB800000), ("G_UITOFP", "f32", 32, (1 << 24) + 1, 0x4B800000),
    ("G_SITOFP", "f64", 64, 1 << 53, 0x4340000000000000), ("G_SITOFP", "f64", 64, (1 << 53) + 1, 0x4340000000000000),
    ("G_SITOFP", "f64", 64, (1 << 53) + 2, 0x4340000000000001), ("G_SITOFP", "f64", 64, -(1 << 53) - 3, 0xC340000000000002),
    ("G_SITOFP", "f32", 32, -1, 0xBF800000), ("G_UITOFP", "f32", 32, -1, 0x4F800000),
    ("G_SITOFP", "f64", 8, -1, 0xBFF0000000000000), ("G_UITOFP", "f64", 8, -1, 0x406FE00000000000),
    ("G_SITOFP", "f16", 16, 2049, 0x6800), ("G_SITOFP", "f16", 16, 2051, 0x6802), ("G_SITOFP", "f16", 16, -32768, 0xF800),
    ("G_UITOFP", "f16", 32, 65519, 0x7BFF), ("G_UITOFP", "f16", 32, 65520, 0x7C00), ("G_SITOFP", "f16", 32, -65520, 0xFC00),
    ("G_SITOFP", "bf16", 16, 257, 0x4380), ("G_SITOFP", "bf16", 16, 259, 0x4382), ("G_UITOFP", "bf16", 8, 255, 0x437F),
    ("G_SITOFP", "bf16", 8, -128, 0xC300), ("G_UITOFP", "bf16", 24, (1 << 24) - 1, 0x4B80),
    *((op, f, w, 0, 0) for op in ("G_SITOFP", "G_UITOFP") for f in KEYWORDS for w in (8, 16)),
    ("G_SITOFP", "f32", 1, 1, 0xBF800000), ("G_UITOFP", "f32", 1, 1, 0x3F800000)]


def guarded(limit):
    """i32 to f32 and back below a branch on `%0 <u limit`. The fact of the edge makes the trip exact.

    The PHI keeps the result, or the limit on the other path, for the output copy.
    """
    head = ["bb.0:", "successors: %bb.1, %bb.2", "%0:_(i32) = COPY $vgpr0", f"%1:_(i32) = G_CONSTANT i32 {limit}",
            "%2:_(i1) = G_ICMP intpred(ult), %0(i32), %1", "G_BRCOND %2(i1), %bb.1", "G_BR %bb.2",
            "bb.1:", "successors: %bb.2"]
    trip = ["%3:_(f32) = G_UITOFP %0(i32)", "%4:_(i32) = G_FPTOUI %3(f32)"]

    def tail(value):
        return ["G_BR %bb.2", "bb.2:", f"%5:_(i32) = G_PHI %1(i32), %bb.0, {value}(i32), %bb.1", "$vgpr4 = COPY %5(i32)"]
    return [*head, *trip, *tail("%4")], [*head, *tail("%0")]


def masked(signed, mask):
    """An AND bounds the integer, and the trip through f32 follows in the same block."""
    s = "S" if signed else "U"
    head = ["%0:_(i32) = COPY $vgpr0", f"%1:_(i32) = G_CONSTANT i32 {mask}", "%2:_(i32) = G_AND %0, %1"]
    return ([*head, f"%3:_(f32) = G_{s}ITOFP %2(i32)", f"%4:_(i32) = G_FPTO{s}I %3(f32)", "$vgpr4 = COPY %4(i32)"],
            [*head, "$vgpr4 = COPY %2(i32)"])


def masked_bf16(mask):
    """The same with i16 and bf16. An i32 is too wide for bf16 in this model."""
    head = [f"%1:_(i16) = G_CONSTANT i16 {mask}", "%2:_(i16) = G_AND %0, %1"]
    return (function("i16", *head, "%3:_(bf16) = G_SITOFP %2(i16)", "%4:_(i16) = G_FPTOSI %3(bf16)", result="%4", ty="i16"),
            function("i16", *head, result="%2", ty="i16"))


def modular(op, ty):
    """The wrong lowering of a narrow saturating conversion: convert to i32, then drop the high bits."""
    return function("f32", f"%1:_(i32) = {op} %0(f32)", f"%2:_({ty}) = G_TRUNC %1(i32)", result="%2", ty=ty)


def fold(op, source, value, ty, result):
    return folded(op, source, value, ty), literal(ty, result)


PAIRS = {
    # 29C04
    "si_three_quarters": (*fold("G_FPTOSI", "f32", 0xBFE00000, "i32", -1), True),
    "si_floor": (*fold("G_FPTOSI", "f32", 0xBFE00000, "i32", -2), False),
    "ui_minus_half": (*fold("G_FPTOUI", "f32", 0xBF000000, "i32", 0), True),
    "ui_minus_half_wrong": (*fold("G_FPTOUI", "f32", 0xBF000000, "i32", 1), False),
    "si_minus_zero": (*fold("G_FPTOSI", "f32", 0x80000000, "i32", 0), True),
    "si_i8_limit": (*fold("G_FPTOSI", "f32", 0x42FFCCCD, "i8", 127), True),
    "ui_minus_one_is_poison": (*fold("G_FPTOUI", "f32", 0xBF800000, "i32", 7), True),
    "ui_minus_one_gives_poison": (*fold("G_FPTOUI", "f32", 0xBF800000, "i32", 7)[::-1], False),
    "si_nan_is_poison": (*fold("G_FPTOSI", "f32", 0x7FC00000, "i32", 0), True),
    "si_nan_gives_poison": (*fold("G_FPTOSI", "f32", 0x7FC00000, "i32", 0)[::-1], False),
    "si_inf_gives_poison": (*fold("G_FPTOSI", "f64", 0x7FF0000000000000, "i64", 0)[::-1], False),
    "si_f16": (*fold("G_FPTOSI", "f16", 0xBF00, "i16", -1), True),                      # -1.75
    # Both give 0 for -0.5. For -1.75 the source gives -1 and the target gives poison.
    "si_to_ui": (conversion("G_FPTOSI", "f32", "i32"), conversion("G_FPTOUI", "f32", "i32"), False),
    # 29C05. The two directions between the ordinary and the saturating conversion.
    "si_to_sat": (conversion("G_FPTOSI", "f32", "i8"), conversion("G_FPTOSI_SAT", "f32", "i8"), True),
    "ui_to_sat": (conversion("G_FPTOUI", "f64", "i32"), conversion("G_FPTOUI_SAT", "f64", "i32"), True),
    "si_to_sat_f16": (conversion("G_FPTOSI", "f16", "i16"), conversion("G_FPTOSI_SAT", "f16", "i16"), True),
    "sat_to_si": (conversion("G_FPTOSI_SAT", "f32", "i8"), conversion("G_FPTOSI", "f32", "i8"), False),
    "sat_to_ui": (conversion("G_FPTOUI_SAT", "f64", "i32"), conversion("G_FPTOUI", "f64", "i32"), False),
    "sat_300": (*fold("G_FPTOSI_SAT", "f32", 0x43960000, "i8", 127), True),
    "sat_300_modular": (*fold("G_FPTOSI_SAT", "f32", 0x43960000, "i8", 44), False),
    "sat_minus_200": (*fold("G_FPTOSI_SAT", "f32", 0xC3480000, "i8", -128), True),
    "usat_minus_200": (*fold("G_FPTOUI_SAT", "f32", 0xC3480000, "i8", 0), True),
    "usat_300": (*fold("G_FPTOUI_SAT", "f32", 0x43960000, "i8", 255), True),
    "sat_nan": (*fold("G_FPTOSI_SAT", "f32", 0x7FC00000, "i32", 0), True),
    "sat_nan_wrong": (*fold("G_FPTOSI_SAT", "f32", 0x7FC00000, "i32", 1), False),
    "sat_modular": (conversion("G_FPTOSI_SAT", "f32", "i8"), modular("G_FPTOSI_SAT", "i8"), False),
    # 29C06
    "si_2_24_1": (*fold("G_SITOFP", "i32", (1 << 24) + 1, "f32", 0x4B800000), True),
    "si_2_24_1_up": (*fold("G_SITOFP", "i32", (1 << 24) + 1, "f32", 0x4B800001), False),
    "si_2_24_2": (*fold("G_SITOFP", "i32", (1 << 24) + 2, "f32", 0x4B800001), True),
    "si_2_53_1": (*fold("G_SITOFP", "i64", (1 << 53) + 1, "f64", 0x4340000000000000), True),
    "si_negative": (*fold("G_SITOFP", "i32", -16777216, "f32", 0xCB800000), True),
    "si_or_ui": (conversion("G_SITOFP", "i32", "f32"), conversion("G_UITOFP", "i32", "f32"), False),
    "ui_or_si": (conversion("G_UITOFP", "i16", "f16"), conversion("G_SITOFP", "i16", "f16"), False),
    "zext_ui": (conversion("G_UITOFP", "i16", "f32"), function(
        "i16", "%1:_(i32) = G_ZEXT %0(i16)", "%2:_(f32) = G_UITOFP %1(i32)", result="%2", ty="f32"), True),
    "zext_si": (conversion("G_UITOFP", "i16", "f32"), function(
        "i16", "%1:_(i32) = G_ZEXT %0(i16)", "%2:_(f32) = G_SITOFP %1(i32)", result="%2", ty="f32"), True),
    "sext_si": (conversion("G_SITOFP", "i16", "f32"), function(
        "i16", "%1:_(i32) = G_SEXT %0(i16)", "%2:_(f32) = G_SITOFP %1(i32)", result="%2", ty="f32"), True),
    "sext_ui": (conversion("G_SITOFP", "i16", "f32"), function(
        "i16", "%1:_(i32) = G_SEXT %0(i16)", "%2:_(f32) = G_UITOFP %1(i32)", result="%2", ty="f32"), False),
    # 29C07. The width of the integer is the bound: each value is exact.
    "trip_si_i16_f32": (round_trip("G_SITOFP", "f32", "G_FPTOSI", "i16"), same("i16"), True),
    "trip_ui_i8_f16": (round_trip("G_UITOFP", "f16", "G_FPTOUI", "i8"), same("i8"), True),
    "trip_si_i32_f64": (round_trip("G_SITOFP", "f64", "G_FPTOSI", "i32"), same("i32"), True),
    "trip_ui_i32_f64": (round_trip("G_UITOFP", "f64", "G_FPTOUI", "i32"), same("i32"), True),
    "trip_sat_i32_f64": (round_trip("G_SITOFP", "f64", "G_FPTOSI_SAT", "i32"), same("i32"), True),
    # The bits that the AND clears are a fact of the statement itself.
    "trip_masked_ui": (*masked(False, 16777215), True),
    "trip_masked_si": (*masked(True, 65535), True),
    # Without a bound, 2^24 + 1 is not exact.
    "trip_ui_i32_f32": (round_trip("G_UITOFP", "f32", "G_FPTOUI", "i32"), same("i32"), False),
    "trip_si_i32_f32": (round_trip("G_SITOFP", "f32", "G_FPTOSI", "i32"), same("i32"), False),
    "trip_si_i16_f16": (round_trip("G_SITOFP", "f16", "G_FPTOSI", "i16"), same("i16"), False),
    "trip_masked_wide": (*masked(False, 33554431), False),
    # With `nneg` a negative operand gives poison. Without the flag it is the pair `si_or_ui`.
    "ui_nneg": (function("i32", "%1:_(f32) = nneg G_UITOFP %0(i32)", result="%1", ty="f32"),
                conversion("G_SITOFP", "i32", "f32"), True),
    # bf16, 29C04. 0x3C00 is 2^-7 here, and it is 1 in f16.
    "bf16_si": (*fold("G_FPTOSI", "bf16", 0xBFE0, "i32", -1), True),
    "bf16_si_floor": (*fold("G_FPTOSI", "bf16", 0xBFE0, "i32", -2), False),
    "bf16_ui_minus_half": (*fold("G_FPTOUI", "bf16", 0xBF00, "i32", 0), True),
    "bf16_one_of_f16": (*fold("G_FPTOSI", "bf16", 0x3C00, "i32", 1), False),
    "bf16_or_f16": (conversion("G_FPTOSI_SAT", "bf16", "i32"), conversion("G_FPTOSI_SAT", "f16", "i32"), False),
    "bf16_nan_gives_poison": (*fold("G_FPTOSI", "bf16", 0x7FC0, "i32", 0)[::-1], False),
    # bf16, 29C05.
    "bf16_si_to_sat": (conversion("G_FPTOSI", "bf16", "i32"), conversion("G_FPTOSI_SAT", "bf16", "i32"), True),
    "bf16_ui_to_sat": (conversion("G_FPTOUI", "bf16", "i8"), conversion("G_FPTOUI_SAT", "bf16", "i8"), True),
    "bf16_sat_to_si": (conversion("G_FPTOSI_SAT", "bf16", "i32"), conversion("G_FPTOSI", "bf16", "i32"), False),
    "bf16_sat_to_ui": (conversion("G_FPTOUI_SAT", "bf16", "i8"), conversion("G_FPTOUI", "bf16", "i8"), False),
    "bf16_sat_300": (*fold("G_FPTOSI_SAT", "bf16", 0x4396, "i8", 127), True),
    "bf16_sat_300_modular": (*fold("G_FPTOSI_SAT", "bf16", 0x4396, "i8", 44), False),
    "bf16_sat_nan": (*fold("G_FPTOUI_SAT", "bf16", 0x7FC0, "i32", 0), True),
    # bf16, 29C06. 257 and 259 are ties between two bf16 values.
    "bf16_257": (*fold("G_SITOFP", "i16", 257, "bf16", 0x4380), True),
    "bf16_257_up": (*fold("G_SITOFP", "i16", 257, "bf16", 0x4381), False),
    "bf16_259": (*fold("G_UITOFP", "i16", 259, "bf16", 0x4382), True),
    "bf16_negative": (*fold("G_SITOFP", "i8", -128, "bf16", 0xC300), True),
    "bf16_si_or_ui": (conversion("G_SITOFP", "i16", "bf16"), conversion("G_UITOFP", "i16", "bf16"), False),
    "bf16_zext_ui": (conversion("G_UITOFP", "i8", "bf16"), function(
        "i8", "%1:_(i16) = G_ZEXT %0(i8)", "%2:_(bf16) = G_UITOFP %1(i16)", result="%2", ty="bf16"), True),
    "bf16_sext_ui": (conversion("G_SITOFP", "i8", "bf16"), function(
        "i8", "%1:_(i16) = G_SEXT %0(i8)", "%2:_(bf16) = G_UITOFP %1(i16)", result="%2", ty="bf16"), False),
    # bf16, 29C07. The significand has 8 bits.
    "bf16_trip_ui_i8": (round_trip("G_UITOFP", "bf16", "G_FPTOUI", "i8"), same("i8"), True),
    "bf16_trip_si_i8": (round_trip("G_SITOFP", "bf16", "G_FPTOSI", "i8"), same("i8"), True),
    "bf16_trip_masked": (*masked_bf16(255), True),
    "bf16_trip_masked_wide": (*masked_bf16(511), False),
    "bf16_trip_si_i16": (round_trip("G_SITOFP", "bf16", "G_FPTOSI", "i16"), same("i16"), False),
}


def resized(ty, *steps):
    """`%0` of type `ty`, then one conversion to each type of `steps`."""
    code, at, value = [], ty, "%0"
    for k, to in enumerate(steps):
        op = "G_FPEXT" if SIZES[to] > SIZES[at] else "G_FPTRUNC"
        code.append(f"%{k + 1}:_({to}) = {op} {value}({at})")
        at, value = to, f"%{k + 1}"
    return function(ty, *code, result=value, ty=at)


def truncated(ty, value, to):
    return [constant(ty, value), f"%1:_({to}) = G_FPTRUNC %0({ty})", *leave("%1", to)]


TWICE = 0x3FF0020000008000  # 1 + 2^-11 + 2^-25 in f64: above the f16 midpoint, and f32 rounds it to the midpoint
CASES = {
    # 29C01. Extend, then truncate, gives each value back. A NaN can come back too ("Unchanged NaN propagation").
    "trip_f16_f64": (resized("f16", "f64", "f16"), same("f16"), True, None),
    "trip_f32_f64": (resized("f32", "f64", "f32"), same("f32"), True, None),
    # Truncate, then extend, loses 2^-23.
    "narrow_f32_f16": (resized("f32", "f16", "f32"), same("f32"), False, 0x3F800001),
    "narrow_f32_bf16": (resized("f32", "bf16", "f32"), same("f32"), False, 0x3F800001),
    # 29C02. The midpoint after 1 is 1 + 2^-11 in f16 and 1 + 2^-8 in bf16. Each tie goes to 1.
    "tie_f16": (truncated("f32", 0x3F801000, "f16"), literal("f16", 0x3C00), True, None),
    "tie_f16_up": (truncated("f32", 0x3F801000, "f16"), literal("f16", 0x3C01), False, 0),
    "above_f16": (truncated("f32", 0x3F801001, "f16"), literal("f16", 0x3C01), True, None),
    "below_f16": (truncated("f32", 0x3F800FFF, "f16"), literal("f16", 0x3C00), True, None),
    "odd_tie_f16": (truncated("f32", 0x3F803000, "f16"), literal("f16", 0x3C02), True, None),
    "tie_bf16": (truncated("f32", 0x3F808000, "bf16"), literal("bf16", 0x3F80), True, None),
    "tie_bf16_up": (truncated("f32", 0x3F808000, "bf16"), literal("bf16", 0x3F81), False, 0),
    "above_bf16": (truncated("f32", 0x3F808001, "bf16"), literal("bf16", 0x3F81), True, None),
    "below_bf16": (truncated("f32", 0x3F807FFF, "bf16"), literal("bf16", 0x3F80), True, None),
    # The threshold of f16 is far below the one of bf16.
    "f16_midpoint_bf16": (truncated("f32", 0x3F801001, "bf16"), literal("bf16", 0x3F81), False, 0),
    # 29C03. Two roundings are not one rounding, in both directions of the fold.
    "round_twice": (resized("f64", "f16"), resized("f64", "f32", "f16"), False, TWICE),
    "round_once": (resized("f64", "f32", "f16"), resized("f64", "f16"), False, TWICE),
    # 29C03 with an integer: the value below 2 gives 1, and f16 rounds it to 2 first.
    "narrow_then_integer": (conversion("G_FPTOSI", "f32", "i32"), function(
        "f32", "%1:_(f16) = G_FPTRUNC %0(f32)", "%2:_(i32) = G_FPTOSI %1(f16)", result="%2", ty="i32"), False, 0x3FFFFFFF),
}

OPEN = {
    # 29C07: the bound comes from another block. WAITS FOR 2.7 A: the integer fact of an edge.
    # tests/RegionTripFact.lean proves it with the fact, and refutes the limit 2^25.
    "guarded_trip": guarded(1 << 24),
    "guarded_trip_wide": guarded(1 << 25),
    # The type `i16` does not name the format of an FP value.
    "si_s16": (conversion("G_SITOFP", "i32", "f32"), function(
        "i32", "%1:_(s16) = G_SITOFP %0(i32)", "%2:_(f32) = G_SITOFP %0(i32)", result="%2", ty="f32")),
    # Two roundings through binary32 are not one. WAITS FOR 2.9 A3.
    "si_wide_bf16": (conversion("G_SITOFP", "i32", "bf16"), conversion("G_UITOFP", "i32", "bf16")),
    # The next operation is a choice site. WAITS FOR 2.6 C2.
    "si_through_f64": (conversion("G_FPTOSI", "f32", "i32"), function(
        "f32", "%1:_(f64) = G_FPEXT %0(f32)", "%2:_(i32) = G_FPTOSI %1(f64)", result="%2", ty="i32")),
}

__all__ = ["CASES", "OPEN", "PAIRS", "ROWS", "TWICE", "narrow"]
