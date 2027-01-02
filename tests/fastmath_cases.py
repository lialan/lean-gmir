"""MIR pairs for 29C08 to 29C15 (Phase 2.9, C2). The expected results come from the pinned LangRef.md, "Fast-Math Flags" and
"Rewrite-based flags", and from tests/data/float-ledger.json, before any run.

CASES has the form of `float_cases.CASES`: name -> (acceptance ids, old, new, expected). The fourth field of a pair without a
verdict is the start of its reason. GAPS has one function for each form without a meaning.
"""
from float_cases import PROVED, REFUTED, live

KEYWORD = {"f16": "half", "bf16": "bfloat", "f32": "float", "f64": "double"}
FAST = "nnan ninf nsz arcp contract afn reassoc "
C, R, A, N = "contract ", "reassoc ", "arcp ", "afn "
MZERO, QNAN = 0x80000000, 0x7FC00000


def take(ty, *names):
    """The arguments. An f16 value has a register of 32 bits, and an f64 value has two registers."""
    code, at = [], 0
    for n in names:
        if ty in ("f16", "bf16"):
            integer = f"%{n}1:_(i16) = G_TRUNC %{n}0(i32)"
            code += [f"%{n}0:_(i32) = COPY $vgpr{at}", integer, f"%{n}:_({ty}) = G_BITCAST %{n}1(i16)"]
        elif ty == "f64":
            code += [f"%{n}:_(f64) = COPY $vgpr{at}_vgpr{at + 1}"]
        else:
            code += [f"%{n}:_({ty}) = COPY $vgpr{at}"]
        at += 2 if ty == "f64" else 1
    return code


def give(ty, *names):
    code, at = [], 0
    for n in names:
        if ty in ("f16", "bf16"):
            code += [f"%{n}8:_(i16) = G_BITCAST %{n}({ty})", f"%{n}9:_(i32) = G_ANYEXT %{n}8(i16)", f"$vgpr{at} = COPY %{n}9(i32)"]
        elif ty == "f64":
            code += [f"$vgpr{at}_vgpr{at + 1} = COPY %{n}(f64)"]
        else:
            code += [f"$vgpr{at} = COPY %{n}({ty})"]
        at += 2 if ty == "f64" else 1
    return code


def number(n, bits, ty="f32"):
    digits = dict(f16=4, bf16=4, f32=8, f64=16)[ty]
    return f"%{n}:_({ty}) = G_FCONSTANT {KEYWORD[ty]} f0x{bits:0{digits}X}"


def op(n, name, *operands, flags="", ty="f32"):
    return f"%{n}:_({ty}) = {flags}{name} " + ", ".join(f"%{x}" for x in operands)


def run(names, *code, out=("r",), ty="f32"):
    return [*take(ty, *names), *code, *give(ty, *out)]


def flag(n, text):
    """An `i1` result as an `i32` value in the first return register."""
    return [f"%{n}:_(i1) = {text}", f"%w:_(i32) = G_ZEXT %{n}(i1)", "$vgpr0 = COPY %w(i32)"]


def compare(p, a, b, flags="", ty="f32"):
    return f"{flags}G_FCMP floatpred({p}), %{a}({ty}), %{b}"


def test(names, *code, last, ty="f32"):
    return [*take(ty, *names), *code, *flag("t", last)]


def constant(names, value, ty="f32"):
    return test(names, last="G_CONSTANT i1 " + ("true" if value else "false"), ty=ty)


def bits(names, value, ty="f32"):
    return run(names, number("r", value, ty), ty=ty)


ONE = dict(f16=0x3C00, bf16=0x3F80, f32=0x3F800000, f64=0x3FF0 << 48)


def total(flags="", ty="f32"):
    return op("r", "G_FADD", "a", "b", flags=flags, ty=ty)


def is_infinite(flags):
    return test("ab", total(flags), last="G_IS_FPCLASS %r(f32), 516")


def plus_zero(flags="", **given):
    return run("a", number("z", 0), op("r", "G_FADD", "a", "z", flags=flags), **given)


def inverse(flags="", out=("i",)):
    """1 / (a + +0)."""
    return run("a", number("z", 0), op("r", "G_FADD", "a", "z", flags=flags), number("o", ONE["f32"]), op("i", "G_FDIV", "o", "r"), out=out)


def separate(mul="", add="", ty="f32"):
    return run("abc", op("m", "G_FMUL", "a", "b", flags=mul, ty=ty), op("r", "G_FADD", "m", "c", flags=add, ty=ty), ty=ty)


def fused(flags="", ty="f32"):
    return run("abc", op("r", "G_FMA", "a", "b", "c", flags=flags, ty=ty), ty=ty)


def left(inner="", outer="", name="G_FADD", **given):
    """(a + b) + c."""
    return run("abc", op("s", name, "a", "b", flags=inner), op("r", name, "s", "c", flags=outer), **given)


def right(inner="", outer="", name="G_FADD", **given):
    """a + (b + c)."""
    return run("abc", op("s", name, "b", "c", flags=inner), op("r", name, "a", "s", flags=outer), **given)


def both_sums(old):
    """(a + b) + c, and a second user of the intermediate sum. The new side gives that user another sum."""
    if old:
        return left(R, R, out=("s", "r"))
    return run("abc", op("s", "G_FADD", "b", "c"), op("r", "G_FADD", "a", "s"), out=("s", "r"))


def divide(flags="", ty="f32"):
    return run("ab", op("r", "G_FDIV", "a", "b", flags=flags, ty=ty), ty=ty)


def reciprocal(first="", last="", ty="f32"):
    """a * (1 / b)."""
    return run("ab", number("o", ONE[ty], ty), op("i", "G_FDIV", "o", "b", flags=first, ty=ty), op("r", "G_FMUL", "a", "i", flags=last, ty=ty),
               ty=ty)


def nested(flags):
    """a / (b / c)."""
    return run("abc", op("q", "G_FDIV", "b", "c", flags=flags), op("r", "G_FDIV", "a", "q", flags=flags))


def swapped(flags=""):
    """a * (c / b)."""
    return run("abc", op("q", "G_FDIV", "c", "b", flags=flags), op("r", "G_FMUL", "a", "q", flags=flags))


def root(flags=""):
    return run("a", op("r", "G_FSQRT", "a", flags=flags))


def negated(old):
    """The pair (y, -y) for y = a + +0. The new side has the sign of `nsz` in one of its two values only."""
    if old:
        return plus_zero("nsz ")[:-1] + [op("n", "G_FNEG", "r"), *give("f32", "r", "n")]
    return plus_zero()[:-1] + [op("n", "G_FNEG", "r"), *give("f32", "a", "n")]


def chosen(flags, second="b"):
    """A G_SELECT of two values. With `second` = `n` the other value is a NaN."""
    return ["%a:_(f32) = COPY $vgpr0", "%b:_(f32) = COPY $vgpr1", "%d:_(i32) = COPY $vgpr2", "%c:_(i1) = G_TRUNC %d(i32)",
            number("n", QNAN), f"%r:_(f32) = {flags}G_SELECT %c(i1), %a, %{second}", "$vgpr0 = COPY %r(f32)"]


def convert(text):
    return ["%a:_(i32) = COPY $vgpr0", f"%r:_(f32) = {text} %a(i32)", "$vgpr0 = COPY %r(f32)"]


def infinity(flags=""):
    """A comparison of `a` with +infinity."""
    return test("a", number("i", 0x7F800000), last=compare("oeq", "a", "i", flags))


SELF = test("a", last=compare("oeq", "a", "a"))
# A sum of two constants: infinity + -infinity is a NaN, and the largest number two times is an infinity.
def two(flags, x, y):
    return run("", number("x", x), number("y", y), op("r", "G_FADD", "x", "y", flags=flags))


def three(flags, x, y, z):
    """(x + y) + z for three constants."""
    return run("", number("x", x), number("y", y), number("z", z), op("s", "G_FADD", "x", "y", flags=flags), op("r", "G_FADD", "s", "z", flags=flags))


def quotient(flags, x, y):
    """x / y for two constants."""
    return run("", number("x", x), number("y", y), op("r", "G_FDIV", "x", "y", flags=flags))


def other_zero(bits_):
    """A sum with `nsz`, and 1 / 0 for another zero."""
    return run("a", number("z", 0), op("r", "G_FADD", "a", "z", flags="nsz "), number("o", ONE["f32"]), number("y", bits_),
               op("i", "G_FDIV", "o", "y"), out=("r", "i"))


def unary(name, flags, ty="f32", source="f32"):
    return [*take(source, "a"), f"%r:_({ty}) = {flags}{name} %a({source})", *give(ty, "r")]


PINF, MINF, HUGE = 0x7F800000, 0xFF800000, 0x7F7FFFFF
B24, MB24, TINY = 0x4B800000, 0xCB800000, 0x00200000       # 2^24, -2^24, and 2^-128: its reciprocal is not finite in f32
SAME = run("a", out=("a",))
FIVE, THREE = (dict(f16=h, f32=s, f64=d << 48) for h, s, d in ((0x4500, 0x40A00000, 0x4014), (0x4200, 0x40400000, 0x4008)))
# 5 / 3, and 5 * (1 / 3) with the rounded reciprocal. The two numbers of f32 are in the ledger.
FIVE_THIRDS = dict(f16=(0x3EAB, 0x3EAA), f32=(0x3FD55555, 0x3FD55556), f64=(0x3FFAAAAAAAAAAAAB, 0x3FFAAAAAAAAAAAAA))
WITNESS = 0x3F800001, 0x3F7FFFFE, 0xBF800000        # 29B10: one rounding gives -2^-46, and two give +0.


def number_class(flags, x, y):
    """The infinity class of a sum of two constants."""
    return [*two(flags, x, y)[:-1], *flag("t", "G_IS_FPCLASS %r(f32), 516")]


def answer(value):
    return flag("t", "G_CONSTANT i1 " + ("true" if value else "false"))


def times(flags, x, y):
    return run("", number("x", x), number("y", y), op("r", "G_FMUL", "x", "y", flags=flags))


def two_users(flags):
    """The bits of y and of -y for y = -0 + +0."""
    return [*two(flags, MZERO, 0)[:-1], op("n", "G_FNEG", "r"), "%u:_(i32) = G_BITCAST %r(f32)", "%v:_(i32) = G_BITCAST %n(f32)",
            "$vgpr0 = COPY %u(i32)", "$vgpr1 = COPY %v(i32)"]


def words(*values):
    return [*(f"%u{k}:_(i32) = G_CONSTANT i32 {x - (x >> 31 << 32)}" for k, x in enumerate(values)),
            *(f"$vgpr{k} = COPY %u{k}(i32)" for k in range(len(values)))]


def inverse_of_zero(flags):
    """1 / (-0 + +0)."""
    return [*two(flags, MZERO, 0)[:-1], number("o", ONE["f32"]), op("i", "G_FDIV", "o", "r"), *give("f32", "i")]


def fraction(flags, x, y, ty="f32"):
    return run("", number("x", x, ty), number("y", y, ty), op("r", "G_FDIV", "x", "y", flags=flags, ty=ty), ty=ty)


def product(x, y, ty="f32"):
    """x * (1 / y) for two constants."""
    return run("", number("x", x, ty), number("y", y, ty), number("o", ONE[ty], ty), op("i", "G_FDIV", "o", "y", ty=ty),
               op("r", "G_FMUL", "x", "i", ty=ty), ty=ty)


def witness(mul="", add=""):
    """The numbers of 29B10 with two operations."""
    a, b, c = WITNESS
    return run("", number("a", a), number("b", b), number("c", c), op("m", "G_FMUL", "a", "b", flags=mul), op("r", "G_FADD", "m", "c", flags=add))


def negate(code, flags="", names=""):
    """-q for the value `q` of the code."""
    return run(names, *code, op("r", "G_FNEG", "q", flags=flags))


def replaced(code, mask, names=""):
    """1.0 if the class of `q` is in the mask, else -q."""
    return run(names, *code, f"%t:_(i1) = G_IS_FPCLASS %q(f32), {mask}", number("o1", ONE["f32"]), op("n", "G_FNEG", "q"),
               "%r:_(f32) = G_SELECT %t(i1), %o1, %n")


def older(lines):
    """The same function with types that name no format."""
    return [line.replace("(f32)", "(s32)").replace("(i1)", "(s1)").replace("(i32)", "(s32)") for line in lines]


# 0 / 2^-128 is +0, and 0 * (1 / 2^-128) is a NaN.
ZERO_QUOTIENT = [number("z", 0), number("d", TINY), op("q", "G_FDIV", "z", "d", flags=A)]
# (M - M) - (-M) is M, and (M + M) - M is an infinity. float_flags.py has no form for a difference, so there is only a hole.
DIFFERENCE = [number("x", HUGE), number("y", HUGE | 1 << 31), op("s", "G_FSUB", "x", "x", flags=R), op("q", "G_FSUB", "s", "y", flags=R)]
# As many quotients as a function can have forms (`ALTERNATIVES`), and then the quotient above. 1 / 2 is exact.
LATER = [number("e", ONE["f32"]), number("w", 0x40000000), *(op(f"e{k}", "G_FDIV", "e", "w", flags=A) for k in range(12)), *ZERO_QUOTIENT]
SUM = op("s", "G_FADD", "a", "b", flags=N)
SUBTRACT = [op("s", "G_FSUB", "a", "b", flags=R), op("q", "G_FSUB", "s", "c", flags=R)]



def chain(flags):
    """-((a + b) * a) with `afn` on the sum and `nnan` on the product."""
    return run("ab", SUM, op("t", "G_FMUL", "s", "a", flags="nnan "), op("r", "G_FNEG", "t", flags=flags))


def narrow(ty, flags):
    """--(a * b) with `contract` on the product."""
    return run("ab", op("m", "G_FMUL", "a", "b", flags=C, ty=ty), op("n", "G_FNEG", "m", ty=ty), op("r", "G_FNEG", "n", flags=flags, ty=ty), ty=ty)


def fast_chain(flags):
    """(a + b) * a - b with all flags on the first two operations."""
    return run("ab", op("s", "G_FADD", "a", "b", flags=FAST), op("t", "G_FMUL", "s", "a", flags=FAST), op("r", "G_FSUB", "t", "b", flags=flags))


def kept(line, twice=False):
    """The operation on `a` and `b`. With `twice` its result has two negations."""
    return run("ab", number("k", ONE["f32"]), line, *([op("n", "G_FNEG", "r"), op("p", "G_FNEG", "n")] if twice else []), out=("p" if twice else "r",))


KEPT = {"afn": op("r", "G_FDIV", "a", "b", flags=N), "arcp": op("r", "G_FDIV", "a", "b", flags=A), "all": op("r", "G_FADD", "a", "b", flags=FAST),
        "root": op("r", "G_FSQRT", "a", flags=N), "constant": op("r", "G_FADD", "a", "k", flags=R), "same": op("r", "G_FADD", "a", "a", flags=R + N)}


CASES = {
    # 29C08. The operands of a comparison with `nnan` are not NaNs, or the result is poison.
    "nnan_self": (("29C08.legal",), test("a", last=compare("oeq", "a", "a", "nnan ")), constant("a", True), PROVED),
    "nnan_self_without": (("29C08.removed",), SELF, constant("a", True), REFUTED),
    "nnan_drop": (("29C08.legal",), test("ab", last=compare("olt", "a", "b", "nnan ")), test("ab", last=compare("olt", "a", "b")), PROVED),
    # The new side adds the assumption. The old one permits a NaN.
    "nnan_add": (("29C08.beyond",), test("ab", last=compare("olt", "a", "b")), test("ab", last=compare("olt", "a", "b", "nnan ")), REFUTED),
    "nnan_infinity": (("29C08.beyond",), infinity("nnan "), constant("a", False), REFUTED),
    # No operand is a NaN, and the result is one.
    "nnan_result": (("29C08.result",), two("nnan ", PINF, MINF), bits("", 0), PROVED),
    "nnan_result_without": (("29C08.result",), two("", PINF, MINF), bits("", 0), REFUTED),
    "nnan_sum_drop": (("29C08.legal",), run("ab", total("nnan ")), run("ab", total()), PROVED),
    "nnan_sum_add": (("29C08.beyond",), run("ab", total()), run("ab", total("nnan ")), REFUTED),
    # The result of a select counts, and the other arm does not.
    "nnan_select": (("29C08.legal",), chosen("nnan ", "n"), SAME, PROVED),
    "nnan_select_without": (("29C08.removed",), chosen("", "n"), SAME, REFUTED),
    # 29C09.
    "ninf_sum": (("29C09.legal",), is_infinite("ninf "), constant("ab", False), PROVED),
    "ninf_sum_without": (("29C09.removed",), is_infinite(""), constant("ab", False), REFUTED),
    "ninf_sum_nnan": (("29C09.beyond",), is_infinite("nnan "), constant("ab", False), REFUTED),
    "ninf_test": (("29C09.poison",), infinity("ninf "), constant("a", False), PROVED),
    "ninf_test_add": (("29C09.poison",), infinity(), infinity("ninf "), REFUTED),
    "ninf_overflow": (("29C09.poison",), two("ninf ", HUGE, HUGE), bits("", 0), PROVED),
    "ninf_overflow_without": (("29C09.beyond",), two("", HUGE, HUGE), bits("", 0), REFUTED),
    # The numbers of the ledger. Two finite operands overflow, and 1 + 2 does not.
    "ninf_overflow_class": (("29C09.poison",), number_class("ninf ", HUGE, HUGE), answer(False), PROVED),
    "ninf_overflow_class_without": (("29C09.removed",), number_class("", HUGE, HUGE), answer(False), REFUTED),
    "ninf_finite_sum": (("29C09.legal",), two("ninf ", ONE["f32"], 0x40000000), bits("", 0x40400000), PROVED),
    "ninf_finite_class": (("29C09.legal",), number_class("ninf ", ONE["f32"], 0x40000000), answer(False), PROVED),
    "ninf_finite_class_true": (("29C09.beyond",), number_class("ninf ", ONE["f32"], 0x40000000), answer(True), REFUTED),
    # `nneg` on G_UITOFP.
    "nneg_drop": (("29C15.fast",), convert("nneg G_UITOFP"), convert("G_UITOFP"), PROVED),
    "nneg_add": (("29C15.no_union",), convert("G_UITOFP"), convert("nneg G_UITOFP"), REFUTED),
    # 29C10.
    "nsz_plus_zero": (("29C10.legal", "29C10.bitcast"), plus_zero("nsz "), SAME, PROVED),
    "nsz_plus_zero_without": (("29C10.removed",), plus_zero(), SAME, REFUTED),
    "nsz_drop": (("29C10.legal",), run("ab", total("nsz ")), run("ab", total()), PROVED),
    "nsz_add": (("29C10.removed",), run("a", number("z", MZERO), op("r", "G_FADD", "a", "z")),
                run("a", number("z", MZERO), op("r", "G_FADD", "a", "z", flags="nsz ")), REFUTED),
    # A NaN and an infinity stay: infinity * 0 is a NaN.
    "nsz_times_zero": (("29C10.beyond",), run("a", number("z", 0), op("r", "G_FMUL", "a", "z", flags="nsz ")), bits("a", 0), REFUTED),
    # One execution has one sign, and each user of the result sees it.
    "nsz_two_uses": (("29C10.bitcast",), negated(True), negated(False), REFUTED),
    "nsz_division": (("29C10.division",), inverse("nsz "), run("a", number("o", ONE["f32"]), op("i", "G_FDIV", "o", "a"), out=("i",)), PROVED),
    "nsz_division_without": (("29C10.division",), inverse(), run("a", number("o", ONE["f32"]), op("i", "G_FDIV", "o", "a"), out=("i",)), REFUTED),
    # Another zero has no flag.
    "nsz_other_zero": (("29C10.division",), other_zero(0), other_zero(MZERO), REFUTED),
    # Each special operand alone, and the two zeros of a finite product.
    "nsz_infinity_times_zero": (("29C10.beyond",), times("nsz ", PINF, 0), bits("", 0), REFUTED),
    "nsz_nan_times_zero": (("29C10.beyond",), times("nsz ", QNAN, 0), bits("", 0), REFUTED),
    "nsz_one_times_zero": (("29C10.legal",), times("nsz ", ONE["f32"], MZERO), bits("", 0), PROVED),
    "nsz_one_times_zero_without": (("29C10.removed",), times("", ONE["f32"], MZERO), bits("", 0), REFUTED),
    # The bits of y and -y for a zero y: they have different signs, and the flag permits both orders.
    "nsz_users_equal": (("29C10.bitcast",), two_users("nsz "), words(0, 0), REFUTED),
    "nsz_users_equal_minus": (("29C10.bitcast",), two_users("nsz "), words(MZERO, MZERO), REFUTED),
    "nsz_users_plus": (("29C10.bitcast",), two_users("nsz "), words(0, MZERO), PROVED),
    "nsz_users_minus": (("29C10.bitcast",), two_users("nsz "), words(MZERO, 0), PROVED),
    "nsz_users_without": (("29C10.bitcast",), two_users(""), words(MZERO, 0), REFUTED),
    "nsz_inverse_of_zero": (("29C10.division",), inverse_of_zero("nsz "), bits("", MINF), PROVED),
    "nsz_inverse_of_zero_without": (("29C10.division",), inverse_of_zero(""), bits("", MINF), REFUTED),
    # 29C11, with the operands of 29B10.
    "fuse": (("29C11.legal",), separate(C, C), fused(), PROVED),
    "fuse_f64": (("29C11.legal",), separate(C, C, "f64"), fused("", "f64"), PROVED),
    "fuse_keeps_flag": (("29C11.legal",), separate(C, C), fused(C), PROVED),
    "fuse_not_required": (("29C11.kept",), separate(C, C), separate(), PROVED),
    "fuse_without": (("29C11.removed",), separate(), fused(), REFUTED),
    "fuse_only_mul": (("29C11.removed",), separate(C, ""), fused(), REFUTED),
    "fuse_only_add": (("29C11.removed",), separate("", C), fused(), REFUTED),
    # The new side permits a fusion that the old one does not.
    "fuse_added": (("29C11.removed",), separate(), separate(C, C), REFUTED),
    "fuse_reassociate": (("29C11.beyond",), left(C, C), right(C, C), REFUTED),
    "fuse_witness": (("29C11.legal",), witness(C, C), bits("", 0xA8800000), PROVED),
    "fuse_witness_without": (("29C11.removed",), witness(), bits("", 0xA8800000), REFUTED),
    "fuse_witness_only_mul": (("29C11.removed",), witness(C, ""), bits("", 0xA8800000), REFUTED),
    "fuse_witness_only_add": (("29C11.removed",), witness("", C), bits("", 0xA8800000), REFUTED),
    "fuse_older_types": (("29C11.legal",), older(separate(C, C)), older(fused()), PROVED),
    "contract_2_24": (("29C11.beyond",), three(C, B24, ONE["f32"], MB24), bits("", ONE["f32"]), REFUTED),
    # 29C12: (2^24 + 1) - 2^24 is 0, and 2^24 + (1 - 2^24) is 1.
    "reassociate": (("29C12.legal", "29C12.special"), left(R, R), right(), PROVED),
    "reassociate_product": (("29C12.legal",), left(R, R, "G_FMUL"), right("", "", "G_FMUL"), PROVED),
    "reassociate_not_required": (("29C12.legal",), left(R, R), left(), PROVED),
    "reassociate_without": (("29C12.removed", "29C12.special"), left(), right(), REFUTED),
    "reassociate_inner": (("29C12.flags",), left(R, ""), right(), REFUTED),
    "reassociate_outer": (("29C12.flags",), left("", R), right(), REFUTED),
    "reassociate_two_uses": (("29C12.beyond",), both_sums(True), both_sums(False), REFUTED),
    # The two sums of the demonstration, and an overflow or a NaN of only one order.
    "reassociate_2_24": (("29C12.legal",), three(R, B24, ONE["f32"], MB24), bits("", ONE["f32"]), PROVED),
    "reassociate_2_24_without": (("29C12.removed",), three("", B24, ONE["f32"], MB24), bits("", ONE["f32"]), REFUTED),
    "reassociate_overflow": (("29C12.special",), three(R, HUGE, HUGE, HUGE | 1 << 31), bits("", HUGE), PROVED),
    "reassociate_overflow_without": (("29C12.special",), three("", HUGE, HUGE, HUGE | 1 << 31), bits("", HUGE), REFUTED),
    "reassociate_nan": (("29C12.special",), three(R, HUGE, HUGE, MINF), bits("", MINF), PROVED),
    "reassociate_nan_without": (("29C12.special",), three("", HUGE, HUGE, MINF), bits("", MINF), REFUTED),
    # 29C13. 1 / 2^-128 overflows, so the product is infinite and the quotient is 1. For the divisors 0 and infinity both are equal.
    "reciprocal_subnormal": (("29C13.special",), quotient(A, TINY, TINY), bits("", PINF), PROVED),
    "reciprocal_subnormal_kept": (("29C13.special",), quotient(A, TINY, TINY), bits("", ONE["f32"]), PROVED),
    "reciprocal_subnormal_without": (("29C13.special",), quotient("", TINY, TINY), bits("", PINF), REFUTED),
    "reciprocal_zero": (("29C13.special",), quotient(A, ONE["f32"], 0), bits("", PINF), PROVED),
    "reciprocal_infinity": (("29C13.special",), quotient(A, ONE["f32"], PINF), bits("", 0), PROVED),
    "reciprocal": (("29C13.legal", "29C13.special"), divide(A), reciprocal(), PROVED),
    "reciprocal_f16": (("29C13.legal",), divide(A, "f16"), reciprocal("", "", "f16"), PROVED),
    "reciprocal_not_required": (("29C13.legal",), divide(A), divide(), PROVED),
    "reciprocal_nested": (("29C13.legal",), nested(A), swapped(), PROVED),
    "reciprocal_back": (("29C13.legal",), reciprocal(A, A), divide(), PROVED),
    "reciprocal_without": (("29C13.removed", "29C13.formats", "29C13.special"), divide(), reciprocal(), REFUTED),
    "reciprocal_without_f16": (("29C13.formats",), divide("", "f16"), reciprocal("", "", "f16"), REFUTED),
    "reciprocal_without_f64": (("29C13.formats",), divide("", "f64"), reciprocal("", "", "f64"), REFUTED),
    # 5 / 3 is an ordinary number, and so are all intermediate results.
    **{f"five_thirds_{ty}": (("29C13.legal",), fraction(A, FIVE[ty], THREE[ty], ty), product(FIVE[ty], THREE[ty], ty), PROVED)
       for ty in FIVE},
    **{f"five_thirds_{ty}_without": (("29C13.removed", "29C13.formats"), fraction("", FIVE[ty], THREE[ty], ty),
                                     product(FIVE[ty], THREE[ty], ty), REFUTED) for ty in FIVE},
    **{f"five_thirds_{ty}_{n}": ((ids,), fraction(flags, FIVE[ty], THREE[ty], ty), bits("", FIVE_THIRDS[ty][k], ty), want)
       for ty in FIVE for n, ids, flags, k, want in (
           ("kept", "29C13.legal", A, 0, PROVED), ("other", "29C13.legal", A, 1, PROVED), ("same", "29C13.legal", "", 0, PROVED),
           ("changed", "29C13.removed", "", 1, REFUTED))},
    # The special divisors with and without the flag. For 0 and infinity the two forms are equal, so no flag is necessary.
    **{f"divisor_{n}": (("29C13.special",), fraction(A, x, y), product(x, y), PROVED)
       for n, x, y in (("zero", ONE["f32"], 0), ("infinity", ONE["f32"], PINF), ("subnormal", TINY, TINY))},
    "divisor_zero_without": (("29C13.special",), fraction("", ONE["f32"], 0), product(ONE["f32"], 0), PROVED),
    "divisor_infinity_without": (("29C13.special",), fraction("", ONE["f32"], PINF), product(ONE["f32"], PINF), PROVED),
    "divisor_subnormal_without": (("29C13.special",), fraction("", TINY, TINY), product(TINY, TINY), REFUTED),
    # 29C14: no text of the pin gives an accuracy. The flag can only be ignored.
    "afn_ignored": (("29C14.ignored",), root(N), root(), PROVED),
    "afn_removed": (("29C14.removed",), divide(), reciprocal(), REFUTED),
    # 29C15. The other operations with a flag, and flags that work together.
    "nnan_minnum_drop": (("29C15.fast",), run("ab", op("r", "G_FMINNUM", "a", "b", flags="nnan ")), run("ab", op("r", "G_FMINNUM", "a", "b")), PROVED),
    "nnan_copysign_drop": (("29C15.fast",), run("ab", "%r:_(f32) = nnan G_FCOPYSIGN %a, %b(f32)"),
                           run("ab", "%r:_(f32) = G_FCOPYSIGN %a, %b(f32)"), PROVED),
    "ninf_trunc_drop": (("29C15.fast",), unary("G_FPTRUNC", "ninf ", source="f64"), unary("G_FPTRUNC", "", source="f64"), PROVED),
    "nnan_ninf_test": (("29C15.fast",), test("ab", total("nnan ninf "), last="G_IS_FPCLASS %r(f32), 519"), constant("ab", False), PROVED),
    "nsz_fma_drop": (("29C15.fast",), fused("nsz "), fused(), PROVED),
    "nsz_negate_twice": (("29C15.fast",), run("a", op("n", "G_FNEG", "a", flags="nsz "), op("r", "G_FNEG", "n")), SAME, PROVED),
    "nneg_signed": (("29C15.fast",), convert("nneg G_UITOFP"), convert("G_SITOFP"), PROVED),
    "fuse_fast": (("29C15.fast",), separate(FAST, FAST), fused(), PROVED),
    "fast_drop": (("29C15.fast",), run("ab", total(FAST)), run("ab", total()), PROVED),
    "no_union": (("29C15.no_union",), separate(C, A), fused(), REFUTED),
    "no_union_reassociate": (("29C15.no_union",), left(R, C), right(), REFUTED),
    # A value flag reads the original value, also if only an FP_REWRITE stands for the rewrite of its operand. The new side keeps the
    # sum with `afn`. Its expression is one instruction with equal operands, so both sides have one set of results for it.
    "original_minimum": (("29C15.fast",), run("abc", SUM, op("r", "G_FMINNUM", "s", "c", flags="nnan ")),
                         run("abc", SUM, op("r", "G_FMINNUM", "s", "c")), PROVED),
    "original_division": (("29C15.fast",), run("abc", SUM, op("r", "G_FDIV", "c", "s", flags="nnan nsz ")),
                          run("abc", SUM, op("r", "G_FDIV", "c", "s")), PROVED),
    # The second calculation of `t` has no choice, because a NaN is poison there. So another operation can read it.
    "original_chain": (("29C15.fast",), chain("nnan "), chain(""), PROVED),
    # The type of the original value of a register is the one of the register.
    **{f"original_{ty}": (("29C15.fast",), narrow(ty, "nnan "), narrow(ty, ""), PROVED) for ty in ("f16", "bf16")},
    "intersection": (("29C15.no_union",), separate(C + A, C + R), fused(C), PROVED),
    # An unchanged operation with each flag that permits a rewrite of it alone, and a change behind it.
    **{f"kept_{n}": (("29C15.fast",), kept(line), kept(line, True), PROVED) for n, line in KEPT.items()},
}

# Pairs without a verdict: the pin does not decide them, or this model has no form or no proof rule for them.
OPEN = {
    "afn_other_value": (("29C14.beyond",), run("ab", op("r", "G_FDIV", "a", "b", flags=N)), reciprocal(), None),
    "afn_added": (("29C14.beyond",), root(), root(N), None),
    # The pin does not say in which format a fused bf16 operation rounds.
    "fuse_bf16": (("29C11.legal",), separate(C, C, "bf16"), fused("", "bf16"), None),
    # Correct: with `nnan` the product is a zero, and `nsz` gives it each sign. The sign that the proof needs depends on `a`.
    "nnan_nsz_times_zero": (("29C15.fast",), run("a", number("z", 0), op("r", "G_FMUL", "a", "z", flags="nnan nsz ")), bits("a", 0), None),
    # Correct: the ordinary result is permitted too (reassociate_not_required). The flag of the first sum stands for a copy of its
    # constant, and a copy has no fact.
    "reassociate_2_24_kept": (("29C12.legal",), three(R, B24, ONE["f32"], MB24), bits("", 0), None),
    "fuse_witness_kept": (("29C11.kept",), witness(C, C), bits("", 0), None),
    # Correct: the fact about an extension does not go through the condition of a value flag.
    "nnan_extend_trip": (("29C15.fast",), run("a", "%x:_(f32) = nnan G_FPEXT %a(f16)", "%r:_(f16) = G_FPTRUNC %x(f32)", ty="f16"),
                         run("a", out=("a",), ty="f16"), None),
    # Correct: a third operation after two with all flags. The second calculation of the product has a zero of a free sign.
    "fast_chain": (("29C15.fast",), fast_chain(FAST), fast_chain(""), None),
    "arcp_approximate": (("29C13.beyond",), run("a", number("t", 0x40400000), op("r", "G_FDIV", "a", "t", flags=A)),
                         run("a", number("t", 0x3EAAAAAA), op("r", "G_FMUL", "a", "t")), None),
}

# Correct pairs that keep an expression of two instructions, or of one instruction with an operand that is another register on the new
# side. Only a proof about the set of all its rewrites could decide them.
OPEN |= {
    "original_drop": (("29C15.fast",), negate(SUBTRACT, "ninf ", "abc"), negate(SUBTRACT, "", "abc"), None),
    "kept_chain": (("29C15.fast",), left(R, R), [*left(R, R)[:-1], op("n", "G_FNEG", "r"), op("p", "G_FNEG", "n"), *give("f32", "p")], None),
    "kept_reassociate": (("29C12.legal",), left(R, R), right(R, R), None),
    "kept_fusion": (("29C11.legal",), separate(C, C), [*separate(C, C)[:-1], op("n", "G_FNEG", "r"), op("p", "G_FNEG", "n"), *give("f32", "p")], None)}

# Wrong pairs. BOTH sides have the flag, and the ordinary results are equal. The two expressions are not: another constant, another operand or
# another order. So a flag permits a result of the new side that the old side does not have.
ZERO_BY_ONE = [number("z", 0), number("d", ONE["f32"]), op("q", "G_FDIV", "z", "d", flags=A)]


def difference(x, flags=R):
    """(x - x) - (-1): 1, or for x = 2^24 also (2^24 + 1) - 2^24 = 0."""
    return run("", number("x", x), number("m", ONE["f32"] | 1 << 31), op("s", "G_FSUB", "x", "x", flags=flags), op("r", "G_FSUB", "s", "m", flags=flags))


def same_product(a, b, flags=C):
    """a * b - 1. The product is 1 for the numbers of 29B10 and for 1 * 1, and one rounding gives -2^-46 for the first pair."""
    return run("", number("a", a), number("b", b), number("c", WITNESS[2]), op("m", "G_FMUL", "a", "b", flags=flags), op("r", "G_FADD", "m", "c", flags=flags))


def quotients(last):
    return run("", *LATER[:-3], *last, out=("q",))


def ordered(first, second):
    """(x / y) for 0 and a second number. 0 / 2^-128 and 2^-128 * 0 are zeros."""
    return run("a", number("z", 0), number("t", TINY), op("m", "G_FMUL", "z", "t"), op("r", "G_FDIV", first, second, flags=A), out=("r",))


ALIAS = {
    # The two pairs of the review of 2026-12-23, 17:32.
    "alias_difference": (("29C12.beyond",), difference(0), difference(B24), None),
    "alias_many": (("29C13.beyond",), quotients(ZERO_BY_ONE), quotients(ZERO_QUOTIENT), None),
    # Within the limit of `ALTERNATIVES`.
    "alias_quotient": (("29C13.beyond",), run("", *ZERO_BY_ONE, out=("q",)), run("", *ZERO_QUOTIENT, out=("q",)), None),
    "alias_product": (("29C11.beyond",), same_product(ONE["f32"], ONE["f32"]), same_product(*WITNESS[:2]), None),
    # More flags, and different ones on the two sides.
    **{f"alias_difference_{n}": (("29C15.no_union",), difference(0, f), difference(B24, g), None) for n, f, g in (
        ("afn", R + N, R + N), ("arcp", R + A, R + A), ("contract", R + C, R + C), ("all", C + R + A + N, C + R + A + N), ("fewer", R + N, R), ("fast", FAST, FAST))},
    # The other operand is a register: `z` = 0 / `b`, and then the flagged division has another divisor.
    "alias_operand": (("29C13.beyond",), run("ab", number("z", 0), op("r", "G_FDIV", "z", "a", flags=A)), run("ab", number("z", 0), op("r", "G_FDIV", "z", "b", flags=A)), None),
}
# One sum with `reassoc` alone, and a chain with a second operand of the same value.
ALIAS["alias_order"] = (("29C12.beyond",), difference(0), run(
    "", number("x", B24), number("m", ONE["f32"]), number("y", MB24), op("s", "G_FADD", "x", "y", flags=R), op("r", "G_FADD", "s", "m", flags=R)), None)
OPEN |= ALIAS

# Wrong pairs. The new side replaces a NaN or an infinity that only a rewrite of the operand gives, and the original value keeps the
# promise of the value flag. An FP_REWRITE of the old side excludes a refutation, so there is no verdict.
WRONG = {
    "original_nan": (("29C08.beyond",), negate(ZERO_QUOTIENT, "nnan "), replaced(ZERO_QUOTIENT, 3), None),
    "original_infinity": (("29C09.beyond",), negate(DIFFERENCE, "ninf "), replaced(DIFFERENCE, 516), None),
    "original_nan_free": (("29C08.beyond",), negate([op("q", "G_FDIV", "a", "b", flags=A)], "nnan ", "ab"),
                          replaced([op("q", "G_FDIV", "a", "b", flags=A)], 3, "ab"), None),
    "original_infinity_free": (("29C09.beyond",), negate(SUBTRACT, "ninf ", "abc"), replaced(SUBTRACT, 516, "abc"), None),
    "original_nan_many": (("29C15.fast",), negate(LATER, "nnan "), replaced(LATER, 3), None),
}
WRONG |= {n + "_older_types": (ids, older(old), older(new), want) for n, (ids, old, new, want) in WRONG.items()}
OPEN |= WRONG

# One execution has one choice. `y` has a free sign: `m` is a number that a rewrite can change, so a second calculation of `y` would
# choose a sign again. `z` moves the sign to a finite number or to an infinity, and the value flag of `r` permits one of the signs only.
# name -> (types of m and y, the number m, the lines that make y).
MINUS_ONE, NAN64 = 0xBF800000, 0x7FF8 << 48
CHOICE = {
    "fadd": ("f32", "f32", PINF, [number("k", MINF), op("y", "G_FADD", "m", "k")]),
    "fsub": ("f32", "f32", PINF, [op("y", "G_FSUB", "m", "m")]),
    "fmul": ("f32", "f32", PINF, [number("k", 0), op("y", "G_FMUL", "m", "k")]),
    "fdiv": ("f32", "f32", 0, [op("y", "G_FDIV", "m", "m")]),
    "fsqrt": ("f32", "f32", MINUS_ONE, [op("y", "G_FSQRT", "m")]),
    "fma": ("f32", "f32", PINF, [number("k", 0), op("y", "G_FMA", "m", "k", "k")]),
    "fpext": ("f32", "f64", QNAN, ["%y:_(f64) = G_FPEXT %m(f32)"]),
    "fptrunc": ("f64", "f32", NAN64, ["%y:_(f32) = G_FPTRUNC %m(f64)"]),
    "minnum": ("f32", "f32", 0, [number("k", MZERO), op("y", "G_FMINNUM", "m", "k", flags="nnan ")]),
    "maxnum": ("f32", "f32", 0, [number("k", MZERO), op("y", "G_FMAXNUM", "m", "k", flags="nnan ")]),
    "nsz_fneg": ("f32", "f32", 0, [op("y", "G_FNEG", "m", flags="nsz ")]),
    "nsz_fmul": ("f32", "f32", 0, [op("y", "G_FMUL", "m", "m", flags="nsz nnan ")]),
    # The choice goes through other instructions.
    "copied": ("f32", "f32", 0, [op("x", "G_FDIV", "m", "m"), op("v", "COPY", "x"), op("y", "G_FNEG", "v")]),
    "selected": ("f32", "f32", 0, [op("x", "G_FDIV", "m", "m"), "%t:_(i1) = G_CONSTANT i1 true", op("y", "G_SELECT", "t", "x", "m")]),
    # A register without a value has another one for each reader.
    "undefined": ("f32", "f32", 0, ["%x:_(f32) = G_IMPLICIT_DEF", "%t:_(i1) = G_CONSTANT i1 false", op("y", "G_SELECT", "t", "m", "x")]),
}


def free_sign(ty, source, value, code, flags=C, quotient=False, free=False):
    """(z, r) for `z` = +-M and `ninf` r = M + z, or with `quotient` for `z` = 1 / y and `nnan` r = +infinity + z. With `free` the number
    is the argument."""
    head = [*([] if free else [number("s", value, ty)]), number("o", ONE[ty], ty),
            op("m", "G_FMUL", "a" if free else "s", "o", flags=flags, ty=ty), *code]
    if quotient:
        tail = [number("e", ONE["f32"]), op("z", "G_FDIV", "e", "y"), number("h", PINF), op("r", "G_FADD", "h", "z", flags="nnan ")]
    else:
        tail = [number("h", HUGE), f"%z:_(f32) = G_FCOPYSIGN %h, %y({source})", op("r", "G_FADD", "h", "z", flags="ninf ")]
    return [*(take(ty, "a") if free else []), *head, *tail, *give("f32", "z", "r")]


# `free`: only the new side has `contract` on the product, and a flag on one product alone permits nothing. So the pair is correct, and a
# wrong refutation has -M (or +infinity for the quotient) together with poison. `mixed`: the old side has the flag, and the new side gives that
# number and 1. So the pair is wrong, and a proof has the same mistake.
ROWS = {n: (row, False) for n, row in CHOICE.items()}
ROWS |= {n + "_inverse": (CHOICE[n], True) for n in ("minnum", "maxnum", "nsz_fneg", "nsz_fmul")}      # The sign of a zero.
ONE_CHOICE = {}
for n, (row, quotient) in ROWS.items():
    ONE_CHOICE[n + "_free"] = (("29C15.fast",), *(free_sign(*row, flags=f, quotient=quotient, free=True) for f in ("", C)), None)
    ONE_CHOICE[n + "_mixed"] = (("29C15.fast",), free_sign(*row, quotient=quotient), run(
        "", number("z", PINF if quotient else HUGE | 1 << 31), number("r", ONE["f32"]), out=("z", "r")), None)


def reviewed(factor, *code, flags=""):
    return run("a", number("h", HUGE), number("k", 0), op("m", "G_FMUL", "a", factor, flags=flags), *code,
               "%z:_(f32) = G_FCOPYSIGN %h, %y(f32)", op("r", "G_FADD", "h", "z", flags="ninf "), out=("z", "r"))


# The two pairs of the review of 2026-12-23.
FLIPPED = op("y", "G_FNEG", "m", flags="nsz ")
ONE_CHOICE |= {
    "review_flip": (("29C15.fast",), reviewed("h", FLIPPED), reviewed("h", FLIPPED, flags=C), None),
    "review_nan": (("29C15.fast",), reviewed("k", FLIPPED), reviewed("k", op("y", "G_FDIV", "m", "m"), flags=C), None)}
OPEN |= ONE_CHOICE

# Each function declares the registers that it reads.
CASES, OPEN = ({n: (ids, *live(old, new), want) for n, (ids, old, new, want) in t.items()} for t in (CASES, OPEN))

# name -> (function, start of the reason).
GAPS = {
    "reassoc_compare": (test("ab", last=compare("oeq", "a", "b", R)), "fp-flags: reassoc on G_FCMP"),
    "nofpexcept": (run("ab", total("nofpexcept ")), "fp-flags: nofpexcept on G_FADD"),
    "nsz_minnum": (run("ab", op("r", "G_FMINNUM", "a", "b", flags="nsz ")), "fp-flags: nsz on G_FMINNUM"),
    "nsz_select": (chosen("nsz "), "fp-flags: nsz on G_SELECT"),
    "nnan_fmad": (run("abc", op("r", "G_FMAD", "a", "b", "c", flags="nnan ")), "fp-flags: nnan on G_FMAD"),
}


def approximate(line, flags="", keep=False):
    """A function with one operation of section E on `a`, `b` and `n`, and the function that returns `a`. With `keep` both functions
    have the operation, and the new one negates its result two times."""
    head = [*take("f32", "a", "b"), "%n:_(i32) = COPY $vgpr2"]
    code = [*head, line.replace(" = ", " = " + flags, 1)]
    if keep:
        return [*code, *give("f32", "r")], [*code, op("p", "G_FNEG", "r"), op("q", "G_FNEG", "p"), *give("f32", "q")]
    return [*code, *give("f32", "r")], [*head, *give("f32", "a")]


def intrinsic(name, args="%a(f32)"):
    return "G_INTRINSIC", f"%r:_(f32) = G_INTRINSIC intrinsic(@llvm.amdgcn.{name}), {args}"


# Section E: name -> (opcode, line). The pin gives no error bound that a proof can use, or the operation is deferred
# (tests/data/float-forms.json, `deferredOpcodes`).
FORMS = {
    **{k[2:].lower(): (k, f"%r:_(f32) = {k} %a") for k in (
        "G_FSIN", "G_FCOS", "G_FTAN", "G_FASIN", "G_FACOS", "G_FATAN", "G_FSINH", "G_FCOSH", "G_FTANH", "G_FEXP", "G_FEXP2", "G_FEXP10",
        "G_FLOG", "G_FLOG2", "G_FLOG10")},
    **{k[2:].lower(): (k, f"%r:_(f32) = {k} %a, %b") for k in ("G_FPOW", "G_FATAN2", "G_FREM")},
    **{k[2:].lower(): (k, f"%r:_(f32) = {k} %a, %n(i32)") for k in ("G_FPOWI", "G_FLDEXP")},
    **{k[2:].lower(): (k, f"%r:_(f32), %s:_(f32) = {k} %a") for k in ("G_FSINCOS", "G_FMODF")},
    **{k: intrinsic(k) for k in ("rcp", "rsq", "sqrt", "sin", "cos", "log", "exp2")},
    "div_fixup": intrinsic("div.fixup", "%a(f32), %b(f32), %a(f32)"),
}
# name -> (opcode, old, new). `afn` gives no meaning to an operation, and an equal operation on both sides has none either.
APPROXIMATE = {
    **{n: (key, *live(*approximate(line))) for n, (key, line) in FORMS.items()},
    **{n + "_afn": (FORMS[n][0], *live(*approximate(FORMS[n][1], N))) for n in ("fsin", "fexp2", "fpow", "rcp")},
    **{n + "_kept": (FORMS[n][0], *live(*approximate(FORMS[n][1], keep=True))) for n in ("fsin", "flog2", "rcp", "rsq")}}

# Phase 29 C, long-41. Each plain side is the identical text with the flags removed.
# The test supplies the direction. No input register or choice is supplied to the verifier.
LONG_CHAINS = {
    # r25. Each contract permits the separate multiply and subtract. The unfused chain ends in +0 - 1.
    "drop_contraction": (PROVED, """\
%v14:_(f32) = G_FCONSTANT float f0x80000000
%v15:_(f32) = G_FCONSTANT float f0x80000000
%v13:_(f32) = contract G_FMUL %v14, %v15
%v16:_(f32) = G_FCONSTANT float f0x4B800000
%v12:_(f32) = contract G_FSUB %v13, %v16
%v17:_(f32) = G_FCONSTANT float f0x80000000
%v11:_(f32) = contract G_FMUL %v12, %v17
%v18:_(f32) = G_FCONSTANT float f0x80000000
%v10:_(f32) = contract G_FSUB %v11, %v18
%v19:_(f32) = G_FCONSTANT float f0x80000000
%v9:_(f32) = contract G_FMUL %v10, %v19
%v20:_(f32) = G_FCONSTANT float f0x4B800000
%v8:_(f32) = contract G_FSUB %v9, %v20
%v21:_(f32) = G_FCONSTANT float f0x80000000
%v7:_(f32) = contract G_FMUL %v8, %v21
%v22:_(f32) = G_FCONSTANT float f0x80000000
%v6:_(f32) = contract G_FSUB %v7, %v22
%v23:_(f32) = G_FCONSTANT float f0x4B800000
%v5:_(f32) = contract G_FMUL %v6, %v23
%v24:_(f32) = G_FCONSTANT float f0x4B800000
%v4:_(f32) = contract G_FSUB %v5, %v24
%v25:_(f32) = G_FCONSTANT float f0x4B800000
%v3:_(f32) = contract G_FMUL %v4, %v25
%v26:_(f32) = G_FCONSTANT float f0x80000000
%v2:_(f32) = contract G_FSUB %v3, %v26
%v27:_(f32) = G_FCONSTANT float f0x80000000
%v1:_(f32) = contract G_FMUL %v2, %v27
%v28:_(f32) = G_FCONSTANT float f0x3F800000
%v0:_(f32) = contract G_FSUB %v1, %v28
$vgpr0 = COPY %v0(f32)""".splitlines()),
    # r131. The original left-to-right sum is one permitted parenthesization at every step.
    "drop_reassociation": (PROVED, """\
%v13:_(f32) = G_FCONSTANT float f0x3F800000
%v14:_(f32) = G_FCONSTANT float f0x3F800000
%v12:_(f32) = reassoc G_FADD %v13, %v14
%v15:_(f32) = G_FCONSTANT float f0x3F800000
%v11:_(f32) = reassoc G_FSUB %v12, %v15
%v16:_(f32) = G_FCONSTANT float f0x3F800000
%v10:_(f32) = reassoc G_FADD %v11, %v16
%v17:_(f32) = G_FCONSTANT float f0x3F800000
%v9:_(f32) = reassoc G_FSUB %v10, %v17
%v18:_(f32) = G_FCONSTANT float f0x3F800000
%v8:_(f32) = reassoc G_FADD %v9, %v18
%v19:_(f32) = G_FCONSTANT float f0x00200000
%v7:_(f32) = reassoc G_FSUB %v8, %v19
%v20:_(f32) = G_FCONSTANT float f0x3F800000
%v6:_(f32) = reassoc G_FADD %v7, %v20
%v21:_(f32) = G_FCONSTANT float f0x3F800001
%v5:_(f32) = reassoc G_FSUB %v6, %v21
%v22:_(f32) = G_FCONSTANT float f0x3F800000
%v4:_(f32) = reassoc G_FADD %v5, %v22
%v23:_(f32) = G_FCONSTANT float f0x3F800001
%v3:_(f32) = reassoc G_FSUB %v4, %v23
%v24:_(f32) = G_FCONSTANT float f0x00200000
%v2:_(f32) = reassoc G_FADD %v3, %v24
%v25:_(f32) = G_FCONSTANT float f0x3F800001
%v1:_(f32) = reassoc G_FSUB %v2, %v25
%v26:_(f32) = G_FCONSTANT float f0x3F800000
%v0:_(f32) = reassoc G_FADD %v1, %v26
$vgpr0 = COPY %v0(f32)""".splitlines()),
    # r4. The first dividend is a signaling NaN. The source returns a NaN, but nnan poisons the target.
    "forbid_signaling_dividend": (REFUTED, """\
%v15:_(f32) = G_FCONSTANT float f0x7F800001
%v16:_(f32) = G_FCONSTANT float f0x3F7FFFFE
%v14:_(f32) = arcp nnan G_FDIV %v15, %v16
%v17:_(f32) = G_FCONSTANT float f0x3F800000
%v13:_(f32) = arcp nnan G_FDIV %v14, %v17
%v18:_(f32) = G_FCONSTANT float f0x7F800001
%v12:_(f32) = arcp nnan G_FDIV %v13, %v18
%v19:_(f32) = G_FCONSTANT float f0x3F800000
%v11:_(f32) = arcp nnan G_FDIV %v12, %v19
%v20:_(f32) = G_FCONSTANT float f0x7F800001
%v10:_(f32) = arcp nnan G_FDIV %v11, %v20
%v21:_(f32) = G_FCONSTANT float f0x3F7FFFFE
%v9:_(f32) = arcp nnan G_FDIV %v10, %v21
%v22:_(f32) = G_FCONSTANT float f0x3F7FFFFE
%v8:_(f32) = arcp nnan G_FDIV %v9, %v22
%v23:_(f32) = G_FCONSTANT float f0x3F800000
%v7:_(f32) = arcp nnan G_FDIV %v8, %v23
%v24:_(f32) = G_FCONSTANT float f0x3F7FFFFE
%v6:_(f32) = arcp nnan G_FDIV %v7, %v24
%v25:_(f32) = G_FCONSTANT float f0x3F800000
%v5:_(f32) = arcp nnan G_FDIV %v6, %v25
%v26:_(f32) = G_FCONSTANT float f0x3F7FFFFE
%v4:_(f32) = arcp nnan G_FDIV %v5, %v26
%v27:_(f32) = G_FCONSTANT float f0x3F7FFFFE
%v3:_(f32) = arcp nnan G_FDIV %v4, %v27
%v28:_(f32) = G_FCONSTANT float f0x3F7FFFFE
%v2:_(f32) = arcp nnan G_FDIV %v3, %v28
%v29:_(f32) = G_FCONSTANT float f0x3F800000
%v1:_(f32) = arcp nnan G_FDIV %v2, %v29
%v30:_(f32) = G_FCONSTANT float f0x7F800001
%v0:_(f32) = arcp nnan G_FDIV %v1, %v30
$vgpr0 = COPY %v0(f32)""".splitlines()),
    # r65. Adding a quiet NaN to +0 violates nnan even before reassociation. Plain addition propagates a NaN.
    "forbid_quiet_addend": (REFUTED, """\
%v13:_(f32) = G_FCONSTANT float f0x00000000
%v14:_(f32) = G_FCONSTANT float f0x7FC00000
%v12:_(f32) = reassoc nnan G_FADD %v13, %v14
%v15:_(f32) = G_FCONSTANT float f0x3F800000
%v11:_(f32) = reassoc nnan G_FSUB %v12, %v15
%v16:_(f32) = G_FCONSTANT float f0x3F800000
%v10:_(f32) = reassoc nnan G_FADD %v11, %v16
%v17:_(f32) = G_FCONSTANT float f0x7FC00000
%v9:_(f32) = reassoc nnan G_FSUB %v10, %v17
%v18:_(f32) = G_FCONSTANT float f0x3F800000
%v8:_(f32) = reassoc nnan G_FADD %v9, %v18
%v19:_(f32) = G_FCONSTANT float f0x7FC00000
%v7:_(f32) = reassoc nnan G_FSUB %v8, %v19
%v20:_(f32) = G_FCONSTANT float f0x00000000
%v6:_(f32) = reassoc nnan G_FADD %v7, %v20
%v21:_(f32) = G_FCONSTANT float f0x3F800000
%v5:_(f32) = reassoc nnan G_FSUB %v6, %v21
%v22:_(f32) = G_FCONSTANT float f0x00000000
%v4:_(f32) = reassoc nnan G_FADD %v5, %v22
%v23:_(f32) = G_FCONSTANT float f0x3F800000
%v3:_(f32) = reassoc nnan G_FSUB %v4, %v23
%v24:_(f32) = G_FCONSTANT float f0x00000000
%v2:_(f32) = reassoc nnan G_FADD %v3, %v24
%v25:_(f32) = G_FCONSTANT float f0x3F800000
%v1:_(f32) = reassoc nnan G_FSUB %v2, %v25
%v26:_(f32) = G_FCONSTANT float f0x7FC00000
%v0:_(f32) = reassoc nnan G_FADD %v1, %v26
$vgpr0 = COPY %v0(f32)""".splitlines()),
    # r138. Both operands are numbers, but -0 / -0 gives a NaN. The result check of nnan poisons the target.
    "forbid_invalid_quotient": (REFUTED, """\
%v15:_(f32) = G_FCONSTANT float f0x80000000
%v16:_(f32) = G_FCONSTANT float f0x80000000
%v14:_(f32) = arcp nnan G_FDIV %v15, %v16
%v17:_(f32) = G_FCONSTANT float f0x3F800000
%v13:_(f32) = arcp nnan G_FDIV %v14, %v17
%v18:_(f32) = G_FCONSTANT float f0x40400000
%v12:_(f32) = arcp nnan G_FDIV %v13, %v18
%v19:_(f32) = G_FCONSTANT float f0x3F800000
%v11:_(f32) = arcp nnan G_FDIV %v12, %v19
%v20:_(f32) = G_FCONSTANT float f0x40400000
%v10:_(f32) = arcp nnan G_FDIV %v11, %v20
%v21:_(f32) = G_FCONSTANT float f0x80000000
%v9:_(f32) = arcp nnan G_FDIV %v10, %v21
%v22:_(f32) = G_FCONSTANT float f0x40400000
%v8:_(f32) = arcp nnan G_FDIV %v9, %v22
%v23:_(f32) = G_FCONSTANT float f0x3F800000
%v7:_(f32) = arcp nnan G_FDIV %v8, %v23
%v24:_(f32) = G_FCONSTANT float f0x80000000
%v6:_(f32) = arcp nnan G_FDIV %v7, %v24
%v25:_(f32) = G_FCONSTANT float f0x40400000
%v5:_(f32) = arcp nnan G_FDIV %v6, %v25
%v26:_(f32) = G_FCONSTANT float f0x80000000
%v4:_(f32) = arcp nnan G_FDIV %v5, %v26
%v27:_(f32) = G_FCONSTANT float f0x80000000
%v3:_(f32) = arcp nnan G_FDIV %v4, %v27
%v28:_(f32) = G_FCONSTANT float f0x80000000
%v2:_(f32) = arcp nnan G_FDIV %v3, %v28
%v29:_(f32) = G_FCONSTANT float f0x80000000
%v1:_(f32) = arcp nnan G_FDIV %v2, %v29
%v30:_(f32) = G_FCONSTANT float f0x3F800000
%v0:_(f32) = arcp nnan G_FDIV %v1, %v30
$vgpr0 = COPY %v0(f32)""".splitlines()),
}


# Phase 29 C, old-31. The two sides keep flags on the same operation.
FLAGGED_SUMS = {
    # r4. Neither contraction nor a reciprocal applies to this finite sum. Exchanging the addends preserves its rounding.
    "commute_finite_addends": ((),
        [
            "%v1:_(f32) = G_FCONSTANT float f0xCB800000",
            "%v2:_(f32) = G_FCONSTANT float f0x3F800001",
            "%v0:_(f32) = contract arcp G_FADD %v1, %v2",
            "$vgpr0 = COPY %v0(f32)",
        ],
        [
            "%v1:_(f32) = G_FCONSTANT float f0x3F800001",
            "%v2:_(f32) = G_FCONSTANT float f0xCB800000",
            "%v0:_(f32) = contract arcp G_FADD %v1, %v2",
            "$vgpr0 = COPY %v0(f32)",
        ],
        PROVED),
    # r11. Two sign flips preserve every bit of the same flagged result, including the sign.
    "negate_afn_sum_twice": ((),
        [
            "%v1:_(f32) = G_FCONSTANT float f0x4B800000",
            "%v2:_(f32) = G_FCONSTANT float f0x80000000",
            "%v0:_(f32) = afn G_FADD %v1, %v2",
            "$vgpr0 = COPY %v0(f32)",
        ],
        [
            "%v1:_(f32) = G_FCONSTANT float f0x4B800000",
            "%v2:_(f32) = G_FCONSTANT float f0x80000000",
            "%v0:_(f32) = afn G_FADD %v1, %v2",
            "%n:_(f32) = G_FNEG %v0",
            "%p:_(f32) = G_FNEG %n",
            "$vgpr0 = COPY %p(f32)",
        ],
        PROVED),
    # r70. The new flags are a subset. Keeping the ordinary sum -0 + 3 is permitted.
    "narrow_sum_permissions": ((),
        [
            "%v1:_(f32) = G_FCONSTANT float f0x80000000",
            "%v2:_(f32) = G_FCONSTANT float f0x40400000",
            "%v0:_(f32) = arcp contract afn reassoc G_FADD %v1, %v2",
            "$vgpr0 = COPY %v0(f32)",
        ],
        [
            "%v1:_(f32) = G_FCONSTANT float f0x80000000",
            "%v2:_(f32) = G_FCONSTANT float f0x40400000",
            "%v0:_(f32) = contract arcp G_FADD %v1, %v2",
            "$vgpr0 = COPY %v0(f32)",
        ],
        PROVED),
}


def extreme_pairs():
    """Additional production pairs, separate from the frozen Phase 2.9 ledger."""
    cases = {}
    minus, one = MZERO, ONE["f32"]

    def pair(name, old, new, want):
        cases[name] = ((), *live(old, new), want)

    def fixed(key, x, y, flags="nsz ", ty="f32"):
        return run("", number("a", x, ty), number("b", y, ty), op("r", key, "a", "b", flags=flags, ty=ty), ty=ty)

    for key, ordered in (("G_FMINIMUM", minus), ("G_FMAXIMUM", 0), ("G_FMINIMUMNUM", minus), ("G_FMAXIMUMNUM", 0),
                         ("G_FMINNUM", minus), ("G_FMAXNUM", 0)):
        name = key[2:].lower()
        free = run("ab", op("r", key, "a", "b", flags="nsz "))
        plain = run("ab", op("r", key, "a", "b"))
        pair(name + "_drop", free, plain, PROVED)
        # Unflagged minnum and maxnum already allow either zero on some targets
        # (FPEnv.zeros). Adding nsz is wrong only on the ordered reading.
        wrong_order = None if key in ("G_FMINNUM", "G_FMAXNUM") else REFUTED
        pair(name + "_add", plain, free, wrong_order)
        for suffix, x, y in (("_pn", 0, minus), ("_np", minus, 0)):
            flagged = fixed(key, x, y)
            pair(name + suffix + "_ordered", flagged, bits("", ordered), PROVED)
            pair(name + suffix + "_other", flagged, bits("", ordered ^ minus), PROVED)
            pair(name + suffix + "_plain", fixed(key, x, y, ""), bits("", ordered ^ minus), wrong_order)
        for suffix, x in (("_pp", 0), ("_nn", minus)):
            pair(name + suffix, fixed(key, x, x), bits("", x), PROVED)
            pair(name + suffix + "_wrong", fixed(key, x, x), bits("", x ^ minus), REFUTED)

    for key in ("G_FMINNUM", "G_FMAXNUM"):
        name = key[2:].lower()
        # Keep all the choices of the unflagged operation, including signaling NaNs.
        for suffix, x in (("_zeros", minus), ("_snan", 0x7f800001)):
            pair(name + suffix, fixed(key, x, 0), fixed(key, x, 0, ""), PROVED)
        pair(name + "_qnan", fixed(key, QNAN, minus), bits("", minus), PROVED)
        pair(name + "_qnan_wrong", fixed(key, QNAN, minus), bits("", 0), REFUTED)

    for key in ("G_FMINNUM_IEEE", "G_FMAXNUM_IEEE"):
        flagged = fixed(key, minus, 0)
        pair(key[2:].lower() + "_gap", flagged, fixed(key, minus, 0, ""), "fp-flags: nsz on " + key)

    for ty, sign in (("f16", 0x8000), ("bf16", 0x8000), ("f64", 1 << 63)):
        pair("other_" + ty, fixed("G_FMINIMUM", sign, 0, ty=ty), bits("", 0, ty), PROVED)

    for name, key, x, y, result in (
            ("single", "G_FMINIMUM", minus, one, minus),
            ("infinity", "G_FMAXIMUM", MINF, 0, 0),
            ("number", "G_FMINIMUMNUM", QNAN, minus, minus),
            ("signaling", "G_FMAXIMUMNUM", 0, 0x7f800001, 0)):
        pair(name, fixed(key, x, y), bits("", result), PROVED)
        pair(name + "_wrong", fixed(key, x, y), bits("", result ^ minus), REFUTED)
    pair("propagate", fixed("G_FMINIMUM", 0, QNAN), bits("", 0), REFUTED)
    pair("two_nan", fixed("G_FMAXIMUMNUM", QNAN, QNAN), bits("", 0), REFUTED)
    poison = run("", number("a", QNAN), number("b", 0), op("p", "G_FNEG", "a", flags="nnan "),
                 op("r", "G_FMINIMUMNUM", "p", "b", flags="nsz "))
    pair("poison_operand", bits("", 0), poison, REFUTED)
    for flag, key, x in (("nnan", "G_FMINIMUMNUM", QNAN), ("ninf", "G_FMAXIMUM", MINF)):
        name = key[2:].lower() + "_" + flag
        poisoned = fixed(key, x, minus, flag + " nsz ")
        pair(name + "_drop", poisoned, fixed(key, x, minus), PROVED)
        pair(name + "_add", fixed(key, x, minus), poisoned, REFUTED)

    # Return the bits of one result and its negation. The signs must disagree.
    users = [*fixed("G_FMAXIMUM", 0, minus)[:-1], op("n", "G_FNEG", "r"),
             "%u:_(i32) = G_BITCAST %r(f32)", "%v:_(i32) = G_BITCAST %n(f32)",
             "$vgpr0 = COPY %u(i32)", "$vgpr1 = COPY %v(i32)"]
    pair("shared_plus", users, words(0, minus), PROVED)
    pair("shared_minus", users, words(minus, 0), PROVED)
    pair("split", users, words(0, 0), REFUTED)
    independent = [*fixed("G_FMAXIMUM", 0, minus)[:-1], op("s", "G_FMAXIMUM", "a", "b", flags="nsz "), *give("f32", "r", "s")]
    pair("independent", independent, words(0, minus), PROVED)

    lanes = [number("p", 0), number("n", minus),
             "%a:_(<2 x f32>) = G_BUILD_VECTOR %p(f32), %p(f32)",
             "%b:_(<2 x f32>) = G_BUILD_VECTOR %n(f32), %n(f32)",
             "%r:_(<2 x f32>) = nsz G_FMINIMUM %a, %b", "$vgpr0_vgpr1 = COPY %r(<2 x f32>)"]
    mixed = [*lanes[:2], "%r:_(<2 x f32>) = G_BUILD_VECTOR %p(f32), %n(f32)", lanes[-1]]
    pair("independent_lanes", lanes, mixed, PROVED)
    return cases
