"""Check the exact intrinsics of AMDGPU that have steps in generic opcodes: fract, fmul.legacy, div.scale, div.fmas,
div.fixup, workitem.id and wavefrontsize."""
import json
from pathlib import Path
import re
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence, reverse = Path("amdgpu-intrinsic-evidence"), Path("amdgpu-intrinsic-reverse-evidence")
PROVED, REFUTED = "PROVED", "REFUTED"
SINGLE = ["%x:_(f32) = COPY $vgpr0", "%y:_(f32) = COPY $vgpr1", "%z:_(f32) = COPY $vgpr2"]
DOUBLE = ["%x:_(f64) = COPY $vgpr0_vgpr1", "%y:_(f64) = COPY $vgpr2_vgpr3", "%z:_(f64) = COPY $vgpr4_vgpr5"]
SCALE = "G_INTRINSIC intrinsic(@llvm.amdgcn.div.scale)"


def intrinsic(name, *args, flags="", ty="f32", result="%r"):
    return f"{result}:_({ty}) = {flags}G_INTRINSIC intrinsic(@llvm.amdgcn.{name}), " + ", ".join(args)


def number(name, value, ty="f32"):
    return f"%{name}:_({ty}) = G_FCONSTANT {'float' if ty == 'f32' else 'double'} {value}"


def fract():
    for entry, ty, limit in ((SINGLE, "f32", "0x3FEFFFFFE0000000"), (DOUBLE, "f64", "0x3FEFFFFFFFFFFFFF")):
        x, real = entry[:1], intrinsic("fract", "%x", ty=ty)
        rest = [*x, f"%f:_({ty}) = G_FFLOOR %x", f"%d:_({ty}) = G_FSUB %x, %f"]
        steps = [*rest, number("k", limit, ty), f"%c:_(i1) = G_FCMP floatpred(ogt), %d, %k", f"%r:_({ty}) = G_SELECT %c, %k, %d"]
        yield f"fract_steps_{ty}", steps, [*x, real], PROVED, ty
        # The difference rounds to 1 for a small negative number.
        yield f"fract_limit_{ty}", [*x, real], [*rest[:-1], f"%r:_({ty}) = G_FSUB %x, %f"], REFUTED, ty
        infinite = [*x, intrinsic("fract", "%x", ty=ty, result="%q"), number("o", "0.0", ty), f"%c:_(i1) = G_IS_FPCLASS %x({ty}), 516",
                    f"%r:_({ty}) = G_SELECT %c, %o, %q"]
        yield f"fract_infinity_{ty}", infinite, [*x, real], REFUTED, ty
        negative = [*x, intrinsic("fract", "%x", ty=ty, result="%q"), number("o", "-0.0", ty), f"%c:_(i1) = G_FCMP floatpred(oeq), %x({ty}), %o",
                    f"%r:_({ty}) = G_SELECT %c, %o, %q"]
        yield f"fract_zero_{ty}", negative, [*x, real], REFUTED, ty
    yield "fract_sign", [SINGLE[0], intrinsic("fract", "%x")], [SINGLE[0], "%n:_(f32) = G_FNEG %x", intrinsic("fract", "%n")], REFUTED, "f32"


def legacy():
    entry, real = SINGLE[:2], intrinsic("fmul.legacy", "%x", "%y")
    zero = [*entry, number("o", "0.0"), "%a:_(i1) = G_FCMP floatpred(oeq), %x, %o", "%b:_(i1) = G_FCMP floatpred(oeq), %y, %o",
            "%c:_(i1) = G_OR %a, %b", "%m:_(f32) = G_FMUL %x, %y", "%r:_(f32) = G_SELECT %c, %o, %m"]
    yield "legacy_steps", zero, [*entry, real], PROVED, "f32"
    yield "legacy_first", [line.replace("%a, %b", "%a, %a") for line in zero], [*entry, real], REFUTED, "f32"
    yield "legacy_second", [line.replace("%a, %b", "%b, %b") for line in zero], [*entry, real], REFUTED, "f32"
    # The product of a zero and an infinity is a NaN, and that of 0 and -1 is -0.
    yield "legacy_product", [*entry, "%r:_(f32) = G_FMUL %x, %y"], [*entry, real], REFUTED, "f32"


def constant(name, value, ty):
    return f"%{name}:_({ty}) = G_CONSTANT {ty} {value}"


def literal(name, bits, ty):
    width = 32 if ty == "f32" else 64
    return [constant(f"{name}w", bits - (1 << width) if bits >> width - 1 else bits, f"i{width}"), f"%{name}:_({ty}) = G_BITCAST %{name}w"]


def power(exponent, ty):
    return 127 + exponent << 23 if ty == "f32" else 1023 + exponent << 52


def flag_rows(ty):
    """The condition bit of div.scale for operands where the AMD manuals and rocjitsu agree: numerator, denominator, bit."""
    far, infinity = (96, power(128, ty)) if ty == "f32" else (768, power(1024, ty))
    yield "far", power(far, ty), power(0, ty), 1
    yield "not_far", power(far - 1, ty), power(0, ty), 0
    yield "near", power(-far, ty), power(0, ty), 1
    yield "not_near", power(1 - far, ty), power(0, ty), 0
    yield "numerator_infinity", infinity, power(0, ty), 1
    yield "numerator_nan", infinity | 1, power(0, ty), 1


def disputed():
    """The AMD manuals and rocjitsu give different values, and there is no evidence of the hardware: the condition bit of div.scale
    for a zero operand, or for a denominator that is an infinity or a NaN; and div.fixup for a NaN as the quotient of two
    numbers. No verdict depends on such a value. An equal call on both sides keeps its value."""
    for entry, ty in ((SINGLE, "f32"), (DOUBLE, "f64")):
        width = 32 if ty == "f32" else 64
        sign, infinity, one = 1 << width - 1, power(128 if ty == "f32" else 1024, ty), power(0, ty)
        nan = infinity | 1 << (22 if ty == "f32" else 51)
        zext = "%r:_(i32) = G_ZEXT %c(i1)"
        for name, x, y in (("first", 0, one), ("first_minus", sign, one), ("second", one, 0), ("second_minus", one, sign), ("both", 0, 0),
                           ("zero_infinity", 0, infinity), ("infinity", one, infinity), ("infinity_minus", one, sign | infinity),
                           ("nan", one, nan), ("two_nans", nan, nan), ("subnormal_zero", 1, 0)):
            operands = [*literal("x", x, ty), *literal("y", y, ty)]
            for k in (0, 1):
                for bit in (0, 1):
                    yield f"bit_{name}_{k}_{bit}_{ty}", [*operands, scale("q", "c", k, ty), zext], [constant("r", bit, "i32")], "UNKNOWN", "i32"
        # Each operand of the function can be a zero.
        two = entry[:2]
        for name, operands in (("free", two), ("free_numerator", [two[0], *literal("y", one, ty)]),
                               ("free_denominator", [*literal("x", one, ty), two[1]])):
            call = [*operands, scale("q", "c", 1, ty), zext]
            for bit in (0, 1):
                yield f"bit_{name}_{bit}_{ty}", call, [*operands, constant("r", bit, "i32")], "UNKNOWN", "i32"
        call = [*two, scale("q", "c", 1, ty), zext]
        yield f"bit_steps_{ty}", [*two, *scale_steps(ty, 1, "flag")], call, "UNKNOWN", "i32"
        yield f"bit_operand_{ty}", call, [line.replace("%y(" + ty + "), 1", "%y(" + ty + "), 0") for line in call], "UNKNOWN", "i32"
        # The call is equal, and the code after it changes in a valid way. The tier compares the operands as registers.
        after = ["%b:_(i32) = G_ZEXT %c(i1)", constant("m", 1, "i32"), "%r:_(i32) = G_AND %b, %m"]
        yield f"bit_kept_{ty}", call, [*call[:-1], *after], PROVED, "i32"
        yield f"bit_kept_wrong_{ty}", call, [*call[:-1], *after[:2], "%r:_(i32) = G_XOR %b, %m"], "UNKNOWN", "i32"
        fixup = intrinsic("div.fixup", "%x", "%y", "%z", ty=ty)
        numbers = [*literal("y", power(1, ty), ty), *literal("z", one, ty)]
        for name, x in (("quiet", nan), ("quiet_minus", sign | nan), ("signaling", infinity | 1)):
            for answer, bits in (("infinity", infinity), ("nan", nan), ("zero", 0)):
                yield (f"quotient_{name}_{answer}_{ty}", [*literal("x", x, ty), *numbers, fixup], literal("r", bits, ty), "UNKNOWN", ty)
        # The two operands can be numbers, and the quotient can be a NaN.
        yield f"quotient_operands_{ty}", [*literal("x", nan, ty), *entry[1:], fixup], [*entry[1:], *literal("r", infinity, ty)], "UNKNOWN", ty
        yield f"quotient_steps_{ty}", [*entry, *fixup_steps(ty)], [*entry, fixup], "UNKNOWN", ty
        yield f"quotient_overflow_{ty}", [*entry, *fixup_steps(ty, overflow=False)], [*entry, fixup], "UNKNOWN", ty
        trip = [f"%b:_(i{width}) = G_BITCAST %v", f"%r:_({ty}) = G_BITCAST %b"]
        yield f"quotient_kept_{ty}", [*entry, fixup], [*entry, fixup.replace("%r:", "%v:"), *trip], PROVED, ty
        # A side that does not read the same inputs has no binding in the tier.
        yield f"quotient_no_input_{ty}", [*entry, fixup], literal("r", infinity, ty), "UNSUPPORTED", ty


def flags():
    """A flag is a promise about the operands and the result. The new side can have the same flags, and it cannot add one."""
    for name, args in (("fract", ("%x",)), ("fmul.legacy", ("%x", "%y"))):
        entry, plain = SINGLE[:len(args)], intrinsic(name, *args)
        promised = intrinsic(name, *args, flags="nnan ninf nsz ")
        trip = ["%b:_(i32) = G_BITCAST %x", "%q:_(f32) = G_BITCAST %b", promised.replace("%x", "%q")]
        yield f"{name.replace('.', '_')}_flags_kept", [*entry, promised], [*entry, *trip], PROVED, "f32"
        yield f"{name.replace('.', '_')}_flags_added", [*entry, plain], [*entry, promised], REFUTED, "f32"


def scale(result, flag, numerator, ty):
    return f"%{result}:_({ty}), %{flag}:_(i1) = {SCALE}, %x({ty}), %y({ty}), {numerator}"


def fmas(condition, ty):
    return [f"%c:_(i1) = G_CONSTANT i1 {condition}", intrinsic("div.fmas", "%x", "%y", "%z", "%c", ty=ty)]


class Steps:
    """Instructions on values of one format. Each method adds one instruction and gives the name of its result."""
    def __init__(self, ty):
        self.ty, self.width, self.lines = ty, 32 if ty == "f32" else 64, []
        self.word, self.fraction = f"i{self.width}", 23 if ty == "f32" else 52
        self.top = (1 << (self.width - 1 - self.fraction)) - 1
        self.bias = self.top >> 1

    def add(self, text, kind=None, name=None):
        name = name or f"%v{len(self.lines)}"
        self.lines.append(f"{name}:_({kind or self.word}) = {text}")
        return name

    def literal(self, value):
        return self.add(f"G_CONSTANT {self.word} {value - (1 << self.width) if value >> (self.width - 1) > 0 else value}")

    def power(self, exponent):
        return self.add(f"G_BITCAST {self.literal(self.bias + exponent << self.fraction)}", self.ty)

    def compare(self, code, x, y):
        return self.add(f"G_ICMP intpred({code}), {x}({self.word}), {y}", "i1")

    def choose(self, test, x, y, kind=None, name=None):
        return self.add(f"G_SELECT {test}(i1), {x}, {y}", kind or self.ty, name)

    def either(self, x, y):
        return self.add(f"G_OR {x}, {y}", "i1")

    def exponent(self, bits):
        return self.add(f"G_AND {self.add(f'G_LSHR {bits}, {self.literal(self.fraction)}({self.word})')}, {self.literal(self.top)}")


def scale_steps(ty, numerator, result="%r", far=0, near=0, large=0, small=0, subnormal=True, default=True, below=True):
    """%x is the numerator and %y the denominator. A value other than the default one changes one branch."""
    s = Steps(ty)
    limit, k = (96, 64) if ty == "f32" else (768, 128)
    ne, de = (s.exponent(s.add(f"G_BITCAST {reg}({ty})")) for reg in ("%x", "%y"))
    delta = s.add(f"G_SUB {ne}, {de}")
    over, under = s.compare("sge", delta, s.literal(limit + far)), s.compare("sle", delta, s.literal(-limit + near))
    flag = s.either(over, under)
    if result == "flag":
        s.add(f"G_ZEXT {flag}(i1)", "i32", "%r")
        return s.lines
    one, up, down = s.power(0), s.power(k), s.power(-k)
    factor = s.choose(s.compare("ule", ne, s.literal(s.fraction + 1 + small)), up, one)
    factor = s.choose(under, up if numerator else one, factor) if below else factor
    factor = s.choose(s.compare("uge", de, s.literal(2 * s.bias - 1 + large)), s.choose(under, one, down) if numerator else down, factor)
    factor = s.choose(s.compare("eq", de, s.literal(0)), up, factor) if subnormal else factor
    factor = s.choose(over, one if numerator else up, factor)
    zero = s.add(f"G_BITCAST {s.literal(0)}", ty)
    both = [s.add(f"G_FCMP floatpred(oeq), {reg}({ty}), {zero}", "i1") for reg in ("%x", "%y")]
    missing = [s.add(f"G_FCMP floatpred(uno), {reg}({ty}), {reg}", "i1") for reg in ("%x", "%y")]
    if default == "constant":
        result = s.add(f"G_BITCAST {s.literal((3 << s.width - 2) | s.top << s.fraction | 1 << s.fraction - 1)}", ty)
    elif default:
        # A NaN for all operands. Its payload can be that of each operand.
        infinite = [s.add(f"G_BITCAST {s.literal(sign << s.width - 1 | s.top << s.fraction)}", ty) for sign in (0, 1)]
        result = s.add("G_FADD " + ", ".join(
            [s.choose(missing[0], "%x", infinite[0]), s.choose(missing[1], "%y", infinite[1])]), ty)
    else:
        result = zero
    product = s.add(f"G_FMUL {'%x' if numerator else '%y'}, {factor}", ty)
    s.choose(s.either(s.either(*both), missing[0 if numerator else 1]), result, product, name="%r")
    return s.lines


def invalid():
    """div.scale gives a NaN for a zero operand. LLVM does not fix its sign, and the payload can be zero or that of an operand."""
    for ty, top, fraction in (("f32", 0xFF, 23), ("f64", 0x7FF, 52)):
        width = 32 if ty == "f32" else 64
        word, two = f"i{width}", (SINGLE if ty == "f32" else DOUBLE)[:2]

        def value(name, bits):
            return [constant(f"{name}w", bits - (1 << width) if bits >> width - 1 else bits, word), f"%{name}:_({ty}) = G_BITCAST %{name}w"]

        def nan(payload=0, sign=0):
            return sign << width - 1 | top << fraction | 1 << fraction - 1 | payload

        one, infinity = top // 2 << fraction, top << fraction
        # The proof takes the positive NaN with a payload of zeros from the set. A right pair with another NaN has no proof.
        for name, x, y, k in (("first", 0, one, 1), ("second", one, 0, 0), ("both", 0, 0, 1), ("numerator", nan(5), one, 1),
                              ("denominator", one, nan(5), 0), ("zero_nan", 0, nan(5), 1), ("zero_infinity", 0, infinity, 0)):
            # The new side compares the bits with one NaN, and the old side has the answer that they are equal.
            pin = [*value("x", x), *value("y", y), scale("q", "c", k, ty), f"%b:_({word}) = G_BITCAST %q({ty})",
                   value("n", nan(0, 1))[0], f"%e:_(i1) = G_ICMP intpred(eq), %b({word}), %nw", "%r:_(i32) = G_ZEXT %e(i1)"]
            yield f"nan_{name}_bits_{ty}", [constant("r", 1, "i32")], pin, REFUTED, "i32"
            # An infinity is not a NaN.
            yield (f"nan_{name}_infinity_{ty}", [*value("x", x), *value("y", y), scale("r", "c", k, ty)], value("r", infinity),
                   REFUTED, ty)
            for sign in (0, 1):
                yield (f"nan_{name}_{sign}_{ty}", [*value("x", x), *value("y", y), scale("r", "c", k, ty)], value("r", nan(0, sign)),
                       "UNKNOWN" if sign else PROVED, ty)
        # The payload of a NaN operand, also if the instruction does not select this operand.
        yield f"nan_payload_{ty}", [*value("x", 0), *value("y", nan(5)), scale("r", "c", 1, ty)], value("r", nan(5)), "UNKNOWN", ty
        yield f"nan_other_{ty}", [*value("x", nan(3)), *value("y", nan(5)), scale("r", "c", 1, ty)], value("r", nan(5)), "UNKNOWN", ty
        # LLVM permits a payload that the target adds, and it does not name one.
        yield f"nan_added_{ty}", [*value("x", 0), *value("y", one), scale("r", "c", 1, ty)], value("r", nan(5)), "UNKNOWN", ty
        yield (f"nan_product_{ty}", [*value("x", 0), *value("y", one), scale("r", "c", 1, ty)],
               [*value("x", 0), *value("y", infinity), f"%r:_({ty}) = G_FMUL %x, %y"], "UNKNOWN", ty)
        zero = [*two, *value("o", 0), f"%t:_(i1) = G_FCMP floatpred(oeq), %x({ty}), %o"]
        chosen = [*zero, scale("q", "c", 1, ty), *value("n", nan()), f"%r:_({ty}) = G_SELECT %t(i1), %n, %q"]
        yield f"nan_input_{ty}", [*two, scale("r", "c", 1, ty)], chosen, "UNKNOWN", ty
        # A number is not a NaN.
        yield (f"nan_number_{ty}", [two[1], *value("x", 0), scale("r", "c", 1, ty)], [two[1], *value("r", 0)], REFUTED, ty)


def fixup_steps(ty, special=615, far=0, overflow=True):
    """%x is the quotient, %y the denominator and %z the numerator. The mask 615 is the set of the NaNs, infinities and zeros.
    A value other than the default one changes one branch."""
    s = Steps(ty)
    p, b, c = (s.add(f"G_BITCAST {reg}({ty})") for reg in ("%x", "%y", "%z"))
    exact = s.either(*(s.add(f"G_IS_FPCLASS {reg}({ty}), {special}", "i1") for reg in ("%y", "%z")))
    # A poison quotient gives poison for each operand.
    exact = s.either(exact, s.compare("ult", p, s.literal(0)))
    ratio = s.add("G_FDIV %z, %y", ty)
    sign = s.add(f"G_AND {s.add(f'G_XOR {b}, {c}')}, {s.literal(1 << s.width - 1)}")
    size = s.add(f"G_AND {p}, {s.literal((1 << s.width - 1) - 1)}")
    size = s.add(f"G_SMIN {size}, {s.literal(s.top << s.fraction)}") if overflow else size
    tiny = s.compare("slt", s.add(f"G_SUB {s.exponent(c)}, {s.exponent(b)}"), s.literal(far - s.bias - s.fraction))
    joined = s.add(f"G_OR {sign}, {s.choose(tiny, s.literal(0), size, s.word)}")
    s.choose(exact, ratio, s.add(f"G_BITCAST {joined}", ty), name="%r")
    return s.lines


def division():
    for entry, ty in ((SINGLE, "f32"), (DOUBLE, "f64")):
        two = entry[:2]
        # The immediate selects the operand that gets the factor.
        yield f"scale_operand_{ty}", [*two, scale("r", "c", 0, ty)], [*two, scale("r", "c", 1, ty)], REFUTED, ty
        yield f"fmas_plain_{ty}", [*entry, f"%r:_({ty}) = G_FMA %x, %y, %z"], [*entry, *fmas("false", ty)], PROVED, ty
        # The same call with a copy of an operand, for each condition.
        test, real = f"%t:_(i1) = G_FCMP floatpred(olt), %x({ty}), %y", intrinsic("div.fmas", "%x", "%y", "%z", "%t", ty=ty)
        bits = "i32" if ty == "f32" else "i64"
        trip = [f"%b:_({bits}) = G_BITCAST %x", f"%q:_({ty}) = G_BITCAST %b"]
        yield f"fmas_condition_{ty}", [*entry, test, real], [*entry, *trip, test, real.replace("%x", "%q")], PROVED, ty
        for k in (0, 1):
            real = [*two, scale("r", "c", k, ty)]
            yield f"scale_steps_{k}_{ty}", [*two, *scale_steps(ty, k)], real, PROVED, ty
            # Each row changes the branch for one class of operands.
            for name, change in (("far", {"far": 1}), ("near", {"near": -1}), ("large", {"large": 1}), ("small", {"small": -1}),
                                 ("subnormal", {"subnormal": False}), ("zero", {"default": False}), ("constant", {"default": "constant"}),
                                 ("below", {"below": False})):
                yield f"scale_{name}_{k}_{ty}", [*two, *scale_steps(ty, k, **change)], real, REFUTED, ty
        for name, x, y, want in flag_rows(ty):
            for k in (0, 1):
                call = [*literal("x", x, ty), *literal("y", y, ty), scale("q", "c", k, ty), "%r:_(i32) = G_ZEXT %c(i1)"]
                for bit in (0, 1):
                    yield f"flag_{name}_{k}_{bit}_{ty}", call, [constant("r", bit, "i32")], PROVED if bit == want else REFUTED, "i32"
        # The quotient is a number. The value for a NaN as the quotient is open.
        entry = [*literal("x", power(1, ty), ty), *entry[1:]]
        fixup = [*entry, intrinsic("div.fixup", "%x", "%y", "%z", ty=ty)]
        yield f"fixup_steps_{ty}", [*entry, *fixup_steps(ty)], fixup, PROVED, ty
        # The masks of the NaNs, the infinities and the zeros are 3, 516 and 96.
        for name, change in (("nan", {"special": 612}), ("infinity", {"special": 99}), ("no_zero", {"special": 519}),
                             ("underflow", {"far": 1})):
            yield f"fixup_{name}_{ty}", [*entry, *fixup_steps(ty, **change)], fixup, REFUTED, ty
        swapped = [*entry, intrinsic("div.fixup", "%x", "%z", "%y", ty=ty)]
        yield f"fixup_operands_{ty}", fixup, swapped, REFUTED, ty
    # A division by zero does not depend on the quotient, but a poison quotient gives poison.
    zero = [*SINGLE, number("o", "0.0")]
    poison = ["%b:_(i32) = G_BITCAST %x(f32)", "%k:_(i32) = G_CONSTANT i32 32", "%s:_(i32) = G_LSHR %b, %k(i32)",
              "%p:_(f32) = G_BITCAST %s(i32)"]
    yield "fixup_poison", [*zero, "%r:_(f32) = G_FDIV %z, %o"], [*zero, *poison, intrinsic("div.fixup", "%p", "%o", "%z")], REFUTED, "f32"


def packed(amount, mask=1023):
    return ["%w:_(i32) = COPY $vgpr31", f"%k:_(i32) = G_CONSTANT i32 {amount}", "%s:_(i32) = G_LSHR %w, %k",
            f"%m:_(i32) = G_CONSTANT i32 {mask}", "%r:_(i32) = G_AND %s, %m"]


def workitem():
    """The packed form has three fields of 10 bits in $vgpr31. The unpacked form has one register for each number."""
    for dim, amount in (("y", 10), ("z", 20)):
        real = [f"%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.{dim})"]
        yield f"workitem_{dim}_packed", real, packed(amount, 1023), PROVED, "i32"
        yield f"workitem_{dim}_back", packed(amount, 1023), real, PROVED, "i32"
        yield f"workitem_{dim}_field", real, packed(amount - 1, 1023), REFUTED, "i32"
    yield "workitem_y_narrow", ["%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.y)"], packed(10, 511), REFUTED, "i32"


def wave():
    """The attribute of the CPU gives waves of 32 lanes."""
    for size, want in ((32, PROVED), (64, REFUTED)):
        yield f"wave_{size}", ["%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.wavefrontsize)"], [constant("r", size, "i32")], want, "i32"


def launches():
    """The launch permits 256, 8 and 4 workitems in the three dimensions. The attribute has no meaning in the claim. So a
    wrong change is not PROVED, and it can be UNKNOWN."""
    for dim, reg, bound in (("x", "$vgpr0", 8), ("y", "$vgpr1", 3), ("z", "$vgpr2", 2)):
        real = [f"%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.{dim})"]
        for name, width in (("exact", bound), ("short", bound - 1)):
            yield (f"launch_{dim}_{name}", real, [f"%w:_(i32) = COPY {reg}", f"%r:_(i32) = G_ASSERT_ZEXT %w, {width}"],
                   "i32", name == "exact")
    # LLVM has no G_ASSERT_ZEXT for a packed field. A number above 7 is not a counterexample.
    for dim, amount in (("y", 10), ("z", 20)):
        real = [f"%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.{dim})"]
        yield f"packed_{dim}", packed(amount), real, "i32", True
        yield f"packed_{dim}_back", real, packed(amount), "i32", True
        yield f"packed_{dim}_wrong", real, packed(amount - 1), "i32", False


def impossible():
    """Without an attribute, the launch gives at most 1023 in each dimension, and 0 in the other bits of a packed register.
    A difference for another word is not a counterexample. It is also not a proof."""
    for dim, reg in (("y", "$vgpr1"), ("z", "$vgpr2")):
        real = [f"%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.{dim})"]
        plain = [f"%r:_(i32) = COPY {reg}"]
        yield f"free_{dim}", plain, real, "UNKNOWN", "i32"
        yield f"free_{dim}_back", real, plain, PROVED, "i32"
        yield f"free_{dim}_wrong", real, [constant("r", 5, "i32")], REFUTED, "i32"
    real = ["%r:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.z)"]
    top = ["%w:_(i32) = COPY $vgpr31", "%k:_(i32) = G_CONSTANT i32 20", "%r:_(i32) = G_LSHR %w, %k"]
    yield "workitem_top", top, real, "UNKNOWN", "i32"
    yield "workitem_top_back", real, top, "UNKNOWN", "i32"


def scaled():
    """The scaled sum of div.fmas is not G_FMA. The search for a counterexample does not have the scaled sum."""
    for entry, ty in ((SINGLE, "f32"), (DOUBLE, "f64")):
        yield f"fmas_scaled_{ty}", [*entry, f"%r:_({ty}) = G_FMA %x, %y, %z"], [*entry, *fmas("true", ty)], ty, False


def both():
    """Pairs that the tool compares in both directions: the answer of new against old, and the answer of old against new. A
    counterexample of each direction has a number that a launch can give."""
    call = "%i:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.{})"
    # The mask keeps 9 bits of a number that has 10. The name free_* gives each number its own register.
    for key, dim in (("free_mask", "x"), ("both_mask", "y"), ("both_mask", "z")):
        low = [call.format(dim), constant("m", 511, "i32"), "%r:_(i32) = G_AND %i, %m"]
        yield f"{key}_{dim}", [call.format(dim), "%r:_(i32) = COPY %i"], low, REFUTED, REFUTED, "i32"
    yield ("both_assert", [call.format("y"), "%r:_(i32) = G_ASSERT_ZEXT %i, 9"], [call.format("y"), "%r:_(i32) = COPY %i"], PROVED,
           REFUTED, "i32")
    # The two sides differ only in the bits 30 and 31 of the register, and no launch sets them.
    top = ["%w:_(i32) = COPY $vgpr31", constant("k", 20, "i32"), "%r:_(i32) = G_LSHR %w, %k"]
    yield "both_top", [call.format("z"), "%r:_(i32) = COPY %i"], top, "UNKNOWN", "UNKNOWN", "i32"
    yield "both_sum", ["%w:_(i32) = COPY $vgpr31", "%r:_(i32) = G_ADD %w, %w"], [
        "%w:_(i32) = COPY $vgpr31", constant("k", 1, "i32"), "%r:_(i32) = G_SHL %w, %k"], PROVED, PROVED, "i32"


def weak():
    return [*launches(), *scaled()]


def pairs():
    return {name: row for name, *row in (*fract(), *legacy(), *flags(), *division(), *invalid(), *workitem(), *wave(), *impossible())}


def gaps():
    """A flag without a meaning for the instruction, a type without an instruction, and a CPU without a model. These functions are
    in the preservation tier (mir-infra/tests/opaque.py), and the tier does not know the value."""
    yield "flag_contract", "gfx1250", [*SINGLE, intrinsic("fract", "%x", flags="contract ")], "fract"
    yield "flag_division", "gfx1250", [*SINGLE, intrinsic("div.fixup", "%x", "%y", "%z", flags="nnan ")], "div.fixup"
    half = [*SINGLE, "%h:_(f16) = G_FPTRUNC %x(f32)"]
    yield ("half_legacy", "gfx1250", [*half, intrinsic("fmul.legacy", "%h", "%h", ty="f16", result="%m"), "%r:_(f32) = G_FPEXT %m(f16)"],
           "fmul.legacy")
    for name, args in (("fract", ("%h",)), ("div.fixup", ("%h", "%h", "%h"))):
        yield (f"half_{name[-5:]}", "gfx1200", [*half, intrinsic(name, *args, ty="f16", result="%m"), "%r:_(f32) = G_FPEXT %m(f16)"],
               name)
    yield "old_fract", "gfx900", [*SINGLE, intrinsic("fract", "%x")], "fract"
    yield "old_fixup", "gfx90a", [*SINGLE, intrinsic("div.fixup", "%x", "%y", "%z")], "div.fixup"


def module(functions):
    text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    cpus = sorted({cpu for _, cpu, _, _ in functions})
    for name, cpu, _, _ in functions:
        size = ' "amdgpu-flat-work-group-size"="8192,8192" !reqd_work_group_size !0' if name.startswith(("launch", "packed")) else ""
        text += f"  define void @{name}() #{cpus.index(cpu)}{size} {{ ret void }}\n"
    text += "".join(f'  attributes #{k} = {{ "target-cpu"="{cpu}" }}\n' for k, cpu in enumerate(cpus)) + "  !0 = !{i32 256, i32 8, i32 4}\n...\n"
    for name, _, lines, ty in functions:
        out = "$vgpr0_vgpr1" if ty == "f64" else "$vgpr0"
        live = ", ".join(re.findall(r" = COPY (\$\w+)", "\n".join(lines)))
        body = [*lines, f"{out} = COPY %r({ty})", f"SI_RETURN implicit {out}"]
        fields = [("$vgpr0", ""), ("$vgpr1", ""), ("$vgpr2", "")] if name.startswith(("launch", "free")) else [
            ("$vgpr31", f", mask: {1023 << k}") for k in (0, 10, 20)]
        mode = "machineFunctionInfo:\n  mode:\n    ieee: true\n    fp32-input-denormals: true\n    fp32-output-denormals: true\n"
        mode += "  argumentInfo:\n" + "".join(f"    workItemID{dim}: {{ reg: '{reg}'{mask} }}\n"
                                              for dim, (reg, mask) in zip("XYZ", fields))
        # Both sides of a pair have the same inputs.
        live = "$vgpr0, $vgpr1, $vgpr2" if name.startswith("free") else live
        live = f"    liveins: {live}\n" if live else ""
        text += f"---\nname: {name}\n{mode}body: |\n  bb.0:\n{live}" + "".join(f"    {line}\n" for line in body) + "...\n"
    return text


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[:2000], result.stderr[:2000])
    return json.loads(result.stdout)


def files():
    known, stepless = pairs(), list(gaps())
    for side, name in enumerate(("intrinsics-before.mir", "intrinsics-after.mir")):
        rows = [(key, "gfx1250", row[side], row[3]) for key, row in known.items()]
        rows += [(key, cpu, lines if side else [*SINGLE, number("r", "0.0")], "f32") for key, cpu, lines, _ in stepless]
        rows += [(key, "gfx1250", row[side], row[2]) for key, *row in weak()]
        rows += [(key, "gfx1250", row[side], row[3]) for key, *row in disputed()]
        Path(name).write_text(module(rows))
    for side, name in enumerate(("both-before.mir", "both-after.mir")):
        Path(name).write_text(module([(key, "gfx1250", row[side], row[4]) for key, *row in both()]))
    return known, stepless


if __name__ == "__main__" and sys.argv[1] == "prove":
    known, stepless = files()
    rows = run("diff", "intrinsics-before.mir", "intrinsics-after.mir", "--forward", "--strict-ci", "--output", evidence,
               code=4)["runs"][0]["functions"]
    wrong = {}
    for name, (_, _, want, _) in known.items():
        row = rows[name]
        # A function with steps does not use the preservation tier.
        if row["status"] != want or bool(row.get("witness")) != (want == REFUTED) or row.get("opaque"):
            wrong[name] = row["status"], row.get("reason")
    for name, _, _, operation in stepless:
        reason = f"value of an operation is not known: G_INTRINSIC llvm.amdgcn.{operation}"
        if rows[name]["status"] != "UNKNOWN" or reason not in rows[name]["reason"] or rows[name].get("witness"):
            wrong[name] = rows[name]["status"], rows[name].get("reason")
    for name, _, _, _, proved in weak():
        if (rows[name]["status"] == PROVED) != proved or rows[name]["status"] == "UNSUPPORTED":
            wrong[name] = rows[name]["status"], rows[name].get("reason")
    for name, _, _, want, _ in disputed():
        row = rows[name]
        reason = f"value of an operation is not known: G_INTRINSIC llvm.amdgcn.div.{'scale' if name.startswith('bit') else 'fixup'}"
        if want == "UNSUPPORTED":
            reason = "llvm.amdgcn.div.fixup: a quotient that can be a NaN"
        if row["status"] != want or row.get("witness") or want != PROVED and reason not in row["reason"]:
            wrong[name] = row["status"], row.get("reason")
    assert not wrong, wrong
    assert rows.keys() == known.keys() | {name for name, *_ in (*stepless, *weak(), *disputed())}
    # The scaled sum is the one operation of the library that no generic opcode has.
    claim = (evidence / rows["fmas_condition_f32"]["claim"]).read_text()
    assert ".divFmas" in claim
    rows = run("diff", "both-before.mir", "both-after.mir", "--strict-ci", "--output", reverse, code=4)["runs"][0]["functions"]
    assert rows.keys() == {name for name, *_ in both()}
    for name, _, _, *want, _ in both():
        answers = [(rows[name]["forwardStatus"], rows[name].get("witness")),
                   (rows[name]["reverse"]["status"], rows[name]["reverse"].get("witness"))]
        assert [status for status, _ in answers] == want, (name, answers)
        for status, witness in answers:
            assert bool(witness) == (status == REFUTED), (name, answers)
            # Each number is at most 1023, and the other bits of its register are 0.
            words = 1 << 10 if name.startswith("free") else 1 << 30
            assert status != REFUTED or all(word < words for word in witness[0]), (name, answers)
elif __name__ == "__main__":
    for path in (evidence, reverse):
        assert run("replay", "--strict", "--evidence", path, code=0)["status"] == "ACCEPTED"
