"""Floating-point formats and constants (Phase 2.9, A1). The same definitions as `GMIR.FPFormat` in GMIR/FPSemantics.lean.

* A format is a name, a width and a fraction size. The low-level type of a register identifies it: `f16` and `bf16` are
  different. `s16` and `i16` identify no format (29A02). Exactly one format of this model has 32 bits, and one has 64
  bits, so `s32` and `s64` are sufficient for an operand of a floating-point opcode.
* A value is its bit pattern. A constant is read as text, with exact fractions. No value goes through a host float.
"""
from fractions import Fraction
import re
from typing import NamedTuple


class Gap(ValueError):
    """The text has no meaning in this model. The message names the reason.

    A family uses this module, and mir.py reads the families. So this module cannot use `mir.Unsupported`.
    """


class Format(NamedTuple):
    """`GMIR.FPFormat`. `keyword` is the type name of LLVM IR."""
    name: str
    keyword: str
    lean: str
    width: int
    frac: int

    @property
    def top(self):
        return (1 << (self.width - 1 - self.frac)) - 1

    @property
    def bias(self):
        return self.top >> 1

    @property
    def coins(self):
        """The choice bits of a result: the sign, the case and a payload."""
        return self.frac + 2

    @property
    def signbit(self):
        return 1 << (self.width - 1)

    def sign(self, x):
        return x >> (self.width - 1) & 1

    def exponent(self, x):
        return x >> self.frac & self.top

    def fraction(self, x):
        return x & ((1 << self.frac) - 1)

    def nan(self, sign, quiet, payload):
        return sign << (self.width - 1) | self.top << self.frac | quiet << (self.frac - 1) | payload

    def is_nan(self, x):
        return self.exponent(x) == self.top and self.fraction(x) != 0

    def quiet(self, x):
        return x >> (self.frac - 1) & 1

    def payload(self, x):
        return x & ((1 << (self.frac - 1)) - 1)

    def subnormal(self, x):
        return self.exponent(x) == 0 and self.fraction(x) != 0

    def value(self, x):
        """The exact value of a finite pattern."""
        e = self.exponent(x)
        units = self.fraction(x) | (1 << self.frac if e else 0)
        size = Fraction(units) * Fraction(2) ** (max(e, 1) - self.bias - self.frac)
        return -size if self.sign(x) else size

    def class_bit(self, x):
        """The bit of `FPClassTest`."""
        negative = self.sign(x)
        if self.is_nan(x):
            return 2 if self.quiet(x) else 1
        if self.exponent(x) == self.top:
            return 4 if negative else 512
        if self.exponent(x):
            return 8 if negative else 256
        if self.fraction(x):
            return 16 if negative else 128
        return 32 if negative else 64


HALF = Format("f16", "half", ".half", 16, 10)
BFLOAT = Format("bf16", "bfloat", ".bfloat", 16, 7)
SINGLE = Format("f32", "float", ".single", 32, 23)
DOUBLE = Format("f64", "double", ".double", 64, 52)
FORMATS = {f.name: f for f in (HALF, BFLOAT, SINGLE, DOUBLE)}
# The formats that a type without a format still identifies, because no other format has the width.
UNIQUE = {"i32": SINGLE, "i64": DOUBLE, "s32": SINGLE, "s64": DOUBLE}


def format_of(ty):
    """The format that a low-level type identifies. A type is not evidence for more than its text."""
    found = FORMATS.get(ty) or UNIQUE.get(ty)
    if found is None:
        if re.fullmatch(r"[is]16|<.* x [is]16>", str(ty)):
            raise Gap("fp-format-unknown: a 16-bit type without a format")
        raise Gap("unmodeled-type")
    return found


def rounded(f, value, sign):
    """The pattern of an exact value: round to nearest, ties to even."""
    size = abs(value)
    if not size:
        return sign << (f.width - 1)
    e = size.numerator.bit_length() - size.denominator.bit_length()
    e -= Fraction(2) ** e > size
    unit = max(e, 1 - f.bias) - f.frac
    scaled = size / Fraction(2) ** unit
    units = scaled.numerator // scaled.denominator
    rest = scaled - units
    units += rest > Fraction(1, 2) or rest == Fraction(1, 2) and units & 1
    # `units` has the hidden bit for a normal value, so the sum also carries into the exponent.
    found = units + (max(e, 1 - f.bias) + f.bias - 1 << f.frac)
    return sign << (f.width - 1) | min(found, f.top << f.frac)


def nearest(f, value, sign):
    """The pattern of a constant. LangRef.md does not permit an underflow to zero or an overflow to infinity."""
    found = rounded(f, value, sign)
    if f.exponent(found) == f.top or value and not found & ~f.signbit:
        raise Gap("fp-constant: overflow or underflow")
    return found


def constant(f, text):
    """The pattern of an LLVM IR constant of format `f`. LangRef.md, "Floating-point constants"."""
    digits = f.width // 4
    if m := re.fullmatch(r"f0x([0-9A-Fa-f]+)", text):
        if len(m[1]) != digits:
            raise Gap("fp-constant: digits")
        return int(m[1], 16)
    legacy = {"half": "0xH", "bfloat": "0xR"}.get(f.keyword)
    if legacy and re.fullmatch(legacy + "[0-9A-Fa-f]{4}", text):
        return int(text[3:], 16)
    if f in (SINGLE, DOUBLE) and re.fullmatch("0x[0-9A-Fa-f]{16}", text):
        bits = int(text, 16)
        if f is DOUBLE:
            return bits
        # The old form writes a float as the double with the same value.
        if DOUBLE.exponent(bits) == DOUBLE.top:
            if DOUBLE.fraction(bits):
                raise Gap("fp-constant: a NaN in the legacy double form")
            return DOUBLE.sign(bits) << 31 | SINGLE.top << SINGLE.frac
        found = nearest(f, DOUBLE.value(bits), DOUBLE.sign(bits))
        if SINGLE.value(found) != DOUBLE.value(bits):
            raise Gap("fp-constant: not a float value")
        return found
    if m := re.fullmatch(r"([+-])(inf|qnan|(s?)nan\(0x([0-9A-Fa-f]+)\))", text):
        sign = int(m[1] == "-")
        if m[2] == "inf":
            return sign << (f.width - 1) | f.top << f.frac
        payload, quiet = int(m[4], 16) if m[4] else 0, int(not m[3])
        if payload >> (f.frac - 1) or not quiet and not payload:
            raise Gap("fp-constant: NaN payload")
        return f.nan(sign, quiet, payload)
    if m := re.fullmatch(r"([+-]?)(\d+)\.(\d*)(?:[eE]([+-]?\d{1,4}))?", text):
        value = Fraction(int(m[2] + m[3])) * Fraction(10) ** (int(m[4] or 0) - len(m[3]))
        return nearest(f, value, int(m[1] == "-"))
    if m := re.fullmatch(r"([+-]?)0x([0-9A-Fa-f]+)\.([0-9A-Fa-f]*)p([+-]?\d{1,5})", text):
        value = Fraction(int(m[2] + m[3], 16)) * Fraction(2) ** (int(m[4]) - 4 * len(m[3]))
        return nearest(f, value, int(m[1] == "-"))
    raise Gap("fp-constant: " + text[:40])


# Conversions. The executable copy of the Lean definitions: tests and searches use it, a proof never does.


def cast_value(a, b, x):
    """`GMIR.castValue`: the correctly rounded value of a pattern that is not a NaN."""
    sign = a.sign(x)
    if a.exponent(x) == a.top:
        return sign << (b.width - 1) | b.top << b.frac
    return rounded(b, a.value(x), sign)


def carried(a, b, payload):
    """`GMIR.carry`: `fpext` and `fptrunc` move a payload at its high end."""
    return payload << (b.frac - a.frac) if a.frac <= b.frac else payload >> (a.frac - b.frac)


def nan_result(f, extra, ins, n):
    """`GMIR.nanResult`. `extra` is the set of the extra payloads."""
    s, k = n & 1, n >> 3
    case = n >> 1 & 3
    if case in (1, 2) and k < len(ins):
        quiet, payload = ins[k]
        if case == 1:
            return f.nan(s, 1, payload)
        return f.nan(s, quiet, payload) if quiet or payload else f.nan(s, 1, 0)
    if case == 3 and k < 1 << (f.frac - 1) and k in extra:
        return f.nan(s, 1, k)
    return f.nan(s, 1, 0)


# The readings of the open points of docs/phase29/forms.json, as the fields of `GMIR.FPEnv`: (widened, mandated, sameSign, stepped).
# `stepped` has an effect only with `widened` (`castAt_direct` in GMIR/FPMode.lean).
READINGS = [(w, m, s, t) for w, t in ((False, False), (True, False), (True, True)) for m in (False, True) for s in (False, True)]
CHOICES = range(4)      # The choice numbers that give each result of a pattern that is not a NaN (`GMIR.castAt_mod`).


def flushed(mode, f, x):
    """`x`, or the zero that replaces it if it is subnormal (`GMIR.Flush.zero`)."""
    if mode == "ieee" or not f.subnormal(x):
        return x
    return x & f.signbit if mode == "preservesign" else 0


def odd_single(x, r):
    """`GMIR.oddSingle`: the `f32` result of `lowerRoundInexactToOdd` if no mode changes the nearest value `r`."""
    again, low = cast_value(FORMATS["f32"], FORMATS["f64"], r), (1 << 63) - 1
    return r if r & 1 or again == x else r + 1 if again & low < x & low else r - 1


def via_single(stepped, wide, mid, x, flush):
    """`GMIR.viaSingle`: `f64` to `bf16` through `f32`, in the input mode `wide` and the output mode `mid` of `f32`. `flush` is the
    choice for the `f32` result only."""
    single, narrow = FORMATS["f32"], FORMATS["bf16"]
    exact = cast_value(FORMATS["f64"], single, x)
    value = flushed(mid, single, exact) if flush else exact
    kept = flushed(wide, single, value) == exact
    odd = odd_single(x, exact) if kept else value | 1
    if stepped and flushed(wide, single, odd) != odd:
        return cast_value(single, narrow, flushed(wide, single, odd))
    return cast_value(FORMATS["f64"], narrow, x) if kept else cast_value(single, narrow, odd)


def value_at(a, b, x, n, modes, reading):
    """`GMIR.castAt` or `GMIR.canonAt`: the result for a pattern that is not a NaN, in one reading. Without `modes` each one is
    `ieee`. The last bit of `n` is the choice for the result, and the next bit is the choice for the `f32` value of `via_single`."""
    widened, mandated, same, stepped = reading
    if b is None:
        given, out = modes or ("ieee", "ieee")
        if same:
            given, out = ("preservesign" if m == "positivezero" else m for m in (given, out))
        value = flushed(given, a, x)
        return flushed(out, a, value) if mandated or n & 1 else value
    given, wide, mid, out = modes or ("ieee",) * 4
    if widened and (a.name, b.name) == ("f64", "bf16"):
        value = via_single(stepped, wide, mid, flushed(given, a, x), n >> 1 & 1)
    else:
        value = cast_value(a, b, flushed(wide if widened else given, a, x))
    return flushed(out, b, value) if n & 1 else value


def values(a, b, x, n, modes=()):
    """`GMIR.FPOp.values`: the different results of the choice `n` in the readings. `x` is not a NaN."""
    return list(dict.fromkeys(value_at(a, b, x, n, modes, r) for r in READINGS))


def permitted(a, b, x, extra=(), modes=(), reading=READINGS[0]):
    """Every result of a conversion of the pattern `x` from `a` to `b`, or of G_FCANONICALIZE if `b` is None.

    A target with one canonical NaN has only one result of G_FCANONICALIZE. This is the set without such a NaN.
    """
    if not a.is_nan(x):
        return {value_at(a, b, x, n, modes, reading) for n in CHOICES}
    if b is None:
        return {a.nan(s, 1, a.payload(x)) for s in (0, 1)}
    ins = [(a.quiet(x), carried(a, b, a.payload(x)))]
    numbers = [2 * case + s for s in (0, 1) for case in (0, 1, 2)] + [8 * p + 6 + s for s in (0, 1) for p in extra]
    return {nan_result(b, extra, ins, n) for n in numbers}


def fixed(a, b, x, n, modes=()):
    """`GMIR.FPOp.fixed`: the result for the choice `n`, if no environment can change it, else None."""
    if not a.is_nan(x):
        found = values(a, b, x, n, modes)
        return found[0] if len(found) == 1 else None
    if b is None or n >> 1 & 3 == 3:
        return None
    return nan_result(b, (), [(a.quiet(x), carried(a, b, a.payload(x)))], n)
