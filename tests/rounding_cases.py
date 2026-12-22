"""MIR pairs for the fixed-point operations with an inexact result (Phase 2.7, 27B05 to 27B07).

The rounding direction is a choice of each execution, so a claim is about a set of results. A target is wrong only
if a result is outside the set that the source permits. The format is that of flag_cases.py.
"""
from flag_cases import OPEN, PROVED, REFUTED, TAIL, VALID, add

OPS = [f"G_{sign}{op}" for sign in "SU" for op in ("MULFIX", "MULFIXSAT", "DIVFIX", "DIVFIXSAT")]


def build():
    out = {}

    def pair(name, source, target, expected):
        add(out, name, source + TAIL, target + TAIL, expected)
    for op in OPS:
        key, div, sat, signed = op[2:].lower(), "DIV" in op, op.endswith("SAT"), op[2] == "S"
        code = f"%r = {op} {{}}, {{}}"
        plain = code.format("%x, %y", 2)
        # The minimum scale with a choice, an interior scale and the maximum scale. The operand changes, not the operation.
        for scale in (0 if div else 1, 2, 31 if signed else 32):
            pair(f"{key}_operand_{scale}", "%a = G_ADD %x, #0\n" + code.format("%a, %y", scale), code.format("%x, %y", scale), PROVED)
        pair(f"{key}_other_operand", "%a = G_OR %y, %y\n" + code.format("%x, %a", 2), plain, PROVED)
        # The next scale gives a result that is not one of the two neighbours.
        pair(f"{key}_scale", plain, code.format("%x, %y", 3), REFUTED)
        pair(f"{key}_scale_back", code.format("%x, %y", 3), plain, REFUTED)
        # A target without the operation. An unused operation has no effect, but a division needs its divisor.
        pair(f"{key}_dead", f"%d = {op} %x, %y, 2\n%r = G_XOR %x, #0", "%r = G_XOR %x, #0", PROVED)
        # Without saturation the pin does not decide if a product that does not fit is poison.
        pair(f"{key}_new", "%r = G_XOR %x, #0", f"%d = {op} %x, %y, 2\n%r = G_XOR %x, #0",
             REFUTED if div else PROVED if sat else OPEN)
        # The exact value without the scale.
        whole = f"G_{op[2]}DIV" if div else "G_MUL"
        pair(f"{key}_no_scale", plain, f"%r = {whole} %x, %y", REFUTED)
    for sign, shift in (("S", "G_ASHR"), ("U", "G_LSHR")):
        key, op = sign.lower() + "mulfix", f"G_{sign}MULFIX"
        # Operands of 8 bits, so each product fits.
        small = "%p = G_SEXT_INREG %x, 8\n%q = G_SEXT_INREG %y, 8\n" if sign == "S" else "%p = G_AND %x, #255\n%q = G_AND %y, #255\n"
        floor = small + f"%m = G_MUL %p, %q\n%r = {shift} %m, #1"
        # The source permits the floor only. The target can give the ceiling.
        pair(f"{key}_only_floor", floor, small + f"%r = {op} %p, %q, 1", REFUTED)
        # The other direction is correct. A proof needs a statement about the rounding direction.
        pair(f"{key}_to_floor", small + f"%r = {op} %p, %q, 1", floor, VALID)
        # A truncation of an operand before the multiplication.
        pair(f"{key}_early_truncation", small + f"%r = {op} %p, %q, 2",
             small + f"%a = {shift} %p, #2\n%r = G_MUL %a, %q", REFUTED)
        # 27B07: a wrapped product for a saturating one.
        pair(f"{key}sat_wrap", f"%r = {op}SAT %x, %y, 2", f"%m = G_MUL %x, %y\n%r = {shift} %m, #2", REFUTED)
        # 27B06: saturation does not define a division by zero, and it is not the wrapped quotient.
        pair(f"{key[0]}divfixsat_wrap", f"%r = G_{sign}DIVFIXSAT %x, %y, 2",
             f"%k = G_SHL %x, #2\n%r = G_{sign}DIV %k, %y", REFUTED)
    return out
