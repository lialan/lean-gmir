"""MIR pairs for the open point `flush-minmax` and for G_FMAD with a register that has no value (Phase 2.9, B3).

The expected verdicts come from LangRef.md, "denormal_fpenv", from docs/phase29/forms.json and from docs/phase26/choices.md, before
any run. `build` maps a name to (IDs, old body, new body, expected, attribute), as `float_wide_cases.build` does. `attribute` is the
text of `denormal_fpenv`, or None. `mode_cases.moded` writes the text of a function with its live-ins and with the machine modes that
belong to the attribute.

A minimum or maximum operation in a denormal mode has two readings: it flushes a subnormal operand and it can flush a subnormal
result, or it reads and returns the bits. A pair whose answer depends on the reading has no verdict.
"""
from float_arith_cases import MINUS_ONE, MINUS_ZERO, NAN, ONE, ZERO, const, folded, one, pair
from float_cases import PROVED, REFUTED, WIDTH, live
from float_wide_cases import EXTREMA, THREE, TWO, short, three, triple
import mode_cases

FLUSH, PLUS, INPUT, OUTPUT = "preservesign", "positivezero", "ieee|preservesign", "preservesign|ieee"
SUB, OTHER_SUB = 1, 2       # Two subnormal values of each format.
WIDENED = "fp-environment-open: {} of bf16"
DEFAULT_ONLY = "fp-environment: a denormal mode"


def modes(c):
    def fold(name, op, bits, value, want, attribute, ty="f32"):
        assert name not in c, name
        c[name] = (), folded(op, *bits, ty=ty), folded("", value, ty=ty), want, attribute
    for op, (greater, rule) in EXTREMA.items():
        name = f"{short(op)}_mode_"
        # The operand that makes the operation return the subnormal value, and the one that is returned itself.
        returns, hides = (MINUS_ONE, ONE) if greater else (ONE, MINUS_ONE)
        # No operand and no result is subnormal.
        fold(name + "two", op, (TWO, TWO), TWO, PROVED, FLUSH)
        fold(name + "two_wrong", op, (TWO, TWO), THREE, REFUTED, FLUSH)
        fold(name + "nan", op, (NAN, ONE), NAN if rule == "propagate" else ONE, PROVED, FLUSH)
        fold(name + "nan_wrong", op, (NAN, ONE), ONE if rule == "propagate" else NAN, REFUTED, FLUSH)
        # The operand is flushed, or it is not.
        fold(name + "hidden", op, (SUB, hides), hides, PROVED, FLUSH)
        fold(name + "input_kept", op, (SUB, returns), SUB, None, FLUSH)
        fold(name + "input_zero", op, (SUB, returns), ZERO, None, FLUSH)
        fold(name + "input_wrong", op, (SUB, returns), OTHER_SUB, REFUTED, FLUSH)
        fold(name + "input_only", op, (SUB, returns), ZERO, None, INPUT)
        # The mode gives the sign of the zero.
        fold(name + "sign_kept", op, (MINUS_ZERO | SUB, returns), MINUS_ZERO, None, FLUSH)
        fold(name + "sign_plus", op, (MINUS_ZERO | SUB, returns), ZERO, None, PLUS)
        fold(name + "sign_wrong", op, (MINUS_ZERO | SUB, returns), MINUS_ZERO, REFUTED, PLUS)
        # With the input mode ieee the operation can always keep the value. Only one reading can flush it.
        fold(name + "output_kept", op, (SUB, returns), SUB, PROVED, OUTPUT)
        fold(name + "output_zero", op, (SUB, returns), ZERO, None, OUTPUT)
        fold(name + "output_wrong", op, (SUB, returns), OTHER_SUB, REFUTED, OUTPUT)
        # Free operands: the same operation on equal values.
        code = f"%4:_(f32) = {op} %0, "
        c[name + "same"] = (), pair("%5:_(f32) = G_FNEG %1", "%6:_(f32) = G_FNEG %5", code + "%6"), pair(code + "%1"), PROVED, FLUSH
        opposite = op.replace("MIN", "MAX", 1) if "FMIN" in op else op.replace("MAX", "MIN", 1)
        c[name + "opposite"] = (), pair(code + "%1"), pair(f"%4:_(f32) = {opposite} %0, %1"), REFUTED, FLUSH
        fold(name + "bfloat", op, (one("bf16"),) * 2, one("bf16"), WIDENED.format(op), FLUSH, ty="bf16")
    # LangRef.md: "`llvm.minnum` can be refined into `llvm.minimumnum`". The two operations have one reading.
    for x in ("MIN", "MAX"):
        a, b = (pair(f"%4:_(f32) = G_F{x}{end} %0, %1") for end in ("NUM", "IMUMNUM"))
        for key, attribute in (("flush", FLUSH), ("output", OUTPUT), ("plus", PLUS)):
            c[f"f{x.lower()}num_mode_relaxed_{key}"] = (), a, b, PROVED, attribute
    clamp = ["%5:_(f32) = G_FMAXNUM %0, %1", "%4:_(f32) = G_FMINNUM %5, %2"]
    c["clamp_mode_relaxed"] = (), triple("f32", *clamp), triple("f32", *(s.replace("NUM", "IMUMNUM") for s in clamp)), PROVED, FLUSH
    # The base mode is for each format except f32, and `float:` is for f32.
    for ty, op in (("f16", "G_FMINIMUMNUM"), ("f64", "G_FMAXIMUM")):
        x = one(ty)
        returns = x | 1 << WIDTH[ty] - 1 if "MAX" in op else x
        fold(f"mode_{ty}_two", op, (x, x), x, PROVED, FLUSH, ty)
        fold(f"mode_{ty}_kept", op, (SUB, returns), SUB, None, FLUSH, ty)
        fold(f"mode_{ty}_zero", op, (SUB, returns), 0, None, FLUSH, ty)
        fold(f"mode_{ty}_wrong", op, (SUB, returns), OTHER_SUB, REFUTED, FLUSH, ty)
        fold(f"mode_{ty}_single", op, (SUB, returns), SUB, PROVED, "float: preservesign", ty)
    fold("mode_f32_single", "G_FMINIMUM", (SUB, ONE), SUB, None, "float: preservesign")
    fold("mode_f32_base", "G_FMINIMUM", (SUB, ONE), SUB, PROVED, "preservesign, float: ieee")
    fold("mode_f32_default", "G_FMINIMUM", (SUB, ONE), SUB, PROVED, None)
    fold("mode_bf16_single", "G_FMINIMUM", (one("bf16"),) * 2, one("bf16"), WIDENED.format("G_FMINIMUM"), "float: preservesign", ty="bf16")
    fold("mode_dynamic", "G_FMINIMUM", (TWO, TWO), TWO, "fp-environment: a dynamic", "dynamic")
    # The other operations of B3 have the default modes only.
    for op in ("G_FMA", "G_FMAD"):
        negated = ["%5:_(f32) = G_FNEG %1", "%6:_(f32) = G_FNEG %5"]
        c[f"{short(op)}_mode"] = (), triple("f32", *negated, three(op, args="%0, %6, %2")), triple("f32", three(op)), DEFAULT_ONLY, FLUSH


def undefined(c):
    """G_FMAD reads a register of IMPLICIT_DEF one time, and G_FMUL and G_FADD read it one time each."""
    lack = "%0:vgpr_32(f32) = IMPLICIT_DEF"

    def code(*lines, args=()):
        return [*(f"%{k}:_(f32) = COPY $vgpr{k}" for k in args), lack, *lines, "$vgpr0 = COPY %4(f32)"]
    minus = const("%1", MINUS_ONE)
    fused, split = code(minus, "%4:_(f32) = G_FMAD %0, %1, %0"), code(minus, "%3:_(f32) = G_FMUL %0, %1", "%4:_(f32) = G_FADD %3, %0")
    # x * -1 + x is a zero or a NaN. Two values give 0 * -1 + 1.
    c["fmad_lack_split"] = (), fused, split, LIMIT, None
    c["fmad_lack_one"] = (), fused, folded("", ONE), LIMIT, None
    c["fmad_lack_fuse"] = (), split, fused, LIMIT, None
    negated = ["%5:_(f32) = G_FNEG %1", "%6:_(f32) = G_FNEG %5"]
    c["fmad_lack_same"] = (), code(minus, *negated, "%4:_(f32) = G_FMAD %0, %6, %0"), fused, PROVED, None
    # One of the two steps has each read of the register, so the split is correct.
    for name, args, given in (("factors", "%0, %0, %2", (2,)), ("factor", "%0, %1, %2", (1, 2)), ("addend", "%1, %2, %0", (1, 2))):
        x, y, z = args.split(", ")
        a, b = code(f"%4:_(f32) = G_FMAD {args}", args=given), code(
            f"%3:_(f32) = G_FMUL {x}, {y}", f"%4:_(f32) = G_FADD %3, {z}", args=given)
        c[f"fmad_lack_{name}"], c[f"fmad_lack_{name}_back"] = ((), a, b, PROVED, None), ((), b, a, PROVED, None)


# The answer is known, and the product does not find it. Each such pair has no verdict: a value that is chosen for a register is not a
# known operand of the refutation test, and no rule makes two choices equal.
LIMIT = "nondeterministic-value"
LIMITS = {"fmad_lack_split": REFUTED, "fmad_lack_one": REFUTED, "fmad_lack_fuse": PROVED}


def build():
    c = {}
    for part in (modes, undefined):
        part(c)
    return {name: (ids, *live(old, new), want, attribute) for name, (ids, old, new, want, attribute) in c.items()}


def texts(cases):
    """The two modules of some pairs. A pair of float_wide_cases.py has no attribute."""
    return [mode_cases.moded({n: (c[side], c[4] if len(c) > 4 else None) for n, c in cases.items()}) for side in (1, 2)]
