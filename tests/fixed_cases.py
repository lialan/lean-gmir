"""MIR pairs for the fixed-point operations (Phase 2.7, 27B05 to 27B07).

`build` has the pairs for `gmir diff`. The format and the expectations are those of flag_cases.py. The rounding
direction of an inexact operation is a choice of each execution, so its verdict is about a set of results
and covers the two readings of `edge` (GMIR/ChoiceReading.lean). More of these pairs are in rounding_cases.py.

Without saturation, LLVM gives a result only if the exact value fits. A proof needs operands for which it does, so
the pairs with the operands %x and %y are OPEN, and the pairs with 16 bits in each factor are PROVED.

`choices` has pairs with a width of at most five bits for the Lean model of GMIR/Choice.lean. Each entry is
name: (source, target, expected), and `expected` says if the target refines the source in all readings. These bodies are inputs
of the model and no MIR of a target: a register of 32 bits gives a value of four bits, so all states of the inputs can be
enumerated. `legal` gives the same function as MIR that LLVM accepts.
"""
import re

from flag_cases import OPEN, PROVED, REFUTED, TAIL, add
import legal_mir


def both(out, name, source, target, expected, back=None):
    add(out, name, source + TAIL, target + TAIL, expected)
    add(out, name + "_back", target + TAIL, source + TAIL, back or expected)


def build():
    out = {}
    for sign in "SU":
        key, name = sign.lower() + "mulfix", f"G_{sign}MULFIX"
        plain, saturating = f"%r = {name} {{}}, 0", f"%r = {name}SAT {{}}, 0"
        shift = "G_ASHR" if sign == "S" else "G_LSHR"
        small = f"%p = {shift} %x, #16\n%q = {shift} %y, #16\n"
        for code, op in ((plain, key), (saturating, key + "sat")):
            head, p, q = (small, "%p", "%q") if op == key else ("", "%x", "%y")
            both(out, op + "_commutes", head + code.format(f"{p}, {q}"), head + code.format(f"{q}, {p}"), PROVED)
            # A product with a changed operand, and a scale that the target ignores.
            both(out, op + "_wrong_operand", code.format("%x, %y"), code.format("%x, %x"), REFUTED)
        # Without saturation the operation has a result only if the product fits. The other direction is OPEN, because
        # a poison operand of the new product has no agreed meaning.
        for name_, head, args, want in (("", small, "%p, %q", PROVED), ("_unbounded", "", "%x, %y", OPEN)):
            both(out, key + "_is_mul" + name_, head + plain.format(args), head + "%r = G_MUL " + args, want, OPEN)
            both(out, key + "_is_saturating" + name_, head + plain.format(args), head + saturating.format(args), want, OPEN)
        both(out, key + "_commutes_unbounded", plain.format("%x, %y"), plain.format("%y, %x"), OPEN)
        # Seventeen bits in each factor are too many.
        large = small.replace("#16", "#15")
        both(out, key + "_is_mul_bound_too_large", large + plain.format("%p, %q"), large + "%r = G_MUL %p, %q", OPEN)
        # 27B07: a wrapped product is wrong where the exact product does not fit.
        both(out, key + "sat_is_not_mul", saturating.format("%x, %y"), "%r = G_MUL %x, %y", REFUTED)
        # The new side has a product that the old side does not have. The two readings do not agree.
        dead = small + f"%d = {name} %p, %q, 0\n%r = G_XOR %x, #0"
        both(out, key + "_dead", dead, small + "%r = G_XOR %x, #0", PROVED, OPEN)
        # Widths of 7 and 64 bits.
        narrow = "%p:_(i7) = G_TRUNC %x(i32)\n%q:_(i7) = G_TRUNC %y(i32)\n%m:_(i7) = {}\n%r = G_ZEXT %m(i7)"
        both(out, key + "sat_i7_commutes", narrow.format(f"{name}SAT %p, %q, 0"), narrow.format(f"{name}SAT %q, %p, 0"),
             PROVED)
        both(out, key + "sat_i7_is_not_mul", narrow.format(f"{name}SAT %p, %q, 0"), narrow.format("G_MUL %p, %q"), REFUTED)
        wide = "%p:_(i64) = G_{0}EXT %x(i32)\n%q:_(i64) = G_{0}EXT %y(i32)\n%m:_(i64) = {1}\n%r = G_TRUNC %m(i64)"
        ext = "S" if sign == "S" else "Z"
        both(out, key + "sat_i64_commutes", wide.format(ext, f"{name}SAT %p, %q, 0"),
             wide.format(ext, f"{name}SAT %q, %p, 0"), PROVED)
        # Inexact forms. Another scale gives results outside the set of the first scale, in both directions.
        # `RoundingMeaning` in test_fixed_point.py decides these expectations with the oracle.
        for op in ("MULFIX", "MULFIXSAT", "DIVFIX", "DIVFIXSAT"):
            for scale in (1, 31) if op.startswith("MUL") else (0, 2):
                both(out, f"{sign.lower()}{op.lower()}_{scale}", f"%r = G_{sign}{op} %x, %y, {scale}",
                     f"%r = G_{sign}{op} %x, %y, {scale + 1 if scale < 31 else 30}", REFUTED)
    both(out, "sat_sign", "%r = G_SMULFIXSAT %x, %y, 0", "%r = G_UMULFIXSAT %x, %y, 0", REFUTED)
    # MachineVerifier.cpp has no rule for this scale. The tool has none either and gives no verdict.
    both(out, "illegal_scale", "%r = G_SMULFIX %x, %y, 32", "%r = G_MUL %x, %y", OPEN)
    return out


def body(w, *code, inputs="xy", output="%r"):
    """One block with inputs of `w` bits."""
    ids = {}
    lines = ["bb.0:"]
    lines += [f"%{n}:_(i{w}) = COPY $vgpr{k}" for k, n in enumerate(inputs)]
    lines += [f"%{c.partition(' = ')[0][1:]}:_(i{w}) = {c.partition(' = ')[2]}" if ":" not in c.partition(" = ")[0] else c
              for c in code]
    lines += [f"$vgpr0 = COPY {output}(i{w})", "S_ENDPGM 0, implicit $vgpr0"]
    return [re.sub(r"%(?!bb\b)\w+", lambda m: ids.setdefault(m[0], f"%{len(ids)}"), x) for x in lines]


def legal(lines):
    """A body of `choices` with full copies of the physical registers: G_TRUNC after a read and G_ZEXT before a write."""
    return legal_mir.wide(lines, "G_ZEXT")


def choices():
    out = {}

    def pair(name, w, source, target, expected):
        out[name] = body(w, *source), body(w, *target), expected
    for sign, w in (("S", 4), ("U", 4)):
        for op in ("MULFIX", "MULFIXSAT", "DIVFIX", "DIVFIXSAT"):
            name, key = f"G_{sign}{op}", (sign + op).lower()
            code = f"%r = {name} %x, %y, {{}}"
            top = w - 1 if sign == "S" else w
            for scale in sorted({0, 1, 2, top}):
                pair(f"{key}_{scale}_same", w, [code.format(scale)], [code.format(scale)], True)
                # Another scale is outside the permitted set, not a third rounding direction.
                pair(f"{key}_{scale}_scale", w, [code.format(scale)], [code.format(scale + 1 if scale < top else scale - 1)],
                     False)
            if op.startswith("MUL"):
                pair(f"{key}_commutes", w, [code.format(2)], [f"%r = {name} %y, %x, 2"], True)
            else:
                # A zero divisor is undefined behavior, also with saturation.
                pair(f"{key}_exchanged", w, [code.format(2)], [f"%r = {name} %y, %x, 2"], False)
                pair(f"{key}_divisor_zero", w, ["%z = G_XOR %x, %x", f"%r = {name} %y, %z, 1"], ["%r = G_XOR %x, %y"], True)
                pair(f"{key}_new_division", w, ["%r = G_XOR %x, %y"], [f"%d = {name} %x, %y, 1", "%r = G_XOR %x, %y"], False)
                # A quotient that does not fit is undefined behavior too, also if nothing or only the other arm of a
                # select reads it. With saturation it is a value.
                big, plain = "4" if sign == "S" else "-8", not op.endswith("SAT")
                over = [f"%a = G_CONSTANT i4 {big}", "%o = G_CONSTANT i4 1", f"%d = {name} %a, %o, 1"]
                pair(f"{key}_overflow_dead", w, [*over, "%r = G_XOR %x, %y"], ["%r = G_SUB %x, %y"], plain)
                pair(f"{key}_overflow_masked", w, [*over, "%c:_(i1) = G_CONSTANT i1 0", "%r = G_SELECT %c(i1), %d, %y"],
                     ["%r = G_XOR %x, %y"], plain)
                pair(f"{key}_dead", w, [f"%d = {name} %x, %y, 1", "%r = G_XOR %x, %y"], ["%r = G_XOR %x, %y"], True)
            # One direction for each execution: two executions of the operation can differ, one cannot differ from itself.
            once, twice = [code.format(1), "%s = G_SUB %r, %r"], [code.format(1), f"%q = {name} %x, %y, 1", "%s = G_SUB %r, %q"]
            out[f"{key}_twice_to_once"] = body(w, *twice, output="%s"), body(w, *once, output="%s"), True
            out[f"{key}_once_to_twice"] = body(w, *once, output="%s"), body(w, *twice, output="%s"), False
        # A saturating result is one of the results of the plain operation where that has one.
        for op in ("MULFIX", "DIVFIX"):
            pair(f"{sign.lower()}{op.lower()}_to_sat", w, [f"%r = G_{sign}{op} %x, %y, 2"], [f"%r = G_{sign}{op}SAT %x, %y, 2"],
                 True)
            pair(f"{sign.lower()}{op.lower()}_from_sat", w, [f"%r = G_{sign}{op}SAT %x, %y, 2"], [f"%r = G_{sign}{op} %x, %y, 2"],
                 False)
        # Floor is permitted for a product. The product without the scale is not.
        half = ["%o = G_CONSTANT i4 1"]
        shift = "G_ASHR" if sign == "S" else "G_LSHR"
        small = [f"%a = {shift} %x, %t", f"%b = {shift} %y, %t"]
        pair(f"{sign.lower()}mulfix_floor", w, ["%t = G_CONSTANT i4 2", *half, *small, f"%r = G_{sign}MULFIX %a, %b, 1"],
             ["%t = G_CONSTANT i4 2", *half, *small, "%m = G_MUL %a, %b", f"%r = {shift} %m, %o"], True)
        pair(f"{sign.lower()}mulfix_no_scale", w, ["%t = G_CONSTANT i4 2", *small, f"%r = G_{sign}MULFIX %a, %b, 1"],
             ["%t = G_CONSTANT i4 2", *small, "%r = G_MUL %a, %b"], False)
        # Truncation of the operands before the multiplication is not one of the permitted results.
        pair(f"{sign.lower()}mulfix_early_truncation", w, [f"%r = G_{sign}MULFIX %x, %y, 2"],
             [*half, f"%a = {shift} %x, %o", f"%b = {shift} %y, %o", "%r = G_MUL %a, %b"], False)
    return out
