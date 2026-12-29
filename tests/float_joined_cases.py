"""Shared MIR inputs for denormal arithmetic, value flags and repeated operands."""
from float_arith_cases import ONE, folded
from float_wide_cases import TWO


def self_compare(predicate, extend="G_OR"):
    """An IMPLICIT_DEF read twice by one comparison. In a mode both operands read the same site."""
    code = ["%0:vgpr_32(f32) = IMPLICIT_DEF", f"%1:_(i1) = G_FCMP floatpred({predicate}), %0(f32), %0",
            "%2:_(i32) = G_ZEXT %1(i1)"]
    if extend:
        code += ["%3:_(i32) = G_CONSTANT i32 0", f"%4:_(i32) = {extend} %2, %3"]
    return [*code, "$vgpr0 = COPY " + ("%4" if extend else "%2") + "(i32)"]


PRESERVE = "preservesign"
SHARED = {
    "one_read": (self_compare("oeq", "G_XOR"), self_compare("oeq"), True, PRESERVE),
    "one_read_wrong": (["%0:_(i32) = G_CONSTANT i32 0", "$vgpr0 = COPY %0(i32)"], self_compare("oeq", None), False, PRESERVE),
}


def repeated(vector, back):
    """One choice per register at the vector add, or across the two steps of FMAD."""
    ty = "<2 x f16>" if vector else "f32"
    op = "G_FADD %0, %0" if vector else "G_FMAD %0, %0, %0"
    result = "%1"
    code = [f"%0:vgpr_32({ty}) = IMPLICIT_DEF", f"%1:_({ty}) = {op}"]
    if vector:
        code.append(f"%4:_({ty}) = G_FREEZE %1")
        result = "%4"
    if back:
        code += [f"%2:_({ty}) = G_FNEG {result}", f"%3:_({ty}) = G_FNEG %2"]
        result = "%3"
    return [*code, f"$vgpr0 = COPY {result}({ty})"]


EXPANDED = {name + "_same": (repeated(vector, True), repeated(vector, False), True, PRESERVE)
            for name, vector in (("lanes", True), ("fmad", False))}
EXPANDED["lanes_wrong"] = (["%0:_(f16) = G_FCONSTANT half 0.000000e+00",
                             "%1:_(<2 x f16>) = G_BUILD_VECTOR %0(f16), %0(f16)", "$vgpr0 = COPY %1(<2 x f16>)"],
                            repeated(True, False), False, PRESERVE)
EXPANDED["fmad_shared_wrong"] = folded("", 0), repeated(False, False), False, PRESERVE
SHARED_FMAD = repeated(False, False), folded("", 0xbf800000), False
NORMAL = ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = G_FADD %0, %0", "$vgpr0 = COPY %1(f32)"]
FLAGGED = [line.replace("G_FADD", "nnan G_FADD") for line in NORMAL]
FLAGS = {"drop_nnan": (FLAGGED, NORMAL, True, PRESERVE), "assume_nnan": (NORMAL, FLAGGED, False, PRESERVE)}
FINITE = [line.replace("G_FADD", "ninf G_FADD") for line in NORMAL]
INFINITIES = {"drop_ninf": (FINITE, NORMAL, True, PRESERVE), "assume_ninf": (NORMAL, FINITE, False, PRESERVE)}


# A normal exact calculation and a wrong constant for each arithmetic family.
NUMBERS = {"G_FADD": (ONE, ONE), "G_FSUB": (0x40400000, ONE), "G_FMUL": (TWO, ONE), "G_FDIV": (TWO, ONE),
           "G_FSQRT": (0x40800000,), "G_FMA": (ONE, ONE, ONE), "G_FMAD": (ONE, ONE, ONE)}
ARITHMETIC = {op[2:].lower() + suffix: (folded(op, *args), folded("", result), want, PRESERVE)
              for op, args in NUMBERS.items() for suffix, result, want in (("_two", TWO, True), ("_wrong", ONE, False))}
# With IEEE inputs and a permitted output flush the product may be kept or flushed.
# Flushing it before adding -2^-127 permits a negative subnormal result. The final flush is independent.
PRODUCT = folded("G_FMAD", 0x00800000, 0x3F000000, 0x80400000)
ARITHMETIC["separate_roundings"] = PRODUCT, folded("", 0x80400000), True, "preservesign|ieee"
ARITHMETIC["wrong_rounding"] = PRODUCT, folded("", 0x00400000), False, "preservesign|ieee"
