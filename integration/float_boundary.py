"""The floating-point operations without a model, and why (Phase 2.9, section E). Classification and refusal only.

Source: LangRef.md at the model pin, and integration/opcodes.txt for the names. A class is not a semantics: a function
with one of these operations gets no verdict from its value. No accuracy limit and no sample of a device is used.

    approximate   The text gives no accuracy limit, or permits "a less accurate calculation" with `afn`. float_env.py names the
                  gap of the opcodes and of some intrinsics
    strict        The result depends on a rounding mode or an exception state that the instruction names
    environment   The operation reads or writes the floating-point environment
    exact         The text defines one value, and no stage has modeled it yet
    vector        A reduction. region_float_lanes.py has only the operations on each lane
    memory        An atomic operation, or a conversion in memory that region_float_access.py does not divide
    target        An AMDGPU operation with rules of its own

This module imports only float_env.py.
"""
import re

import float_env


def names(prefix, text):
    return [prefix + n for n in text.split()]


CLASSES = {
    "approximate": [
        *sorted(float_env.APPROXIMATE), "G_AMDGPU_RCP_IFLAG",
        *names("llvm.amdgcn.", "rcp rcp.legacy rsq rsq.legacy rsq.clamp sqrt sin cos exp2 log log.clamp tanh fdiv.fast")],
    "strict": [
        *names("G_STRICT_", "FADD FSUB FMUL FDIV FREM FMA FSQRT FLDEXP FCMP FCMPS"), "G_INTRINSIC_FPTRUNC_ROUND"],
    "environment": names("G_", "GET_FPENV SET_FPENV RESET_FPENV GET_FPMODE SET_FPMODE RESET_FPMODE GET_ROUNDING SET_ROUNDING"),
    "exact": [
        *names("G_F", "REM LDEXP FREXP MODF CEIL FLOOR NEARBYINT RINT"),
        *names("G_INTRINSIC_", "TRUNC ROUND ROUNDEVEN LRINT LLRINT"), "G_LROUND", "G_LLROUND"],
    "vector": names("G_VECREDUCE_", "FADD FMUL FMAX FMIN FMAXIMUM FMINIMUM FMAXIMUMNUM FMINIMUMNUM SEQ_FADD SEQ_FMUL"),
    "memory": [
        *names("G_ATOMICRMW_", "FADD FSUB FMAX FMIN FMAXIMUM FMINIMUM FMAXIMUMNUM FMINIMUMNUM"), "G_FPEXTLOAD", "G_FPTRUNCSTORE"],
    "target": [
        *names("G_AMDGPU_", "CLAMP FMED3 FMAX3 FMIN3 FMAXIMUM3 FMINIMUM3 FMAX_LEGACY FMIN_LEGACY CVT_F32_UBYTE0 CVT_F32_UBYTE1 "
                            "CVT_F32_UBYTE2 CVT_F32_UBYTE3"),
        *names("llvm.amdgcn.", "div.scale div.fmas div.fixup trig.preop fract frexp.mant frexp.exp class fmul.legacy fma.legacy")],
}
CLASS = {name: kind for kind, found in CLASSES.items() for name in found}
INTRINSIC = re.compile(r"intrinsic\(@(llvm\.[\w.]+)\)")


def operation(key):
    """The name of the operation in an `opKey`: the opcode, or the intrinsic."""
    found = INTRINSIC.search(key)
    return found[1] if found else key.partition(" ")[0]


def reason(key):
    """The reason of the refusal. An operation without a class has only its name."""
    name = operation(key)
    return f"fp-boundary: {name} ({CLASS[name]})" if name in CLASS else f"fp-operand: {name}"


def found(*graphs):
    """name -> class, for the operations of the graphs that have a class. `gmir diff` reports it."""
    seen = {operation(ins["opKey"]) for graph in graphs for ins in graph["instrs"]}
    return {name: CLASS[name] for name in sorted(seen & CLASS.keys())}


__all__ = ["CLASS", "CLASSES", "found", "operation", "reason"]
