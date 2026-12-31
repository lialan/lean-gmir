"""Check the rewrites that a fast-math flag permits, and the flags that the two sides keep, with fixed function pairs."""
import json
import os
import re
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
gm = ".lake/build/bin/gmir"
os.environ["GMIR_LLC"] = str(root / ".build/llvm/out/bin/llc")

HEAD = '''--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
  target triple = "amdgcn-amd-amdhsa"
'''
# The modes of the function attribute: the results, then the operands. The first part of the case name selects one.
MODES = {"": "", "flush": "preservesign|ieee", "zero": "preservesign|preservesign", "read": "ieee|preservesign"}
TAIL = "".join(f'  attributes #{at} = {{ {mode and f"denormal_fpenv({mode}) "}"target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }}\n'
               for at, mode in enumerate(MODES.values())) + "...\n"
P, L, R, N = "PROVED", "LICENSED", "REFUTED", "UNKNOWN"
REWRITES = "contract", "reassoc", "arcp", "afn"


def op(name, *args, flags="", to="r"):
    return f"%{to}:_(f32) = {flags + ' ' if flags else ''}G_{name} " + ", ".join(f"%{a}" for a in args)


def number(name, text):
    return f"%{name}:_(f32) = G_FCONSTANT float {text}"


def fused(flags="", args="xyz"):
    return [op("FMA", *args, flags=flags)]


def separate(product, total=None, name="FADD", args="mz"):
    return [op("FMUL", "x", "y", flags=product, to="m"), op(name, *args, flags=product if total is None else total)]


def inverse(flags="", args="xy", divide=None):
    """x * (1 / y)"""
    return [number("o", "1.000000e+00"), op("FDIV", "o", args[1], flags=flags if divide is None else divide, to="i"),
            op("FMUL", args[0], "i", flags=flags)]


C, A = "contract", "arcp"
THREE, THIRD = number("c", "3.000000e+00"), number("i", "0x3FD5555560000000")
UNIT, TENTH = number("o", "1.000000e+00"), number("t", "0x3FB99999A0000000")
HUNDREDTH = number("h", "0x3F847AE160000000")
PLAIN_PRODUCT = op("FMUL", "x", "y", to="m")
QUOTIENT, WRONG = [op("FDIV", "x", "y", flags=A)], [op("FDIV", "y", "x", flags="afn")]
NEGATED = op("FNEG", "z", to="n")

# Name: old side, new side, status, and the flags of the licence or a part of the reason.
CASES = {
    # The proof uses the flag of the old side. The new side can have the flag or not.
    "fuse": (separate(C), fused(C), L, [C]),
    "fuse_drop": (separate(C), fused(), L, [C]),
    "fuse_commuted": (separate(C, args="zm"), fused(), L, [C]),
    "fuse_subtract": (separate(C, name="FSUB"), [NEGATED, *fused(args="xyn")], L, [C]),
    "fuse_more_flags": (separate("nnan nsz contract"), fused("nnan nsz contract"), L, [C]),
    "reciprocal": (QUOTIENT, inverse(A), L, [A]),
    "reciprocal_drop": (QUOTIENT, inverse(), L, [A]),
    "reciprocal_constant": ([THREE, op("FDIV", "x", "c", flags=A)], [THIRD, op("FMUL", "x", "i")], L, [A]),
    # LLVM permits this rewrite in the two directions.
    "quotient": (inverse(A), QUOTIENT, L, [A]),
    "fuse_double": (separate(C), fused(C), L, [C]),
    "fuse_vector": (separate(C), fused(C), L, [C]),
    # Two rewrites in one function.
    "fuse_chain": ([op("FMUL", "x", "y", flags=C, to="m"), op("FADD", "m", "z", flags=C, to="s"), op("FMUL", "s", "y", flags=C, to="t"),
                    op("FADD", "t", "x", flags=C)], [op("FMA", "x", "y", "z", flags=C, to="s"), op("FMA", "s", "y", "x", flags=C)], L, [C]),
    # The fused result can be infinite if the two separate results are finite. Then ninf gives poison.
    "fuse_ninf": (separate("ninf contract"), fused("ninf contract"), R, None),
    # Each instruction of the expression needs the flag.
    "fuse_plain": (separate(""), fused(), R, None),
    "fuse_product": (separate(C, ""), fused(), R, None),
    "fuse_total": (separate("", C), fused(), R, None),
    "reciprocal_plain": ([op("FDIV", "x", "y")], inverse(), R, None),
    # The reverse of a contraction is not a contraction.
    "split": (fused(C), separate(C), R, None),
    # The flag does not permit these results.
    "fuse_wrong": (separate(C), fused(args="xzy"), R, None),
    "reciprocal_wrong": (QUOTIENT, inverse(args="yx"), R, None),
    # Each use of a product has its own fusion.
    "second_use": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="s"), op("FSUB", "s", "m")],
                   [PLAIN_PRODUCT, op("FMA", "x", "y", "z", to="s"), op("FSUB", "s", "m")], L, [C]),
    "second_use_wrong": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="s"), op("FSUB", "s", "m")],
                         [PLAIN_PRODUCT, op("FMA", "x", "z", "y", to="s"), op("FSUB", "s", "m")], R, None),
    # The old side has a permitted fusion, but no result depends on it.
    "dead_rewrite": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="d"), *fused()], fused(), P, "programVerified"),
    # The new side permits a rewrite that the old side does not permit.
    "contract_added": (separate(""), separate(C), R, None),
    "arcp_added": ([op("FDIV", "x", "y")], QUOTIENT, R, None),
}
# No rewrite is necessary, so the proof has no licence. A side with fewer flags is also a permitted form.
for flag in REWRITES:
    CASES[f"{flag}_kept"] = ([op("FADD", "x", "y", flags=flag), NEGATED], [op("FADD", "x", "y", flags=flag)], P, None)
    CASES[f"{flag}_dropped"] = ([op("FADD", "x", "y", flags=flag)], [op("FADD", "x", "y")], P, None)
    CASES[f"{flag}_new"] = ([op("FADD", "x", "y")], [op("FADD", "x", "y", flags=flag)], N,
                            f"each rewrite flag of the new G_FADD: {flag}")
CASES |= {
    # The change has its own proof, which does not use the flag.
    "independent": ([op("FNEG", "x", to="n"), op("FNEG", "n", to="m"), op("FADD", "m", "y", flags=C)], [op("FADD", "x", "y")], P, None),
    "subset": ([op("FMUL", "x", "y", flags="contract reassoc arcp")], [op("FMUL", "x", "y", flags="contract arcp")], P, None),
    "not_subset": ([op("FMUL", "x", "y", flags="contract")], [op("FMUL", "x", "y", flags="contract afn")], N,
                   "each rewrite flag of the new G_FMUL: contract afn"),
    # An approximate value is not known. The same operation has the same value.
    "approximate": ([op("FDIV", "x", "y", flags="afn"), NEGATED], [op("FDIV", "x", "y", flags="afn")], P, "opaqueVerified"),
    "approximate_other": ([op("FDIV", "x", "y", flags="afn")], WRONG, N, "value of an operation is not known: G_FDIV with the flag afn"),
    # The model does not have each permitted form of these old sides, so a difference is no counterexample.
    "divide_to_multiply": ([op("FDIV", "y", "z", flags=A, to="p"), op("FDIV", "x", "p", flags=A)],
                           [op("FDIV", "z", "y", flags=A, to="q"), op("FMUL", "x", "q", flags=A)], N, "the flag arcp of G_FDIV and G_FDIV"),
    "multiply_to_divide": ([op("FDIV", "z", "y", flags=A, to="q"), op("FMUL", "x", "q", flags=A)],
                           [op("FDIV", "y", "z", flags=A, to="p"), op("FDIV", "x", "p", flags=A)], N, "the flag arcp of G_FDIV and G_FMUL"),
    "two_reciprocals": ([number("o", "1.000000e+00"), THREE, number("b", "7.000000e+00"), op("FDIV", "o", "c", flags=A, to="i"),
                         op("FMUL", "b", "i", flags=A, to="d"), op("FDIV", "x", "d", flags=A)],
                        [THREE, number("b", "7.000000e+00"), op("FDIV", "c", "b", flags=A, to="q"), op("FMUL", "x", "q", flags=A)], N,
                        "other reciprocals of a constant"),
    "through_integer": ([*separate(C)[:1], "%i:_(i32) = G_BITCAST %m(f32)", "%w:_(i64) = G_ZEXT %i(i32)", "%t:_(i32) = G_TRUNC %w(i64)",
                         "%n:_(f32) = G_BITCAST %t(i32)", op("FADD", "n", "z", flags=C)], fused(C), N, "the flag contract of G_FMUL and G_FADD"),
    "through_negation": ([*separate(C)[:1], op("FNEG", "m", to="n"), op("FSUB", "z", "n", flags=C)], fused(C), N,
                         "the flag contract of G_FMUL and G_FSUB"),
    "through_product": ([number("o", "1.000000e+00"), *separate(C)[:1], op("FMUL", "m", "o", to="n"), op("FADD", "n", "z", flags=C)], fused(C), N,
                        "the flag contract of G_FMUL and G_FADD"),
    "three_products": ([op("FMUL", "x", "y", flags=C, to="m"), op("FMUL", "m", "z", flags=C)],
                       [op("FMUL", "y", "z", flags=C, to="m"), op("FMUL", "x", "m", flags=C)], N, "the flag contract of G_FMUL and G_FMUL"),
    "nsz_of_sum": (separate(C, "nsz contract"), [op("FMA", "x", "y", "z", flags="nsz contract")], N, "a part of the nsz flags"),
    "wrong_constant": ([THREE, op("FDIV", "x", "c", flags=A)], [THREE, op("FMUL", "x", "c")], N, "other reciprocals of a constant"),
    "constant_factor": ([THIRD, op("FMUL", "x", "i", flags=A)], [THREE, op("FDIV", "x", "c")], N, "by the reciprocal of a constant"),
    # A constant can be the value of a folded expression. The two steps of the first pair are the next two pairs.
    "constant_numerator": ([THIRD, op("FDIV", "i", "y", flags=A)], [UNIT, THREE, op("FDIV", "o", "y", to="p"), op("FDIV", "p", "c")], N,
                           "other quotients with the value of the constant"),
    "constant_numerator_product": ([THIRD, op("FDIV", "i", "y", flags=A)],
                                   [UNIT, THIRD, op("FDIV", "o", "y", flags=A, to="p"), op("FMUL", "i", "p", flags=A)], L, [A]),
    "constant_numerator_quotient": ([UNIT, THIRD, op("FDIV", "o", "y", flags=A, to="p"), op("FMUL", "i", "p", flags=A)],
                                    [UNIT, THREE, op("FDIV", "o", "y", to="p"), op("FDIV", "p", "c")], N, "the flag arcp of G_FDIV and G_FMUL"),
    "reciprocal_of_input": ([UNIT, op("FDIV", "o", "y", flags=A)], [UNIT, op("FDIV", "y", "o")], R, None),
    # The constant is the rounded product of 0.1 and 0.1.
    "constant_addend": ([HUNDREDTH, op("FADD", "h", "z", flags=C)], [TENTH, op("FMA", "t", "t", "z")], N, "a fusion with a constant product"),
    "constant_addend_fused": ([HUNDREDTH, *separate(C, args="mh")], [TENTH, PLAIN_PRODUCT, op("FMA", "t", "t", "m")], N,
                              "a fusion with a constant product"),
    "approximate_root": ([op("FSQRT", "x", flags="afn")], [op("FSQRT", "x")], N, "G_FSQRT"),
}


def chain(name, *steps, flags="reassoc"):
    """Each step is a result and two operands. An operation name in the step replaces the common one."""
    return [op(step[3] if len(step) > 3 else name, step[1], step[2], flags=flags, to=step[0]) for step in steps]


S = "reassoc"
LEFT, RIGHT = (("m", "x", "y"), ("r", "m", "z")), (("m", "y", "z"), ("r", "x", "m"))
LEFT4, PAIRS = (("m", "x", "y"), ("n", "m", "z"), ("r", "n", "v")), (("m", "x", "v"), ("n", "z", "y"), ("r", "m", "n"))
ONE, TWO, SUM = number("a", "1.000000e+00"), number("b", "2.000000e+00"), number("c", "3.000000e+00")
CASES |= {
    # Each grouping and each order of a chain of one operation is permitted.
    "reassociate": (chain("FADD", *LEFT), chain("FADD", *RIGHT), L, [S]),
    "reassociate_drop": (chain("FADD", *LEFT), chain("FADD", *RIGHT, flags=""), L, [S]),
    "reassociate_product": (chain("FMUL", *LEFT), chain("FMUL", *RIGHT), L, [S]),
    "reassociate_four": (chain("FADD", *LEFT4), chain("FADD", *PAIRS), L, [S]),
    "reassociate_four_back": (chain("FMUL", *PAIRS), chain("FMUL", *LEFT4), L, [S]),
    "reassociate_double": (chain("FADD", *LEFT), chain("FADD", *RIGHT), L, [S]),
    "reassociate_vector": (chain("FMUL", *LEFT), chain("FMUL", *RIGHT), L, [S]),
    # The example of the LLVM Language Reference.
    "reassociate_reference_double": ([op("FMUL", "x", "y", flags="contract reassoc", to="m"), op("FMUL", "m", "z", flags="contract reassoc arcp")],
                                     chain("FMUL", *RIGHT, flags="contract reassoc"), L, [S]),
    "reassociate_order": (chain("FADD", ("r", "x", "y")), chain("FADD", ("r", "y", "x")), L, [S]),
    "reassociate_cancel": ([*chain("FADD", ("m", "x", "y"), ("n", "m", "y", "FSUB")), op("FNEG", "n")], [op("FNEG", "x")], N, "the flag reassoc of G_F"),
    "reassociate_twice": (chain("FADD", ("r", "x", "x")), [TWO, *chain("FMUL", ("r", "x", "b"))], N, "the flag reassoc of G_FADD"),
    "reassociate_repeated": (chain("FADD", ("m", "x", "y"), ("r", "m", "x")), chain("FADD", ("m", "x", "x"), ("r", "m", "y")), L, [S]),
    "reassociate_subtract": (chain("FADD", ("m", "x", "y", "FSUB"), ("r", "m", "z")), chain("FADD", ("m", "x", "z"), ("r", "m", "y", "FSUB")), L, [S]),
    "reassociate_minus_minus": (chain("FSUB", ("m", "y", "z"), ("r", "x", "m")), chain("FSUB", ("m", "x", "z", "FADD"), ("r", "m", "y")), L, [S]),
    # The new side has the rounded sum of the two constants.
    "reassociate_constants": ([ONE, TWO, *chain("FADD", ("m", "x", "a"), ("r", "m", "b"))], [SUM, *chain("FADD", ("r", "x", "c"))], L, [S]),
    # The other flags: a new operation keeps a rewrite flag or nsz only if each old operation has it.
    "reassociate_flags": (chain("FADD", *LEFT, flags="nsz contract reassoc"), chain("FADD", *RIGHT, flags="nsz contract reassoc"), L, [S]),
    "reassociate_new_flag": (chain("FADD", *LEFT), chain("FADD", *RIGHT, flags="contract reassoc"), N, "contract reassoc"),
    "reassociate_new_nsz": ([*chain("FADD", LEFT[0]), *chain("FADD", LEFT[1], flags="nsz reassoc")], chain("FADD", *RIGHT, flags="nsz reassoc"), N,
                            "the flag reassoc of G_FADD"),
    "reassociate_drop_nnan": (chain("FADD", *LEFT, flags="nnan ninf reassoc"), chain("FADD", *RIGHT), L, [S]),
    # The sum of y and z can be infinite if the two old sums are finite.
    "reassociate_keep_ninf": (chain("FADD", *LEFT, flags="ninf reassoc"), chain("FADD", *RIGHT, flags="ninf reassoc"), N,
                              "the flag reassoc of G_FADD"),
    "reassociate_and_fuse": ([op("FMUL", "x", "y", flags="contract reassoc", to="m"), *chain("FADD", ("n", "m", "z"), ("r", "n", "v"), flags="contract reassoc")],
                             [*chain("FADD", ("s", "z", "v")), op("FMA", "x", "y", "s")], L, [C, S]),
    # Each instruction of the chain needs the flag, and the new side must have the same operands.
    "reassociate_part": ([op("FADD", "x", "y", to="m"), op("FADD", "m", "z", flags=S)], chain("FADD", *RIGHT, flags=""), N, "the flag reassoc of G_FADD"),
    "reassociate_top": ([op("FADD", "x", "y", flags=S, to="m"), op("FADD", "m", "z")], chain("FADD", *RIGHT, flags=""), N, "the flag reassoc of G_FADD"),
    "reassociate_operand": (chain("FADD", *LEFT), chain("FADD", ("m", "y", "z"), ("r", "y", "m")), N, "the flag reassoc of G_FADD"),
    "reassociate_sign": (chain("FADD", *LEFT), chain("FADD", ("m", "y", "z", "FSUB"), ("r", "x", "m")), N, "the flag reassoc of G_FADD"),
    "reassociate_mixed": (chain("FADD", ("m", "x", "y", "FMUL"), ("r", "m", "z")), chain("FADD", ("m", "y", "z"), ("r", "x", "m", "FMUL")), N, "the flag reassoc of G_F"),
    "reassociate_distribute": (chain("FADD", ("m", "x", "z", "FMUL"), ("n", "y", "z", "FMUL"), ("r", "m", "n")),
                               chain("FADD", ("m", "x", "y"), ("r", "m", "z", "FMUL")), N, "the flag reassoc of G_F"),
}
UNIT_OUT, OUT = number("w", "1.000000e+00"), "$vgpr0 = COPY %w(f32)"
CASES |= {
    # The input %x and an output have the same physical register. The value of the output is not the value of %x.
    "register_product": ([op("FMUL", "y", "z", flags=C, to="w"), op("FADD", "x", "v", flags=C), OUT],
                         [op("FMUL", "y", "z", to="w"), op("FMA", "y", "z", "v"), OUT], R, None),
    "register_one": ([UNIT_OUT, op("FDIV", "x", "z", flags=A, to="i"), op("FMUL", "y", "i", flags=A), OUT],
                     [UNIT_OUT, op("FDIV", "y", "z"), OUT], N, "the flag arcp of G_FDIV and G_FMUL"),
    "register_reciprocal": ([UNIT_OUT, op("FDIV", "x", "z", flags=A), OUT],
                            [UNIT_OUT, op("FDIV", "w", "z", to="i"), op("FMUL", "x", "i"), OUT], L, [A]),
    "register_reassociate": ([*chain("FADD", *LEFT), "$vgpr0 = COPY %r(f32)"], [*chain("FADD", *RIGHT, flags=""), "$vgpr0 = COPY %r(f32)"], L, [S]),
    "register_two_uses": ([*chain("FADD", ("w", "x", "y"), ("r", "w", "z")), OUT],
                          [*chain("FADD", ("w", "x", "y"), ("m", "y", "z"), ("r", "x", "m"), flags=""), OUT], L, [S]),
    "register_back": ([op("FADD", "x", "y", flags=C), "$vgpr0 = COPY %x(f32)"], [op("FADD", "x", "y"), "$vgpr0 = COPY %x(f32)"], P, None),
}
BY_ONE = [UNIT, op("FDIV", "y", "o", to="p"), op("FDIV", "x", "p")]
TWO_FORMS = [UNIT, op("FDIV", "x", "y", to="p"), op("FDIV", "o", "y", to="i"), op("FMUL", "x", "i", to="q")]
CASES |= {
    # A division by 1 changes a subnormal value if the function flushes only results.
    "flush_by_one": (QUOTIENT, BY_ONE, N, "the flag arcp of G_FDIV permits a rewrite that has no model in this denormal mode"),
    "flush_product_by_one": (inverse(A), BY_ONE, N, "the flag arcp of G_FDIV permits a rewrite that has no model in this denormal mode"),
    "flush_reciprocal": (QUOTIENT, inverse(), L, [A]),
    "flush_fuse": (separate(C), fused(), L, [C]),
    "flush_fuse_wrong": (separate(C), fused(args="xzy"), R, None),
    "zero_reciprocal": (QUOTIENT, inverse(), L, [A]),
    # 1 * (1 / y) is a rewrite of 1 / y. A product reads a subnormal operand as zero.
    "read_by_one": ([UNIT, op("FDIV", "o", "y", flags=A)], [UNIT, op("FDIV", "o", "y", to="i"), op("FMUL", "o", "i")], N,
                    "has no model in this denormal mode"),
    "reciprocal_zero_sign": ([UNIT, op("FDIV", "o", "y", flags="nsz arcp")], [UNIT, op("FDIV", "y", "o")], N, "together with nsz"),
    # Two uses of one value can get two different rewrites.
    "two_uses": ([op("FDIV", "x", "y", flags=A, to="m"), op("FSUB", "m", "m")], [*TWO_FORMS, op("FSUB", "p", "q")], N,
                 "the flag arcp of G_FDIV permits a different rewrite for each use"),
    "two_uses_later": ([op("FDIV", "x", "y", flags=A, to="m"), op("FADD", "m", "z", to="n"), op("FSUB", "n", "n")],
                       [*TWO_FORMS, op("FADD", "p", "z", to="m"), op("FADD", "q", "z", to="n"), op("FSUB", "m", "n")], N,
                       "the flag arcp of G_FDIV permits a different rewrite for each use"),
    "two_uses_fused": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="s"), op("FSUB", "s", "s")],
                       [PLAIN_PRODUCT, op("FADD", "m", "z", to="s"), op("FMA", "x", "y", "z", to="t"), op("FSUB", "s", "t")], N,
                       "the flag contract of G_FADD permits a different rewrite for each use"),
}
EQUIV = {
    # Forward and reverse status, and the status of the two directions together.
    "quotient": (QUOTIENT, inverse(A), L, L, L),
    "kept": ([op("FADD", "x", "y", flags=C), NEGATED], [op("FADD", "x", "y", flags=C)], P, P, P),
    "fuse": (separate(C), fused(C), L, R, R),
    "reassociate": (*CASES["reassociate"][:2], L, L, L),
}


def body(name, lines):
    """The function reads only the inputs that it uses. The name of the case can select a type with 64 bits."""
    ty = "f64" if name.endswith("_double") else "<2 x f32>" if name.endswith("_vector") else "f32"

    def register(at):
        return f"$vgpr{at}" if ty == "f32" else f"$vgpr{2 * at}_vgpr{2 * at + 1}"

    used = set(re.findall(r"%(\w+)", " ".join(lines)))
    entry = [f"%{x}:_({ty}) = COPY {register(at)}" for at, x in enumerate("xyzv") if x in used]
    return ["bb.0:", "liveins: " + ", ".join(f"$vgpr{i}" for i in range(8)), *entry, *(line.replace("(f32)", f"({ty})") for line in lines),
            f"{register(16)} = COPY %r({ty})",
            "S_ENDPGM 0, " + "implicit $vgpr0, " * any(line.startswith("$vgpr0 =") for line in lines) + f"implicit {register(16)}"]


def module(cases, side):
    modes = {name: name.split("_")[0] if name.split("_")[0] in MODES else "" for name in cases}
    names = "".join(f"  define void @{name}() #{list(MODES).index(mode)} {{\n    unreachable\n  }}\n" for name, mode in modes.items())

    def machine(mode):
        """The same mode for the machine function."""
        parts = zip(("output", "input"), MODES[mode].split("|"))
        lines = [f"    {kind}-{part}-denormals: false\n" for part, value in parts for kind in ("fp32", "fp64-fp16") if value == "preservesign"]
        return "machineFunctionInfo:\n  mode:\n" + "".join(lines) if lines else ""

    functions = "".join(f"---\nname: {name}\ntracksRegLiveness: true\n{machine(modes[name])}body: |\n" +
                        "".join(("  " if line.startswith("bb.") else "    ") + line + "\n" for line in body(name, case[side])) + "...\n"
                        for name, case in cases.items())
    return HEAD + names + TAIL + functions


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return json.loads(result.stdout) if result.stdout else result.stderr


def compare(directory, cases, code, *options):
    paths = []
    for side in range(2):
        path = Path(f"{directory}-{side}.mir")
        path.write_text(module(cases, side))
        paths.append(path)
    report = run("diff", *paths, *options, "--strict-ci", "--no-cache", "--output", directory, code=code)
    rows = report["runs"][0]["functions"]
    assert rows.keys() == cases.keys(), rows.keys()
    return rows, report["summary"]


def decided(name, row, status, detail):
    assert row["status"] == status, (name, row)
    assert ("licence" in row, "witness" in row, "claim" in row) == (status == L, status == R, status != N), (name, row)
    if status == L:
        assert row["licence"] == {"flags": detail} and row["conclusion"] == "licensed_refinement", (name, row)
    elif status == N:
        assert detail in row["reason"], (name, row)
    elif detail:
        assert row["theorem"] == detail, (name, row)


def rewrite(name, old, new):
    text = "inputs %x:_(f32), %y:_(f32), %z:_(f32)\n" + "\n".join([*old, "ret %r", "=>", *new, "ret %r"]) + "\n"
    return text.replace("i32", "i16").replace("i64", "i32").replace("f32", "f16") if name in HALF else text


def rejected(directory, name, change, message):
    path = Path(directory) / name
    saved = path.read_text()
    changed = change(saved)
    assert changed != saved, name
    path.write_text(changed)
    error = run("replay", "--strict", "--evidence", directory, code=2)
    path.write_text(saved)
    assert message in error, error


# Claims that a wrong driver could write. The second expression and the new side agree, but no flag permits the expression.
FORGED = [
    # Another operand order.
    ("only", [(".wide (.fma .single) 131072 0 1 2", ".wide (.fma .single) 131072 0 2 1"),
              (".wide (.fma .single) 8192 0 1 2", ".wide (.fma .single) 8192 0 2 1")]),
    ("regrouped", [(".arith .add .single 131074 0 65536", ".arith .add .single 131074 1 65536"),
                   (".arith .add .single 8194 0 3", ".arith .add .single 8194 1 3"), (".same 6 [(0,0)", ".same 6 [(1,1)")]),
    # One instruction does not have the flag.
    ("only", [('"G_FMUL",[.contract]', '"G_FMUL",[]')]),
    ("inverse", [('"G_FDIV",[.arcp]⟩ .single) 8193 8192', '"G_FDIV",[.contract]⟩ .single) 8193 8192')]),
    ("regrouped", [('"G_FADD",[.reassoc]⟩ .single) 8193 8192', '"G_FADD",[.contract]⟩ .single) 8193 8192')]),
    # The numerator is 2.
    ("inverse", [("0x3F800000", "0x40000000"), ("0x3f800000", "0x40000000")]),
    # The function returns another value.
    ("only", [("131073) (.input (n:=32) 8195)⟩),\n.base (.det ⟨32,3145736, (.input (n:=32) 4)", "131073) (.input (n:=32) 8195)⟩),\n.base (.det ⟨32,3145736, (.input (n:=32) 2)"),
              (".base (.det ⟨32,3145736, (.input (n:=32) 3)", ".base (.det ⟨32,3145736, (.input (n:=32) 2)"), (",.copy 8193])]", ",.copy 1048578])]")]),
    # The second expression is not in the list, or it has another flag.
    ("only", [(".site .contract true", ".new")]),
    ("only", [(".site .contract true", ".keep")]),
    ("regrouped", [(".site .reassoc true", ".keep")]),
    ("only", [(".site .contract true", ".site .arcp true"), ("Extends [.contract]", "Extends [.arcp]"), ("Licensed [.contract]", "Licensed [.arcp]")]),
]


def lean(directory, changes, accepted):
    text = Path(directory, "claim-0.lean").read_text()
    for before, after in changes:
        assert before in text, (directory, before)
        text = text.replace(before, after)
    path = Path("forged.lean").resolve()
    path.write_text(text)
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=root, capture_output=True, text=True)
    assert (result.returncode == 0 and "KERNEL_CHECKED" in result.stdout) == accepted, (directory, changes, result.stdout[-2000:])
    assert accepted or "rewritesPermitted" in text and "extendsOK" in result.stdout or "original" in result.stdout, (changes, result.stdout[-2000:])


# The rewrite path has no model of these flags. Its fallback gives the answer of the functions. A function of the fallback has no
# G_FCONSTANT.
FILES = {name: CASES[name] for name in ("fuse", "split", "contract_dropped", "contract_new", "reassociate")}
HALF = "fuse_product", "multiply_to_divide", "through_integer", "through_negation", "fuse_commuted"
FILES |= {name: CASES[name] for name in HALF}
FILES["reciprocal"] = (QUOTIENT, ["%k:_(i32) = G_CONSTANT i32 1065353216", "%o:_(f32) = G_BITCAST %k(i32)", *inverse(A)[1:]], L, [A])

if __name__ == "__main__" and sys.argv[1] == "prove":
    rows, summary = compare("licence", CASES, 4, "--forward")
    for name, (_, _, status, detail) in CASES.items():
        decided(name, rows[name], status, detail)
    count = [case[2] for case in CASES.values()].count
    assert (summary["proven"], summary["licensed"], summary["refuted"], summary["unknown"]) == tuple(map(count, (P, L, R, N))), summary
    # The verdict of a report is also different from the verdict of a plain proof.
    _, summary = compare("only", {"fuse": CASES["fuse"]}, 8, "--forward")
    assert summary["verdict"] == L and summary["proven"] == 0, summary
    _, summary = compare("mixed", {name: CASES[name] for name in ("fuse", "contract_kept")}, 8, "--forward")
    assert summary["verdict"] == L and summary["proven"] == 1, summary
    compare("regrouped", {"reassociate": CASES["reassociate"]}, 8, "--forward")
    compare("inverse", {"reciprocal_drop": CASES["reciprocal_drop"]}, 8, "--forward")
    for directory in ("only", "regrouped", "inverse"):
        lean(directory, [], True)
    for directory, changes in FORGED:
        lean(directory, changes, False)
    result = subprocess.run(["lake", "env", "lean", str(root / "mir-infra/tests/licence-claims.lean")], cwd=root, capture_output=True, text=True)
    assert result.returncode == 0 and "LICENCE_CLAIMS_CHECKED" in result.stdout, result.stdout
    _, summary = compare("partial", {name: CASES[name] for name in ("fuse", "not_subset")}, 6, "--forward")
    assert summary["verdict"] == "PARTIAL", summary
    rows, _ = compare("both", EQUIV, 4)
    for name, (_, _, forward, reverse, status) in EQUIV.items():
        row = rows[name]
        assert (row["forwardStatus"], row["reverse"]["status"], row["status"]) == (forward, reverse, status), (name, row)
        assert ("licence" in row, "licence" in row["reverse"]) == (forward == L, reverse == L), (name, row)
        if status != R:
            assert row["conclusion"] == ("licensed_equivalence" if status == L else "behavioral_equivalence"), (name, row)
    for name, (old, new, _, _) in FILES.items():
        Path(f"file-{name}.mir").write_text(rewrite(name, old, new))
    report = run("verify", *(f"file-{name}.mir" for name in FILES), "--strict-ci", "--output", "files", code=4)
    for (name, (_, _, status, detail)), row in zip(FILES.items(), report["results"], strict=True):
        assert row["status"] == status, (name, row)
        if status == N:
            assert detail in row["reason"] and "replay" not in row, (name, row)
            continue
        assert row["path"] == "function" and row["replay"] == "ACCEPTED", (name, row)
        assert row.get("licence") == ({"flags": detail} if status == L else None), (name, row)

if __name__ == "__main__" and sys.argv[1] == "replay":
    for directory in ("licence", "only", "regrouped", "mixed", "partial", "both", "files"):
        assert run("replay", "--strict", "--evidence", directory, code=0)["status"] == "ACCEPTED", directory
    # A changed answer, a changed flag, a changed theorem and a changed input have no acceptance.
    rejected("only", "report.json", lambda text: text.replace('"LICENSED"', '"PROVED"'), "mismatch")
    rejected("only", "report.json", lambda text: text.replace('"flags":["contract"]', '"flags":["arcp"]'), "mismatch")
    rejected("only", "claim-0.lean", lambda text: text.replace("Licensed [.contract]", "Licensed [.contract,.arcp]"), "missing witness")
    rejected("only", "right.mir", lambda text: text.replace("G_FMA %x, %y, %z", "G_FMA %x, %z, %y"), "mismatch")
    rejected("regrouped", "report.json", lambda text: text.replace('"flags":["reassoc"]', '"flags":["contract"]'), "mismatch")
    rejected("regrouped", "claim-0.lean", lambda text: text.replace(".site .reassoc true", ".site .reassoc false"), "missing witness")
    rejected("regrouped", "right.mir", lambda text: text.replace("G_FADD %y, %z", "G_FADD %y, %x"), "mismatch")
