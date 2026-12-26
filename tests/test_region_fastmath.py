"""Fast-math flags, poison and refusal (Phase 2.9, 29C08 to 29C15), and the branch fact of 29C07.

test_fastmath.py has the acceptance cases of the ledger. This module has more pairs and forms (region_fastmath_cases.py).
`Meaning` compares each value flag on each operation with the sentences of LangRef.md, which `reference` states a second
time with the numbers of the host. `Execution` runs the pairs. `Import` tests each pair of an operation and a flag, and the
refusals. `Boundary` tests the classes of section E, and `Ledger` the names in flag_ledger.py.
`Production` runs `gmir diff` and strict replay. `Lean` checks the theorems of RegionTripFact.lean about complete functions and
compares their programs with the import.
"""
import importlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import dependencies
import float_boundary
import float_env
import float_flags
import region_float as rf
from convert_cases import GUARDED
import fastmath_cases as fm
from flag_ledger import AXIOM_LISTS, CONVERSIONS, LEDGER, MINIMUM, UNDECIDED
from arith_site_cases import test as compare
from region_choice import refines
from explicit_semantics import behaviors
from region_compose import reads
from region_fastmath_cases import CHOICES, GAPS, LICENCES, LOST, PAIRS, THREE_LOOSE, binary, cmp, literal, separate, three
from region_float import Env, Unsupported
from region_program import Program, location, target
from region_replay import project
from test_float_sites import AXIOMS, ENVS, host
from test_regions import gmir

if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

ROOT = Path(__file__).resolve().parents[1]
ZERO, MINUS, ONE, PINF, MINF, QUIET, SIGNALING = 0, 1 << 31, 0x3F800000, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001


def program(lines):
    return rf.program_of(fx.module({"f": lines}), "f")


def holes(p):
    """[(operation, its rewrite flags, the flags that permit a rewrite in this function)] in the order of the program. The last
    flags are those of the FP_REWRITE that the operand of the hole can select."""
    found = []
    for insts, _ in p.blocks:
        made = {target(i): i for i in insts}
        for i in insts:
            if i[0] == "hole":
                _, op, flags, _, w, _, src = i
                select = made[w, src]
                other = made.get(reads(select)[1]) if type(select[0]) is int and select[2][:2] == ("op", "G_SELECT") else None
                found.append((op, flags.split(","), other[1].split(",") if other and other[0] == "rewrite" else []))
    return found


def production(lines, **kw):
    """The program of the production path, or `Unsupported`."""
    return Program(project(fx.module({"f": lines}, **kw), "f", "old")[2].doc)


def entry(*values):
    """`$vgpr0`, `$vgpr1` and `$vgpr2`, and the same bits as 64-bit registers."""
    found = {(32, location(f"$vgpr{k}")): v for k, v in enumerate(values)}
    for k in range(0, len(values) - 1, 2):
        found[64, location(f"$vgpr{k}_vgpr{k + 1}")] = values[k] | values[k + 1] << 32
    return found


def outcomes(p, *values, env=Env()):
    """The set of results of a function with one output."""
    found = set()
    for kind, _, ((_, _, value),) in behaviors(p.at(env), entry(*values)):
        assert kind == "returns", kind
        found.add(value)
    return found


# One instruction for each key of `LEGAL`: the operation, and the types of the operands and the result.
FORMS = {
    **{k: (f"{k} %0, %1", "ff", "f32") for k in ("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV", *float_flags.EXTREMA)},
    **{k: (f"{k} %0", "f", "f32") for k in ("G_FNEG", "G_FABS", "G_FSQRT", "G_FCANONICALIZE", *float_flags.ROUNDING)},
    **{k: (f"{k} %0, %1, %2", "fff", "f32") for k in ("G_FMA", "G_FMAD")},
    "G_FCOPYSIGN": ("G_FCOPYSIGN %0, %1(f32)", "ff", "f32"),
    "G_FPEXT": ("G_FPEXT %0(f32)", "f", "f64"),
    "G_FPTRUNC": ("G_FPTRUNC %0(f32)", "f", "f16"),
    "G_FCMP": ("G_FCMP floatpred(ole), %0(f32), %1", "ff", "i1"),
    "G_SELECT": ("G_SELECT %5(i1), %0, %1", "ff", "f32"),
    "G_SITOFP": ("G_SITOFP %0(i32)", "i", "f16"),
    "G_UITOFP": ("G_UITOFP %0(i32)", "i", "f16"),
}


def form(key, flags=""):
    """A function with one instruction `key`. The condition of G_SELECT is true."""
    text, operands, out = FORMS[key]
    lines = [f"%{k}:_({'f32' if t == 'f' else 'i32'}) = COPY $vgpr{k}" for k, t in enumerate(operands)]
    lines += ["%5:_(i1) = G_CONSTANT i1 true"] if key == "G_SELECT" else []
    lines.append(f"%6:_({out}) = {flags}{text}")
    if out == "f32":
        return [*lines, "$vgpr0 = COPY %6(f32)"]
    if out == "f64":
        return [*lines, "$vgpr2_vgpr3 = COPY %6(f64)"]  # `$vgpr0_vgpr1` is an alias of the argument
    return [*lines, f"%7:_(i32) = G_ZEXT %6({out})", "$vgpr0 = COPY %7(i32)"]


class Meaning(unittest.TestCase):
    """Each value flag on each operation with a stated meaning, against the text of the pin."""

    def operands(self, key, flag):
        """One regression for the defining condition of each flag."""
        if FORMS[key][1] == "i":
            return ({"nneg": MINUS, "ninf": 65520, "nnan": 1, "nsz": 0}[flag],)
        n = len(FORMS[key][1])
        if flag != "nsz":
            return (QUIET if flag == "nnan" else PINF,) + (ONE,) * (n - 1)
        if key == "G_FDIV":
            return ZERO, ONE
        if key in float_flags.EXTREMA:
            return ZERO, MINUS
        if key == "G_FCOPYSIGN":
            return ONE, MINUS
        return (ZERO,) * n

    def number(self, ty, bits):
        return host(rf.FORMATS[ty], bits)

    def flips(self, key, xs):
        """The operand lists that `nsz` permits."""
        found = [()]
        for x, t in zip(xs, FORMS[key][1], strict=True):
            both = (x, x ^ MINUS) if t == "f" and self.number("f32", x) == 0 else (x,)
            found = [(*y, z) for y in found for z in both]
        return found

    def reference(self, key, flag, plain, xs):
        """LangRef.md, "Fast-Math Flags", from the results without a flag."""
        out = FORMS[key][2]
        results = plain(*xs)
        if flag == "nsz":
            if key in float_flags.EXTREMA:
                return set(xs) if set(xs) <= {ZERO, MINUS} else results
            if FORMS[key][1] == "i":
                return results | ({r ^ 0x8000 for r in results if r & 0x7FFF == 0})
            return set().union(*(plain(*y) for y in self.flips(key, xs)))
        if flag == "nneg":
            return {"poison"} if xs[0] >> 31 else results
        bad = math.isnan if flag == "nnan" else math.isinf
        if key != "G_SELECT" and FORMS[key][1] != "i" and any(bad(self.number("f32", x)) for x in xs):
            return {"poison"}
        return {"poison" if out != "i1" and bad(self.number(out, r)) else r for r in results}

    def check(self, keys):
        for key in keys:
            old = program(form(key))

            def plain(*ys):
                return outcomes(old, *self.arguments(key, ys))

            for flag in (f for f in float_flags.VALUE if f in float_flags.LEGAL[key]):
                new = program(form(key, flag + " "))
                xs = self.operands(key, flag)
                want = self.reference(key, flag, plain, xs)
                self.assertEqual(outcomes(new, *self.arguments(key, xs)), want, (key, flag, *map(hex, xs)))
                # The flag has an effect somewhere, so it was not dropped. A comparison ignores `nsz`. The sign of a
                # zero operand has no effect on G_FABS, and G_SITOFP and G_UITOFP of a number have no NaN.
                without = (key, flag) in (("G_FCMP", "nsz"), ("G_FABS", "nsz"), ("G_SITOFP", "nnan"), ("G_UITOFP", "nnan"))
                self.assertEqual(want == plain(*xs), without, (key, flag))

    def arguments(self, key, xs):
        return (*xs, *(0,) * (4 - len(xs)))

    def test_arithmetic(self):
        self.check(("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV", "G_FSQRT", *float_flags.ROUNDING))

    def test_fused(self):
        self.check(("G_FMA",))

    def test_signs_conversions_and_choice(self):
        self.check(("G_FNEG", "G_FABS", *float_flags.INTEGERS, "G_FCOPYSIGN", "G_FPEXT", "G_FPTRUNC", "G_FCANONICALIZE",
                    "G_FCMP", "G_SELECT"))

    def test_extrema(self):
        self.check(float_flags.EXTREMA)

    def test_each_operation_has_a_form(self):
        self.assertEqual(FORMS.keys(), float_flags.LEGAL.keys())


class Execution(unittest.TestCase):
    def test_choices(self):
        for name, (old, new, expected, witness) in CHOICES.items():
            sides = program(old), program(new)
            x = MINUS if witness is None else witness
            for env in ENVS:
                with self.subTest(name=name, env=env):
                    self.assertEqual(refines(*(behaviors(p.at(env), entry(x, ZERO, 0)) for p in sides)), expected)

    def test_a_rewrite_does_not_move_a_value_flag(self):
        """A value flag tests the original value. No permitted value is poison here, so a flag on the new instruction is wrong."""
        for name, xs in LOST.items():
            old, new, _ = LICENCES[name]
            for env in ENVS:
                with self.subTest(name=name, env=env):
                    permitted = outcomes(program(old), *xs, env=env) | outcomes(program(new), *xs, env=env)
                    self.assertNotIn("poison", permitted)
                    self.assertEqual(outcomes(program(LICENCES[name + "_moved"][1]), *xs, env=env), {"poison"})

    def test_pairs(self):
        """Check each flag at its defining class or at the conversion overflow."""
        for name, (old, new, expected) in PAIRS.items():
            if name.startswith("ninf_convert"):
                x, y = 65520, ZERO
            elif name in ("ninf_test_without", "ninf_add", "both_replaced", "one_finite"):
                x, y = PINF, ZERO
            elif name == "nneg_signed_without":
                x, y = MINUS, ZERO
            elif name == "nnan_abs_add_f64":
                x, y = ZERO, 0x7FF80000
            elif name == "nnan_copysign_add":
                x, y = ONE, QUIET
            elif name.startswith("nnan_bf16"):
                x, y = 0x7F81, ZERO
            else:
                x, y = QUIET, 1
            with self.subTest(name=name):
                states = entry(x, y, y, x)
                self.assertEqual(refines(*(behaviors(program(side), states) for side in (old, new))), expected is not False)


class Import(unittest.TestCase):
    def gap(self, lines, reason):
        with self.assertRaisesRegex(Unsupported, reason):
            program(lines)
        with self.assertRaises(Unsupported):
            production(lines)

    def test_gaps(self):
        for name, (lines, reason) in GAPS.items():
            with self.subTest(name=name):
                self.gap(lines, reason)

    def test_a_second_calculation_with_a_choice_is_a_gap(self):
        """The NaN of the second sum has a free sign, so no other sum can read a second calculation of it."""
        self.gap(THREE_LOOSE, "fp-flags: a second calculation of G_FADD reads another choice")

    def test_each_flag_is_modeled_or_a_gap(self):
        """No pair of an operation and a flag loses the flag."""
        for key in FORMS:
            plain = program(form(key)).echo()
            for flag in (*float_flags.FAST, "nneg", "nofpexcept", "nuw"):
                with self.subTest(key=key, flag=flag):
                    lines = form(key, flag + " ")
                    if flag not in float_flags.LEGAL[key]:
                        self.gap(lines, "fp-flags")
                        continue
                    p = program(lines)
                    if flag in float_flags.WITHOUT_EFFECT.get(key, ()):
                        self.assertEqual((p.echo(), holes(p)), (plain, []))
                    else:
                        self.assertNotEqual(p.echo(), plain)
                        # `arcp` on one division has a rewritten form too, and the form keeps the flag. The last hole is the operation.
                        found = [h[:2] for h in holes(p)]
                        self.assertEqual(found[-1:], [(key, [flag])] if flag in float_flags.REWRITE else [])
                        self.assertEqual(found[:-1], [("G_FMUL", [flag])] if (key, flag) == ("G_FDIV", "arcp") else [])

    def test_fast_is_the_seven_flags(self):
        """LangRef.md: `fast` "imparts no additional semantics". MIR prints the flags one by one."""
        self.assertEqual(set(fm.FAST.split()), set(float_flags.FAST))
        (_, flags, _), = holes(program(binary(fm.FAST + "G_FADD", "COPY $vgpr0", "COPY $vgpr1")))
        self.assertEqual(flags, list(float_flags.REWRITE))
        self.assertEqual(holes(program(binary("nnan ninf nsz G_FADD", "COPY $vgpr0", "COPY $vgpr1"))), [])
        self.gap(binary("fast G_FADD", "COPY $vgpr0", "COPY $vgpr1"), ".")

    def test_a_licence_names_its_own_instruction(self):
        """The value flags add instructions. The licence stays at the operation."""
        self.assertEqual(holes(program(separate("nnan contract ", "nsz arcp "))), [("G_FMUL", ["contract"], []), ("G_FADD", ["arcp"], [])])

    def test_a_licence_of_fmad_is_on_the_product_and_on_the_sum(self):
        """`LegalizerHelper::lowerFMad` gives the flags to both. So `contract` on a G_FMAD permits a rewrite without another
        instruction, and no refutation can say that it permits nothing (`FPEnv.Idle`): one operation could replace the two."""
        for flags, total in (("contract ", "contract "), ("contract ", ""), ("", "contract ")):
            p = program(["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = COPY $vgpr1", "%2:_(f32) = COPY $vgpr2",
                         f"%3:_(f32) = {flags}G_FMAD %0, %1, %2", f"%4:_(f32) = {total}G_FADD %3, %2", "$vgpr0 = COPY %4(f32)"])
            want = [("G_FMAD", flags, flags), ("G_FADD", total, flags and total)]
            with self.subTest(flags=flags, total=total):
                self.assertEqual(holes(p), [(op, x.split(), y.split()) for op, x, y in want if x])

    def test_the_environment(self):
        """29C15: a flag does not replace the evidence for the environment."""
        for lines, reason in ((compare("f32", cmp("oeq", "nnan")), "fp-environment"),
                              (three("%4:_(f32) = contract G_FMA %0, %1, %2"), "fp-environment")):
            for attribute in ("strictfp", "denormal_fpenv(preservesign)", '"no-nans-fp-math"="true"'):
                text = fx.module({"f": lines}).replace("attributes #0 = { ", f"attributes #0 = {{ {attribute} ")
                with self.subTest(attribute=attribute):
                    with self.assertRaisesRegex(Unsupported, reason):
                        rf.program_of(text, "f")
                    with self.assertRaises(Unsupported):
                        Program(project(text, "f", "old")[2].doc)

    def test_every_source_file_is_classified(self):
        self.assertLessEqual({"integration/float_flags.py", "integration/float_boundary.py"}, set(dependencies.checker_files()))

    def test_one_reading(self):
        """The production graph and the FP program have the same instructions."""
        for name, pair in PAIRS.items():
            for lines in pair[:2]:
                with self.subTest(name=name):
                    self.assertEqual(production(lines).echo()["blocks"], program(lines).echo()["blocks"])


# The operands and results of the operations of section E, from GenericOpcodes.td, SIInstructions.td and
# IntrinsicsAMDGPU.td at the pin. `f` is an f32 register, `i` an i32 register, `b` an i1 register and `0` an immediate.
# An operation that is not here has one f32 operand and one f32 result.
OPERANDS = {
    **dict.fromkeys(("G_FATAN2", "G_FPOW", "G_FREM", "G_STRICT_FADD", "G_STRICT_FSUB", "G_STRICT_FMUL", "G_STRICT_FDIV",
                     "G_STRICT_FREM", "G_AMDGPU_FMAX_LEGACY", "G_AMDGPU_FMIN_LEGACY", "llvm.amdgcn.fdiv.fast",
                     "llvm.amdgcn.fmul.legacy"), "ff"),
    **dict.fromkeys(("G_STRICT_FMA", "G_AMDGPU_FMAX3", "G_AMDGPU_FMIN3", "G_AMDGPU_FMAXIMUM3",
                     "G_AMDGPU_FMINIMUM3", "llvm.amdgcn.div.fixup", "llvm.amdgcn.fma.legacy"), "fff"),
    **dict.fromkeys(("G_FPOWI", "G_FLDEXP", "G_STRICT_FLDEXP", "llvm.amdgcn.trig.preop", "llvm.amdgcn.class"), "fi"),
    "G_STRICT_FCMP": "ff", "G_STRICT_FCMPS": "ff", "G_INTRINSIC_FPTRUNC_ROUND": "f0", "llvm.amdgcn.div.scale": "ff0",
    "llvm.amdgcn.div.fmas": "fffb"}
RESULTS = {
    **dict.fromkeys(("G_INTRINSIC_LRINT", "G_LROUND", "llvm.amdgcn.frexp.exp"), ("i32",)),
    **dict.fromkeys(("G_INTRINSIC_LLRINT", "G_LLROUND"), ("i64",)),
    **dict.fromkeys(("G_STRICT_FCMP", "G_STRICT_FCMPS", "llvm.amdgcn.class"), ("i1",)),
    "G_INTRINSIC_FPTRUNC_ROUND": ("f16",), "G_FSINCOS": ("f32", "f32"), "G_FMODF": ("f32", "f32"), "G_FFREXP": ("f32", "i32"),
    "llvm.amdgcn.div.scale": ("f32", "i1")}
# The first operand has its own type index, so MIR prints its type.
TYPED = ("G_INTRINSIC_LRINT", "G_INTRINSIC_LLRINT", "G_LROUND", "G_LLROUND", "G_INTRINSIC_FPTRUNC_ROUND", "G_AMDGPU_RCP_IFLAG",
         "G_STRICT_FCMP", "G_STRICT_FCMPS")


def without_model(name, flags=""):
    """A function that returns the first result of the operation, in the form that llc prints."""
    intrinsic, lines, operands = not name.startswith("G_"), [], []
    for k, kind in enumerate(OPERANDS.get(name, "f")):
        if kind == "0":
            operands.append("0" if name.startswith("G_") else "-1")
            continue
        ty = {"f": "f32", "i": "i32", "b": "i1"}[kind]
        lines.append(f"%{k}:_({ty}) = " + ("G_CONSTANT i1 true" if kind == "b" else f"COPY $vgpr{k}"))
        operands.append(f"%{k}" + (f"({ty})" if intrinsic or kind != "f" or name in TYPED and k == 0 else ""))
    first, *rest = RESULTS.get(name, ("f32",))
    results = ", ".join(f"%{k}:_({ty})" for k, ty in enumerate((first, *rest), 5))
    called = f"G_INTRINSIC intrinsic(@{name}), " if intrinsic else name + (" floatpred(oeq), " if "FCMP" in name else " ")
    lines.append(f"{results} = {flags}{called}{', '.join(operands)}")
    if first in ("f32", "i32"):
        return [*lines, f"$vgpr0 = COPY %5({first})"]
    if first == "i64":
        return [*lines, "$vgpr2_vgpr3 = COPY %5(i64)"]
    return [*lines, f"%7:_(i32) = G_ZEXT %5({first})", "$vgpr0 = COPY %7(i32)"]


class Boundary(unittest.TestCase):
    """Section E: a class for each operation without a model, and no meaning."""
    FLOATING = re.compile(r"G_(F(?!SH[LR]$|ENCE$|RAME_INDEX$|REEZE$)|STRICT_F|VECREDUCE_(SEQ_)?F|ATOMICRMW_F|IS_FPCLASS|[SU]ITOFP|"
                          r"INTRINSIC_(TRUNC|ROUND|LRINT|LLRINT|FPTRUNC)|LL?ROUND|(GET|SET|RESET)_(FP|ROUNDING))")

    def test_each_operation_of_the_pin_has_one_place(self):
        """integration/opcodes.txt is the frozen list. An operation is modeled, or it has one class."""
        listed = {x for x in (ROOT / "integration/opcodes.txt").read_text().split() if self.FLOATING.match(x)}
        classed = [n for found in float_boundary.CLASSES.values() for n in found]
        self.assertEqual(len(classed), len(set(classed)))
        generic = {n for n in classed if n.startswith("G_") and not n.startswith("G_AMDGPU_")}
        self.assertFalse(generic & set(rf.OPERATIONS))
        self.assertEqual(listed, generic | {x for x in rf.OPERATIONS if x.startswith("G_") and x in listed})

    def test_each_class_is_refused(self):
        """Both readers stop. The reason names the operation and its class."""
        names = [n for k in ("approximate", "strict", "exact", "target") for n in float_boundary.CLASSES[k]]
        self.assertLessEqual({*OPERANDS, *RESULTS, *TYPED}, set(names))
        for name in names:
            for flags in ("", "afn ") if float_boundary.CLASS[name] == "approximate" else ("",):
                lines = without_model(name, flags)
                # float_env.py names a strict or an approximate operation first (LIMITS in mode_cases.py). The class is in the report.
                kind = float_boundary.CLASS[name]
                limit = float_env.limit(name if name.startswith("G_") else f"G_INTRINSIC intrinsic(@{name})")
                reason = limit or f"fp-boundary: {name} ({kind})"
                with self.subTest(name=name, flags=flags):
                    if kind == "strict":
                        self.assertIsNotNone(limit)
                    elif limit:
                        self.assertEqual((kind, limit), ("approximate", f"fp-approximate: {name}"))
                    else:
                        self.assertNotIn(name, float_env.APPROXIMATE)
                    self.assertEqual(float_boundary.reason(name), f"fp-boundary: {name} ({float_boundary.CLASS[name]})")
                    with self.assertRaisesRegex(Unsupported, re.escape(reason)):
                        program(lines)
                    with self.assertRaises(Unsupported):
                        production(lines)

    def test_the_environment_state_is_refused(self):
        """An unused read or a write of the environment is an effect. It is never removed."""
        for lines in (["%0:_(i64) = G_GET_FPENV", "%1:_(f32) = COPY $vgpr0", "$vgpr0 = COPY %1(f32)"],
                      ["%1:_(f32) = COPY $vgpr0", "G_RESET_FPENV", "$vgpr0 = COPY %1(f32)"],
                      ["%0:_(i32) = COPY $vgpr1", "%1:_(f32) = COPY $vgpr0", "G_SET_FPMODE %0(i32)", "$vgpr0 = COPY %1(f32)"]):
            with self.subTest(lines=lines):
                for read in (program, production):
                    with self.assertRaises(Unsupported):
                        read(lines)

    def test_the_class_reads_the_name_only(self):
        for key, name in (("G_FSIN", "G_FSIN"), ("G_INTRINSIC intrinsic(@llvm.amdgcn.rsq.clamp)", "llvm.amdgcn.rsq.clamp"),
                          ("G_FADD:f32", "G_FADD:f32")):
            self.assertEqual(float_boundary.operation(key), name)
        self.assertEqual(float_boundary.reason("G_ADD"), "fp-operand: G_ADD")


class Ledger(unittest.TestCase):
    def test_the_rows(self):
        self.assertEqual(list(LEDGER), [f"29C{k:02}" for k in range(1, 16)])
        tables = dict(production={**CONVERSIONS, **PAIRS, **fm.CASES}, functions={**GUARDED, **CHOICES}, licences=LICENCES,
                      undecided={**LICENCES, **GAPS, **UNDECIDED, **fm.OPEN, **fm.GAPS})
        for key, row in LEDGER.items():
            with self.subTest(key=key):
                self.assertTrue(row["production"] or row["functions"] or row["licences"])
                for field, table in tables.items():
                    self.assertLessEqual(set(row[field]), table.keys(), field)
                for name in row["licences"]:
                    self.assertIsNotNone(LICENCES[name][2])
                for name in set(row["undecided"]) & LICENCES.keys():
                    self.assertIsNone(LICENCES[name][2])

    def test_each_case_has_one_row(self):
        found = [n for row in LEDGER.values() for f in ("production", "functions", "licences", "undecided") for n in row[f]]
        self.assertEqual(len(found), len(set(found)), sorted(n for n in set(found) if found.count(n) > 1))
        self.assertEqual(set(found), {*CONVERSIONS, *UNDECIDED, *PAIRS, *CHOICES, *LICENCES, *GAPS, *fm.CASES, *fm.OPEN, *fm.GAPS,
                                      "guarded_phi", "guarded_phi_wide"})

    def test_each_flag_has_three_cases(self):
        """Permitted, a control without the condition, and a case outside the permission. The last one has no positive claim."""
        expected = {n: row[2] for table in (PAIRS, CHOICES, LICENCES) for n, row in table.items()}
        expected |= {n: dict(PROVED=True, REFUTED=False).get(row[3]) for table in (fm.CASES, fm.OPEN) for n, row in table.items()}
        self.assertEqual(set(MINIMUM), {*float_flags.FAST, "nneg"})
        for flag, (good, control, outside) in MINIMUM.items():
            with self.subTest(flag=flag):
                self.assertIs(expected[good], True)
                self.assertIsNot(expected[control], True)
                self.assertIsNot(expected[outside], True)
        # Only `afn` has no refuted control: the pin gives no accuracy (29C14).
        self.assertEqual([f for f, (_, c, _) in MINIMUM.items() if expected[c] is None], ["afn"])

    def test_each_theorem_and_test_exists(self):
        source = "\n".join(p.read_text() for p in [*sorted((ROOT / "GMIR").glob("FP*.lean")), ROOT / "tests/RegionTripFact.lean"])
        audited = "\n".join((ROOT / p).read_text() for p in AXIOM_LISTS)
        for key, row in LEDGER.items():
            for name in row["mathematics"]:
                with self.subTest(key=key, theorem=name):
                    self.assertRegex(source, rf"theorem (?:\w+\.)*{re.escape(name.split('.')[-1])}\b")
                    # RegionFastMath.lean has a list of names, and it reads the axioms of each one.
                    self.assertRegex(audited, rf"(#print axioms (?:\w+\.)*{re.escape(name)}\n|, ``(?:\w+\.)*{re.escape(name)}\))")
            for name in row["tests"]:
                with self.subTest(key=key, test=name):
                    module, group, test = name.split(".")
                    self.assertTrue(callable(getattr(getattr(importlib.import_module(module), group), test, None)))


def report(d, pairs):
    """The rows of `gmir diff` and their strict replay for a table of pairs."""
    for k, side in enumerate(("before", "after")):
        (d / (side + ".mir")).write_text(fx.module({n: p[k] for n, p in pairs.items()}))
    run = gmir("diff", d / "before.mir", d / "after.mir", "--forward", "--output", d / "out")
    if not (d / "out/report.json").is_file():
        raise AssertionError(run.stdout + run.stderr)
    rows = json.loads((d / "out/report.json").read_text())["functions"]
    replay = gmir("replay", "--evidence", d / "out", "--strict")
    if replay.returncode or json.loads(replay.stdout)["status"] != "ACCEPTED":
        raise AssertionError(replay.stdout[-3000:] + replay.stderr[-3000:])
    claims = {x["evidence"].split("/")[-1].split("-", 1)[1]: x["claim"]["status"]
              for x in json.loads(replay.stdout)["manifests"]}
    for name, row in rows.items():
        if row["status"] in ("PROVED", "REFUTED") and claims.get(name) != row["status"]:
            raise AssertionError((name, row["status"], claims.get(name)))
    return rows


@real_library_check
class Production(unittest.TestCase):
    """Verdicts. The pairs without a choice have six independent parts, so that they can run at the same time."""

    def verdicts(self, rows, pairs):
        self.assertEqual(rows.keys(), pairs.keys())
        for name, row in rows.items():
            with self.subTest(name=name):
                expected, found = pairs[name][2], (row["function"] or {}).get("status")
                if expected is None:
                    self.assertEqual(row["status"], "NO_GMIR_CHANGE", row)
                else:
                    self.assertEqual((row["status"], found), ("PROVED" if expected else "REFUTED",) * 2, row)

    def share(self, k):
        pairs = dict([*PAIRS.items()][k::6])
        with tempfile.TemporaryDirectory() as tmp:
            self.verdicts(report(Path(tmp), pairs), pairs)

    def test_verdicts_0(self):
        self.share(0)

    def test_verdicts_1(self):
        self.share(1)

    def test_verdicts_2(self):
        self.share(2)

    def test_verdicts_3(self):
        self.share(3)

    def test_verdicts_4(self):
        self.share(4)

    def test_verdicts_5(self):
        self.share(5)

    def test_no_wrong_verdict_for_a_choice_or_a_licence_and_none_for_a_gap(self):
        """test_fastmath.Production has the exact verdicts of the acceptance cases. A correct pair here can have no verdict: the search
        makes one rewrite for each instruction. A pair with None is undecided, so each verdict for it is wrong."""
        gaps = {"gap_" + n: (lines, binary("G_FADD", literal(0), literal(0))) for n, (lines, _) in GAPS.items()}
        pairs = {**CHOICES, **LICENCES, **gaps}
        with tempfile.TemporaryDirectory() as tmp:
            rows = report(Path(tmp), pairs)
        self.assertEqual(rows.keys(), pairs.keys())
        for name, row in rows.items():
            with self.subTest(name=name):
                expected = None if name in gaps else pairs[name][2]
                wrong = {None: ("PROVED", "REFUTED"), True: ("REFUTED",), False: ("PROVED",)}[expected]
                self.assertNotIn((row["function"] or {}).get("status"), wrong, row)
                self.assertNotIn(row["status"], (*wrong, "NO_GMIR_CHANGE"), row)
        # The report names the class of an operation of section E.
        self.assertEqual({n: r["floatBoundary"] for n, r in rows.items() if "floatBoundary" in r}, {
            "gap_sine": {"G_FSIN": "approximate"}, "gap_sine_afn": {"G_FSIN": "approximate"},
            "gap_reciprocal_estimate": {"llvm.amdgcn.rcp": "approximate"}})

    def test_strict_replay(self):
        """One pair for each flag and each direction, with the library check in the kernel."""
        names = ("nnan_ordered", "nnan_ordered_without", "nnan_other_use", "nnan_both_uses", "nnan_neg_drop", "nnan_neg_add", "nnan_select_add",
                 "nnan_bf16", "ninf_test_without", "ninf_convert", "ninf_convert_nnan", "nneg_signed_without", "both_drop", "both_finite", "one_finite")
        pairs = {n: PAIRS[n] for n in names}
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            rows = report(d, pairs)
            self.verdicts(rows, pairs)
            # 29C15: the flag is in the semantic key, so evidence for one set of flags does not decide another one.
            self.assertEqual(len({r["semanticKey"] for r in rows.values()}), len(rows))


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def table(self, path, count):
        run = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True, text=True,
                             env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
        if run.returncode:
            self.fail(f"lean exited with {run.returncode}\n{run.stdout[:6000]}\n{run.stderr[:2000]}")
        self.assertNotIn("sorry", run.stdout)
        audits = re.findall(r"'([\w.'₂]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", run.stdout)
        self.assertEqual(len(audits), count)
        for name, axioms in audits:
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)
        found, = [json.loads(x) for x in run.stdout.splitlines() if x.startswith("{")]
        return found

    def test_the_branch_fact(self):
        """29C07. The new PHI has the number of the old one, as in a composition."""
        def echo(lines, number=None):
            graph = project(fx.module({"f": lines}), "f", "old")[2].doc
            names = dict(Program(graph).names)
            if number is not None:
                phi, = (i["id"] + "#0" for i in graph["instrs"] if i["opKey"] == "phi")
                names[phi] = number
            return Program(graph, names).echo(), names

        want = {}
        for name in ("guarded_trip", "guarded_trip_wide"):
            old, new, _ = GUARDED[name.replace("trip", "phi")]
            first, names = echo(old)
            want[name] = [first, echo(new, 8)[0]]
            self.assertIn(8, names.values())
        self.assertEqual(self.table("tests/RegionTripFact.lean", 5), want)
        self.assertEqual(CONVERSIONS["trip_ui_i32_f32"][3], "REFUTED")


if __name__ == "__main__":
    unittest.main()
