"""Sites of arithmetic, comparison, classes and sign operations against the host (Phase 2.9, 29B01 to 29B09).

test_region_arith.py has the acceptance tests of the function pipeline.

`Host*` compares the integer code with the arithmetic of the host processor: it has its own rounding, so it is an
independent reference. `Production` uses `gmir diff` and strict replay. `Lean` runs the kernel on
tests/RegionArithSites.lean and compares the Lean functions with the Python executor.
"""
import json
import math
import operator
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import dependencies
import float_ops
import region_float as rf
from float_arith_cases import arithmetic_cases, comparison_cases, roots
from arith_site_cases import ARITH, COMPARE, PREDICATES, binary, fcmp, fpclass, inverse, swapped, test
from float_site_cases import F32, wide
from region_choice import refines
from explicit_semantics import behaviors
from region_float import BFLOAT, DOUBLE, FORMATS, HALF, SINGLE, Env, Unsupported
from region_program import Program
from region_replay import project
from test_float_sites import AXIOMS, CODES, ROOT, entry, host, program
from test_regions import gmir

OPERATORS = {"add": operator.add, "sub": operator.sub, "mul": operator.mul}


def host_divide(a, b):
    """The division of the host. Python raises an error for a zero divisor, and the processor does not."""
    if b:
        return a / b
    return math.nan if a == 0 or a != a else math.copysign(math.inf, a) * math.copysign(1, b)


def host_bits(f, v):
    """The pattern of a host value, or None for a NaN. The host rounds to f16 and f32, and `bf16` uses f32.

    Each of these results has less than half of the significand bits of a double, so two roundings give the
    result of one.
    """
    if v != v:
        return None
    if f is BFLOAT:
        if math.isinf(v):
            return f.top << f.frac | (f.signbit if v < 0 else 0)
        # The two neighbors of the value, as exact host values. The nearer one, or the even one, is the result.
        size, low, high = abs(v), 0, f.top << f.frac
        while high - low > 1:
            middle = (low + high) // 2
            low, high = (middle, high) if host(f, middle) <= size else (low, middle)
        above = host(f, high) if high < f.top << f.frac else 2.0 ** 128
        below, above = size - host(f, low), above - size
        found = low if below < above or below == above and low % 2 == 0 else high
        return found | (f.signbit if math.copysign(1, v) < 0 else 0)
    try:
        return int.from_bytes(struct.pack(CODES[f.name], v), "little")
    except OverflowError:
        return f.top << f.frac | (f.signbit if v < 0 else 0)


class HostArithmetic(unittest.TestCase):
    """29B05 to 29B09."""

    def check(self, f):
        for purpose, (op, x, y, want) in arithmetic_cases(f.name).items():
            run = host_divide if op == "div" else OPERATORS[op]
            with self.subTest(purpose):
                self.assertEqual(host_bits(f, run(host(f, x), host(f, y))), want)
                self.assertEqual(rf.arithmetic(op, f, x, y), want)

    def test_f16(self):
        self.check(HALF)

    def test_bf16(self):
        self.check(BFLOAT)

    def test_f32(self):
        self.check(SINGLE)

    def test_f64(self):
        self.check(DOUBLE)


class HostRoot(unittest.TestCase):
    def check(self, f):
        for purpose, (x, want) in roots(f.name).items():
            v = host(f, x)
            self.assertEqual(None if v < 0 else host_bits(f, math.sqrt(v)), want, purpose)
            self.assertEqual(rf.square_root(f, x), want, purpose)

    def test_f16(self):
        self.check(HALF)

    def test_bf16(self):
        self.check(BFLOAT)

    def test_f32_and_f64(self):
        self.check(SINGLE)
        self.check(DOUBLE)


class HostCompare(unittest.TestCase):
    """29B01, 29B02 and 29B04."""

    def test_predicates(self):
        for f in (HALF, SINGLE, DOUBLE):
            runs = [float_ops.function(f"G_FCMP:{p}", [f.width] * 2, 1) for p in PREDICATES]
            for name, (x, y, relation) in comparison_cases(f.name).items():
                a, b = host(f, x), host(f, y)
                self.assertEqual(1 if a == b else 2 if a > b else 4 if a < b else 8, relation, name)
                self.assertEqual([run(x, y) for run in runs], [int(k & relation != 0) for k in range(16)], name)

    def test_bfloat_uses_the_upper_half(self):
        for name, (x, y, relation) in comparison_cases("bf16").items():
            self.assertEqual(float_ops.order_bit(x << 16, y << 16, 32), relation, name)
        self.assertEqual(float_ops.class_bit(0x7f810000, 32), 1)

    def test_classes(self):
        for f in (HALF, SINGLE, DOUBLE):
            snan = f.top << f.frac | 1
            self.assertEqual(float_ops.function("G_IS_FPCLASS:3", [f.width], 1)(snan), 1)
            self.assertEqual(float_ops.function("G_IS_FPCLASS:2", [f.width], 1)(snan), 0)

    def test_copysign(self):
        for f in (HALF, SINGLE, DOUBLE):
            run = float_ops.function("G_FCOPYSIGN", [f.width, DOUBLE.width], f.width)
            self.assertEqual(run(1, DOUBLE.signbit), f.signbit | 1)
            self.assertEqual(host_bits(f, math.copysign(host(f, 1), -0.0)), f.signbit | 1)
            self.assertEqual(run(f.signbit | (f.top << f.frac) | 1, 0), (f.top << f.frac) | 1)

    def test_predicate_tables(self):
        self.assertEqual([swapped(p) for p in ("ogt", "ule", "one", "uno")], ["olt", "uge", "one", "uno"])
        self.assertEqual([inverse(p) for p in ("oeq", "olt", "ord", "true")], ["une", "uge", "uno", "false"])


class Execution(unittest.TestCase):
    def test_cases(self):
        """Check one declared state per pair. The kernel proves the general statement."""
        for name, (old, new, expected, witness) in ARITH.items():
            sides = program(old), program(new)
            # The negative cases state a witness. On equal operands the two zero signs distinguish a bit test.
            x = 0x80000000 if witness is None else witness
            with self.subTest(name=name):
                self.assertEqual(refines(*(behaviors(p.at(Env()), entry(x)) for p in sides)), expected)

    def test_nan_results(self):
        """29B06 and 29B07: LangRef.md permits the preferred NaN, each NaN operand and its quiet form, with each sign."""
        extra = Env({("G_FMUL:f16", 0x7C01, 0x7E02): (7,), ("G_FDIV:f16", 0, 0): (9,)})
        for op, x, y, env, want in (
                ("mul", 0x7C01, 0x7E02, Env(), (0x7E00, 0x7C01, 0x7E01, 0x7E02)),
                ("mul", 0x7C01, 0x7E02, extra, (0x7E00, 0x7C01, 0x7E01, 0x7E02, 0x7E07)),
                ("mul", 0x3C00, 0xFC01, Env(), (0x7E00, 0x7C01, 0x7E01)),
                ("mul", 0x7C00, 0x8000, Env(), (0x7E00,)), ("div", 0, 0, Env(), (0x7E00,)),
                ("div", 0, 0, extra, (0x7E00, 0x7E09)), ("sub", 0x7C00, 0x7C00, Env(), (0x7E00,)),
                ("add", 0x7C00, 0x3C00, Env(), None)):
            site = rf.Arith(env, op, HALF)
            found = {site(x, y, n) for n in site.numbers(x, y)}
            self.assertEqual(found, {0x7C00} if want is None else {v | s for v in want for s in (0, 0x8000)}, (op, hex(x)))
        root = rf.Root(Env(), HALF)
        self.assertEqual((root(0xC400, 0), root(0xC400, 1)), (0x7E00, 0xFE00))


class Import(unittest.TestCase):
    def gap(self, lines, reason):
        with self.assertRaisesRegex(Unsupported, reason):
            program(lines)

    def test_forms(self):
        for ty in ("s16", "i16"):
            for line in (fcmp(ty, "oeq"), fpclass(ty, 3)):
                self.gap([x.replace("f16", ty) for x in test("f16", line)], "fp-format-unknown")
        self.gap(test("f32", "%9:_(i1) = reassoc G_FCMP floatpred(oeq), %2(f32), %3"), "fp-flags")
        self.gap(wide(*F32, "%1:_(f32) = nofpexcept G_FADD %0, %0", result="%1"), "fp-flags")
        self.gap(wide(*F32, "%1:_(f32) = G_FADD %0, undef %0:_(f32)", result="%1"), "fp-undef-operand|unmodeled")
        self.gap(["%0:_(f64) = COPY $vgpr0_vgpr1", "%1:_(i32) = G_FCMP floatpred(oeq), %0(f64), %0", "$vgpr0 = COPY %1(i32)"],
                 "fp-comparison-result")

    def test_the_keys_have_no_other_source(self):
        """The reader of the text never makes a key of float_ops.py, so each one passed the format checks."""
        for lines in (test("f32", fcmp("f32", "oeq")), test("f32", fpclass("f32", 3))):
            doc = rf.graph_of(fx.module({"f": lines}), "f", "old")
            self.assertFalse(any(float_ops.known(i["opKey"]) for i in doc["instrs"]))
        self.assertFalse(float_ops.known("G_IS_FPCLASS:1024"))
        self.assertFalse(float_ops.shape("G_FCMP:oeq", 1, (16, 32)))

    def test_the_environment(self):
        """G_FCMP and arithmetic need the default environment, and G_IS_FPCLASS does not."""
        for attribute in ("strictfp", "denormal_fpenv(preservesign)"):
            for lines, needed in ((test("f32", fcmp("f32", "oeq")), True), (binary("f32", "G_FADD", "1.0"), True),
                                  (test("f32", fpclass("f32", 3)), False), (COMPARE["copysign_lower"][0], False)):
                text = fx.module({"f": lines}).replace("attributes #0 = { ", f"attributes #0 = {{ {attribute} ")
                with self.subTest(attribute=attribute, line=lines[2]):
                    if needed:
                        with self.assertRaisesRegex(Unsupported, "fp-environment"):
                            rf.program_of(text, "f")
                        with self.assertRaises(Unsupported):
                            Program(project(text, "f", "old")[2].doc)
                    else:
                        rf.program_of(text, "f")
                        Program(project(text, "f", "old")[2].doc)

    def test_one_reading_of_the_bits(self):
        """The production graph and the FP program have the same instructions for a function without a choice."""
        for name, pair in COMPARE.items():
            for lines in pair[:2]:
                text = fx.module({"f": lines})
                with self.subTest(name=name):
                    self.assertEqual(Program(project(text, "f", "old")[2].doc).echo()["blocks"],
                                     rf.program_of(text, "f").echo()["blocks"])

    def test_every_source_file_is_classified(self):
        for name in ("integration/float_ops.py", "integration/float_proof.py", "GMIR/FPArith.lean", "GMIR/FPFold.lean"):
            self.assertIn(name, dependencies.checker_files())


@fx.real_library_check
class Production(unittest.TestCase):
    """`gmir diff` decides each pair of COMPARE and of ARITH, and strict replay accepts the evidence.

    Each test has its own part of the pairs and its own files, so the tests can run at the same time.
    """

    def test_comparisons_1(self):
        self.verdicts(dict(list(COMPARE.items())[0::3]))

    def test_comparisons_2(self):
        self.verdicts(dict(list(COMPARE.items())[1::3]))

    def test_comparisons_3(self):
        self.verdicts(dict(list(COMPARE.items())[2::3]))

    def test_arithmetic_with_a_comparison(self):
        self.assertFalse(COMPARE.keys() & ARITH.keys())
        self.verdicts({**dict(list(COMPARE.items())[:1]), **ARITH})

    def verdicts(self, pairs):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            for k, name in enumerate(("before", "after")):
                (d / (name + ".mir")).write_text(fx.module({n: p[k] for n, p in pairs.items()}))
            run = gmir("diff", d / "before.mir", d / "after.mir", "--forward", "--output", d / "out")
            self.assertTrue((d / "out/report.json").is_file(), run.stdout + run.stderr)
            rows = json.loads((d / "out/report.json").read_text())["functions"]
            self.assertEqual(rows.keys(), pairs.keys())
            for name, row in rows.items():
                with self.subTest(name=name):
                    found = (row["function"] or {}).get("status")
                    self.assertEqual((row["status"], found), ("PROVED" if pairs[name][2] else "REFUTED",) * 2, row)
            replay = gmir("replay", "--evidence", d / "out", "--strict")
            self.assertEqual(replay.returncode, 0, replay.stdout[-3000:] + replay.stderr[-3000:])
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def lean(self, path):
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                             env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
        if run.returncode:
            self.fail(f"lean exited with {run.returncode}\n{run.stdout[:6000]}\n{run.stderr[:2000]}")
        return run.stdout

    def test_theorems_are_about_the_imported_programs(self):
        output = self.lean("tests/RegionArithSites.lean")
        self.assertNotIn("sorry", output)
        audits = dict(re.findall(r"'([\w.'₂]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output))
        for name, axioms in audits.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)
        self.assertLessEqual({"RegionArithSitesTest." + name for name in ARITH}, audits.keys())
        self.assertEqual(len(audits), 56)
        table, = [json.loads(x) for x in output.splitlines() if x.startswith("{")]
        self.assertEqual(table, {name: [program(old).echo(), program(new).echo()] for name, (old, new, *_) in ARITH.items()})

    def test_the_lean_functions_give_the_same_results(self):
        rows, want = [], []
        for f in FORMATS.values():
            name, w = "FPFormat" + f.lean, f.width
            for op, x, y, expected in arithmetic_cases(f.name).values():
                # Choice zero is the preferred NaN for an invalid operation.
                value = (f.top << f.frac | 1 << (f.frac - 1)) if expected is None else expected
                rows.append(f"arithRun env .{op} {name} {x} {y} 0")
                want.append(value)
                if f is not BFLOAT:
                    rows.append(f'(FloatingFold.binary "F{op.upper()}" 1 {x}#{w} {y}#{w}).1.toNat')
                    want.append(value)
            rows.append(f"rootRun env {name} {f.signbit} 0")
            want.append(f.signbit)
            if f is not BFLOAT:
                rows += [f"FPBits.orderBit 0#{w} {f.signbit}#{w}", f"FPBits.classBit {f.signbit}#{w}"]
                want += [1, 32]
        # One list for each group of rows, because the elaborator reads a long list slowly.
        parts = [rows[k:k + 100] for k in range(0, len(rows), 100)]
        text = ("import GMIR.FPArith\nset_option maxRecDepth 100000\nopen GMIR Lean\n"
                "def env : FPEnv := ⟨fun _ _ _ => false, fun _ => none, false, false, false, false, false, false, false, false, fun _ _ x _ => x, fun _ _ xs _ => xs.headD 0, false⟩\n"
                + "".join(f"#eval IO.println (toJson ([{', '.join(p)}] : List Nat)).compress\n" for p in parts))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Values.lean"
            path.write_text(text)
            got = [x for line in self.lean(path).splitlines() for x in json.loads(line)]
        self.assertEqual([r for r, g, w in zip(rows, got, want, strict=True) if g != w], [])


if __name__ == "__main__":
    unittest.main()
