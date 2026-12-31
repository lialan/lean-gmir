"""Sites of arithmetic, comparison, classes and sign operations against the host (Phase 2.9, 29B01 to 29B09).

test_region_arith.py has the acceptance tests of the function pipeline.

`Host*` compares the integer code with the arithmetic of the host processor: it has its own rounding, so it is an
independent reference. `Production` uses `gmir diff` and strict replay. `Lean` runs the kernel on
tests/RegionArithSites.lean and compares the Lean functions with the Python executor.
"""
import json
import math
import operator
from pathlib import Path
import re
import struct
import tempfile
import unittest

import native_report
import region_fixtures as fx
import float_ops
import region_float as rf
from float_arith_cases import arithmetic_cases, comparison_cases, roots
from arith_site_cases import ARITH, COMPARE, PREDICATES, inverse, swapped
from region_float import BFLOAT, DOUBLE, FORMATS, HALF, SINGLE
from test_float_sites import AXIOMS, CODES, host, program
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
            rows = native_report.functions(d / "out")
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

    def test_theorems_are_about_the_imported_programs(self):
        output = fx.lean("tests/RegionArithSites.lean")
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
            got = [x for line in fx.lean(path).splitlines() for x in json.loads(line)]
        self.assertEqual([r for r, g, w in zip(rows, got, want, strict=True) if g != w], [])


if __name__ == "__main__":
    unittest.main()
