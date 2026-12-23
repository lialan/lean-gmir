"""G_FMA, G_FMAD, the minimum and maximum operations, and products with two uses (Phase 2.9, 29B10 to 29B13).

`HostFused` and `Extrema` compare the integer code with references that have their own rounding and their own tables:
the C library and the host processor, and a table that was written from the texts of the pin. `Production` uses
`gmir diff` and strict replay. `Lean` runs the kernel on tests/RegionFused.lean. `Ledger` tests tests/float_ledger.py.
"""
import ctypes
import importlib
import json
import math
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import dependencies
import float_fused
import region_float as rf
from arith_site_cases import ARITH, COMPARE
from float_fused import EXTREMA, FUSED
from float_ledger import AXIOM_LISTS, LEDGER
from fused_cases import (CASES, EXTREME_CASES, FUSION, MINUS_ZERO, ONE, QUIET, SIGNALING, function, fused, mul_add)
from region_choice import behaviors, paths, refines
from region_float import BFLOAT, DOUBLE, FORMATS, HALF, SINGLE, Env, Unsupported
from region_program import Program, location
from region_replay import project
from test_arith_sites import host_bits, patterns
from test_float_sites import AXIOMS, ROOT, host, program
from test_regions import gmir

READINGS = [Env(zeros=z, signaling=s) for z in (False, True) for s in (False, True)]
# The pairs with a signaling NaN have an extra payload in one more environment.
EXTRA = Env({(f"{op}:f32", SIGNALING, ONE): (5,) for op in EXTREMA})


def entry(values, wide=False):
    if wide:
        return {(64, location(f"$vgpr{2 * k}_vgpr{2 * k + 1}")): v for k, v in enumerate(values)}
    return {(32, location(f"$vgpr{k}")): v for k, v in enumerate(values)}


def fmaf(x, y, z):
    run = ctypes.CDLL("libm.so.6").fmaf
    run.restype, run.argtypes = ctypes.c_float, [ctypes.c_float] * 3
    return run(x, y, z)


def fma_half(x, y, z):
    """The exact product of two f16 values is a double. The sum is rounded to odd, so the last rounding is correct."""
    p = x * y
    s = p + z
    if not math.isfinite(s):
        return s
    t = s - p
    error = (p - (s - t)) + (z - t)
    if error and not int(math.ldexp(*math.frexp(abs(s))[:1], 53)) & 1:
        s = math.nextafter(s, math.inf if error > 0 else -math.inf)
    return s


def fma_double(x, y, z):
    try:
        return math.fma(x, y, z)
    except ValueError:
        return math.nan
    except OverflowError:
        # The result has the sign of the greater term. Both terms have one sign, or the product is the greater one.
        return math.copysign(math.inf, math.copysign(1, x) * math.copysign(1, y))


class HostFused(unittest.TestCase):
    """29B10 and 29B11. One rounding against the C library, and two against the host processor."""

    def check(self, f, fma, count):
        rng, edge, differ = random.Random(f.width), patterns(f, random.Random(1), 0), 0
        rows = [tuple(rng.choice(edge) for _ in range(3)) for _ in range(count)]
        for _ in range(count):
            x, y = (rng.randrange(f.bias - 6, f.bias + 6) << f.frac | rng.getrandbits(f.frac) for _ in range(2))
            # A third operand near the negated product, so that a cancellation shows the lost bits.
            near = host_bits(f, host(f, x) * host(f, y))
            rows += [(x, y, near ^ f.signbit ^ rng.getrandbits(2)), (x, y, rng.getrandbits(f.width))]
        for x, y, z in rows:
            if any(map(f.is_nan, (x, y, z))):
                continue
            a, b, c = (host(f, v) for v in (x, y, z))
            one = float_fused.fused(f, x, y, z, rf.rounded)
            self.assertEqual(one, host_bits(f, fma(a, b, c)), (f.name, hex(x), hex(y), hex(z)))
            product = host_bits(f, a * b)
            two = None if product is None else host_bits(f, host(f, product) + c)
            steps = rf.arithmetic("mul", f, x, y)
            self.assertEqual(None if steps is None else rf.arithmetic("add", f, steps, z), two, (hex(x), hex(y), hex(z)))
            differ += one != two
        self.assertGreater(differ, count // 10)

    def test_f16(self):
        self.check(HALF, fma_half, 6000)

    def test_f32(self):
        self.check(SINGLE, fmaf, 6000)

    def test_f64(self):
        self.check(DOUBLE, fma_double, 6000)

    def test_nan_results(self):
        """LangRef.md, "Behavior of Floating-Point NaN values". G_FMAD has the results of two operations."""
        env = Env({("G_FMA:f16", 0x7C01, 0x3C00, 0x7E02): (7,)})
        for run, want in ((rf.Fma(Env(), HALF), {0x7E00, 0x7C01, 0x7E01, 0x7E02}),
                          (rf.Fma(env, HALF), {0x7E00, 0x7C01, 0x7E01, 0x7E02, 0x7E07}),
                          (rf.Fmad(Env(), HALF), {0x7E00, 0x7C01, 0x7E01, 0x7E02})):
            found = {run(0x7C01, 0x3C00, 0x7E02, n) for n in run.numbers(0x7C01, 0x3C00, 0x7E02)}
            self.assertEqual(found, {v | s for v in want for s in (0, 0x8000)})
            self.assertLessEqual({run(0x7C01, 0x3C00, 0x7E02, n) for n in range(0, 1 << 20, 97)}, found)
        # inf * 0 is invalid for the two operations, also if the third operand is a number.
        for run in (rf.Fma(Env(), HALF), rf.Fmad(Env(), HALF)):
            self.assertEqual({run(0x7C00, 0, 0x3C00, n) for n in run.numbers(0x7C00, 0, 0x3C00)}, {0x7E00, 0xFE00})


# GenericOpcodes.td, lines 906 to 991, and LangRef.md, `llvm.minnum`, `llvm.minimum` and `llvm.minimumnum`:
# the result for (one quiet NaN and a number, one signaling NaN and a number, two NaNs).
NUMBER, NAN, QUIETED, NUMBER_OR_NAN = "number", "nan", "quieted", "number or nan"
NAN_TABLE = {"minnum": (NUMBER, NUMBER_OR_NAN, NAN), "maxnum": (NUMBER, NUMBER_OR_NAN, NAN),
             "minnum_ieee": (NUMBER, QUIETED, QUIETED), "maxnum_ieee": (NUMBER, QUIETED, QUIETED),
             "minimum": (NAN, NAN, NAN), "maximum": (NAN, NAN, NAN),
             "minimumnum": (NUMBER, NUMBER, NAN), "maximumnum": (NUMBER, NUMBER, NAN)}


class Extrema(unittest.TestCase):
    """29B12."""

    def results(self, op, f, x, y, env):
        run = rf.Extreme(env, op, f)
        found = {run(x, y, n) for n in run.numbers(x, y)}
        few = [n | high << f.coins for n in range(48) for high in (0, 1)]
        self.assertLessEqual({run(x, y, n) for n in few}, found)
        return found

    def numbers(self, f):
        """The host compares the values. Equal values have one pattern, but the two zeros have two."""
        some = [x for x in patterns(f, random.Random(12), 60) if not f.is_nan(x)]
        for op in EXTREMA.values():
            better = max if op.startswith("max") else min
            for x in some:
                for y in some:
                    want = {better((host(f, v), math.copysign(1, host(f, v)), v) for v in (x, y))[2]}
                    for env in READINGS:
                        free = op in ("minnum", "maxnum") and env.zeros and not (x | y) & ~f.signbit
                        self.assertEqual(self.results(op, f, x, y, env), {x, y} if free else want, (op, hex(x), hex(y)))

    # One test for each format, so that they can run at the same time.
    def test_numbers_f16(self):
        self.numbers(HALF)

    def test_numbers_bf16(self):
        self.numbers(BFLOAT)

    def test_numbers_f32(self):
        self.numbers(SINGLE)

    def test_numbers_f64(self):
        self.numbers(DOUBLE)

    def test_nans(self):
        """Each kind of NaN in the left and in the right position, and two NaNs."""
        for f in FORMATS.values():
            inf = f.top << f.frac
            quiet, signaling, one = inf | 1 << (f.frac - 1) | 3, inf | 5, f.bias << f.frac
            preferred = f.nan(0, 1, 0)

            def nans(xs, unchanged):
                found = {preferred, *(x | 1 << (f.frac - 1) for x in xs), *(xs if unchanged else ())}
                return {v ^ s for v in found for s in (0, f.signbit)}

            for op, row in NAN_TABLE.items():
                for kind, xs in zip(row, ([quiet], [signaling], [quiet, signaling])):
                    for env in READINGS:
                        # A signaling NaN of G_FMINNUM is one of the open points.
                        want = {NUMBER: {one}, NAN: nans(xs, True), QUIETED: nans(xs, False),
                                NUMBER_OR_NAN: {one} | (nans(xs, True) if env.signaling else set())}[kind]
                        for x, y in [(*xs, one), (one, *xs)] if len(xs) == 1 else [xs, xs[::-1]]:
                            self.assertEqual(self.results(op, f, x, y, env), want, (op, f.name, hex(x), hex(y), env))

    def test_extra_payloads(self):
        """`minimumnum` has no payload that `minnum` does not have."""
        both = (QUIET, SIGNALING)
        only = Env({("G_FMINIMUMNUM:f32", *both): (5,)})
        two = Env({("G_FMINIMUMNUM:f32", *both): (5, 6), ("G_FMINNUM:f32", *both): (5, 7)})
        self.assertNotIn(QUIET | 5, self.results("minimumnum", SINGLE, *both, only))
        found = self.results("minimumnum", SINGLE, *both, two)
        self.assertEqual([QUIET | p in found for p in (5, 6, 7)], [True, False, False])
        self.assertLess(found, self.results("minnum", SINGLE, *both, two))


class Execution(unittest.TestCase):
    def test_cases(self):
        """Each pair has the expected result in each environment. Without one, the result depends on the reading."""
        numbers = [0, MINUS_ZERO, ONE, 0x7F800000, QUIET, SIGNALING]
        for name, (old, new, expected, witness) in CASES.items():
            sides = program(old), program(new)
            points = [witness] if witness is not None else [(x, y, ONE) for x in numbers for y in numbers]
            wide = name.endswith("_f64")
            found = [all(refines(*(behaviors(p.at(env), entry(x, wide)) for p in sides)) for x in points)
                     for env in (*READINGS, EXTRA)]
            with self.subTest(name=name):
                self.assertEqual(set(found), {True, False} if expected is None else {expected})

    def test_the_second_use(self):
        """29B13: the sum alone does not show the errors of `shared_fuse_fmad` and `shared_drop`."""
        product, total = (location("$vgpr0"), location("$vgpr1"))
        for name in ("shared_fuse_fmad", "shared_drop"):
            old, new, _, witness = CASES[name]
            with self.subTest(name=name):
                seen = [[{r: v for _, r, v in end[2]} for _, end in paths(program(p).at(Env()), entry(witness))]
                        for p in (old, new)]
                self.assertLessEqual({x[total] for x in seen[1]}, {x[total] for x in seen[0]})
                pairs = [{(x[product], x[total]) for x in side} for side in seen]
                self.assertFalse(pairs[1] <= pairs[0])


class Import(unittest.TestCase):
    def gap(self, lines, reason):
        with self.assertRaisesRegex(Unsupported, reason):
            program(lines)

    def test_forms(self):
        for op in EXTREMA:
            self.gap(function(f"%4:_(f32) = nsz {op} %0, %1"), "fp-flags")
            self.gap(["%0:_(s32) = COPY $vgpr0", "%1:_(s16) = G_TRUNC %0(s32)", f"%2:_(s16) = {op} %1, %1",
                      "%3:_(s32) = G_ANYEXT %2(s16)", "$vgpr0 = COPY %3(s32)"], "fp-format-unknown")
        for op in FUSED:
            self.gap(function(f"%4:_(f32) = nofpexcept {op} %0, %1, %2"), "fp-flags")
            for ty, reason in (("bf16", "fp-rounding-unknown"), ("s16", "fp-format-unknown")):
                self.gap(["%0:_(i32) = COPY $vgpr0", f"%1:_({ty}) = G_TRUNC %0(i32)", f"%2:_({ty}) = {op} %1, %1, %1",
                          f"%3:_(i32) = G_ANYEXT %2({ty})", "$vgpr0 = COPY %3(i32)"], reason)

    def test_the_environment(self):
        for op in (*FUSED, *EXTREMA):
            line = fused(op) if op in FUSED else f"%4:_(f32) = {op} %0, %1"
            text = fx.module({"f": function(line)})
            rf.program_of(text, "f")
            for attribute in ("strictfp", "denormal_fpenv(preservesign)"):
                changed = text.replace("attributes #0 = { ", f"attributes #0 = {{ {attribute} ")
                with self.subTest(op=op, attribute=attribute), self.assertRaisesRegex(Unsupported, "fp-environment"):
                    rf.program_of(changed, "f")

    def test_the_deterministic_model_accepts_no_operation(self):
        """The production path has no model for these functions until 2.6 C2 connects the choices."""
        for op in (*FUSED, *EXTREMA):
            line = fused(op) if op in FUSED else f"%4:_(f32) = {op} %0, %1"
            with self.subTest(op=op), self.assertRaises(Unsupported):
                Program(project(fx.module({"f": function(line)}), "f", "old")[2].doc)

    def test_every_source_file_is_classified(self):
        for name in ("integration/float_fused.py", "GMIR/FPFused.lean", "GMIR/FPExtreme.lean", "GMIR/FPFusedSite.lean",
                     "GMIR/FPFusedRules.lean"):
            self.assertIn(name, dependencies.checker_files())


@fx.real_library_check
class Production(unittest.TestCase):
    """A function with one of these operations has a choice (WAITS FOR 2.6 C2), so it gets no verdict.

    One pair of COMPARE gives the run a proof, so strict replay has evidence to accept. Each test has its own files.
    """

    def test_no_verdict_1(self):
        self.verdicts(dict(list(CASES.items())[0::2]))

    def test_no_verdict_2(self):
        self.verdicts(dict(list(CASES.items())[1::2]))

    def verdicts(self, pairs):
        decided = dict(list(COMPARE.items())[:1])
        pairs = {**decided, **pairs}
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
                    if name in decided:
                        self.assertEqual((row["status"], found), ("PROVED" if decided[name][2] else "REFUTED",) * 2, row)
                    else:
                        self.assertNotIn(found, ("PROVED", "REFUTED"), row)
                        self.assertNotIn(row["status"], ("PROVED", "REFUTED", "NO_GMIR_CHANGE"), row)
            replay = gmir("replay", "--evidence", d / "out", "--strict")
            self.assertEqual(replay.returncode, 0, replay.stdout[-3000:] + replay.stderr[-3000:])
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")


def lean(path):
    run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                         env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
    if run.returncode:
        raise AssertionError(f"lean exited with {run.returncode}\n{run.stdout[:6000]}\n{run.stderr[:2000]}")
    return run.stdout


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def test_theorems_are_about_the_imported_programs(self):
        output = lean("tests/RegionFused.lean")
        self.assertNotIn("sorry", output)
        audits = dict(re.findall(r"'([\w.'₂₃]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output))
        for name, axioms in audits.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)
        # `cases` contains the proof of each claim.
        self.assertIn("RegionFusedTest.cases", audits)
        self.assertEqual(len(audits), 26)
        table, = [json.loads(x) for x in output.splitlines() if x.startswith("{")]
        want = {name: [expected, program(old).echo(), program(new).echo()] for name, (old, new, expected, _) in CASES.items()}
        self.assertEqual(table, want)

    def test_the_lean_functions_give_the_same_results(self):
        rng, rows, want = random.Random(13), [], []
        for f in FORMATS.values():
            some, name = patterns(f, rng, 12), "FPFormat" + f.lean
            for k in range(60):
                x, y, z = (rng.choice(some) for _ in range(3))
                if k % 2:
                    x, y = (rng.randrange(f.bias - 3, f.bias + 3) << f.frac | rng.getrandbits(f.frac) for _ in range(2))
                    product = rf.arithmetic("mul", f, x, y)
                    z = product ^ f.signbit ^ rng.getrandbits(1)
                n = rng.getrandbits(5) | rng.getrandbits(3) << f.coins
                if f is not BFLOAT:
                    rows += [f"fmaRun (env false false) {name} {x} {y} {z} {n % (1 << f.coins)}",
                             f"fmadRun (env false false) {name} {x} {y} {z} {n}"]
                    want += [rf.Fma(Env({("G_FMA:" + f.name, x, y, z): (5,)}), f)(x, y, z, n % (1 << f.coins)),
                             rf.Fmad(Env({(f"G_FMUL:{f.name}", x, y): (5,),
                                          **{(f"G_FADD:{f.name}", p, z): (5,) for p in products(f, x, y)}}), f)(x, y, z, n)]
                for op, lean_name in EXTREMA.items():
                    zeros, signaling = rng.random() < 0.5, rng.random() < 0.5
                    a, b = rng.choice(((x, y), (y, x), (0, f.signbit), (f.signbit, 0), (x, x)))
                    env = Env({(f"{key}:{f.name}", a, b): (5,) for key in EXTREMA}, zeros=zeros, signaling=signaling)
                    rows.append(f"extremeRun (env {str(zeros).lower()} {str(signaling).lower()}) .{lean_name} {name} {a} {b} "
                                f"{n % (2 << f.coins)}")
                    want.append(rf.Extreme(env, lean_name, f)(a, b, n % (2 << f.coins)))
        # One list for each group of rows, because the elaborator reads a long list slowly.
        parts = [rows[k:k + 100] for k in range(0, len(rows), 100)]
        text = ("import GMIR.FPFused\nimport GMIR.FPExtreme\nset_option maxRecDepth 100000\nopen GMIR Lean\n"
                "def env (z s : Bool) : FPEnv := ⟨fun _ _ p => p == 5, fun _ => none, z, s, false, false, false, false⟩\n"
                + "".join(f"#eval IO.println (toJson ([{', '.join(p)}] : List Nat)).compress\n" for p in parts))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Values.lean"
            path.write_text(text)
            got = [x for line in lean(path).splitlines() for x in json.loads(line)]
        self.assertEqual([(r, g, w) for r, g, w in zip(rows, got, want, strict=True) if g != w], [])


def products(f, x, y):
    """Each result of G_FMUL, with the extra payload 5."""
    run = rf.Arith(Env({(f"G_FMUL:{f.name}", x, y): (5,)}), "mul", f)
    return {run(x, y, n) for n in run.numbers(x, y)}


class Ledger(unittest.TestCase):
    """tests/float_ledger.py names the evidence for 29B01 to 29B13. Each name must exist."""

    def test_the_rows(self):
        self.assertEqual(list(LEDGER), [f"29B{k:02}" for k in range(1, 14)])
        for key, row in LEDGER.items():
            with self.subTest(key=key):
                self.assertEqual(row.keys(), {"production", "functions", "mathematics", "references", "open"})
                # 29B09 is about values. Its functions are the folds of 29B06 to 29B08.
                self.assertEqual(bool(row["production"] or row["functions"]), key != "29B09")
                self.assertTrue(row["mathematics"])
                self.assertTrue(row["references"])

    def test_each_case_has_one_row(self):
        from float_site_cases import BITS, CASES as FORMAT_CASES
        found = [n for row in LEDGER.values() for n in (*row["production"], *row["functions"])]
        self.assertEqual(len(found), len(set(found)))
        self.assertLessEqual({*COMPARE, *ARITH, *CASES}, set(found))
        self.assertLessEqual(set(found), {*COMPARE, *ARITH, *CASES, *BITS, *FORMAT_CASES})
        # A function with one of these operations has no verdict, so its evidence is a theorem.
        for row in LEDGER.values():
            self.assertFalse({*CASES} & set(row["production"]))
        self.assertEqual({n for n in EXTREME_CASES}, set(LEDGER["29B12"]["functions"]))
        self.assertEqual(CASES["fuse_to_fma"][3], FUSION)
        self.assertEqual(mul_add()[0], "%3:_(f32) = G_FMUL %0, %1")

    def test_each_theorem_and_test_exists(self):
        source = "\n".join(p.read_text() for p in sorted((ROOT / "GMIR").glob("FP*.lean")))
        audited = "\n".join((ROOT / p).read_text() for p in AXIOM_LISTS)
        for key, row in LEDGER.items():
            for name in row["mathematics"]:
                with self.subTest(key=key, theorem=name):
                    self.assertRegex(source, rf"theorem (?:\w+\.)*{re.escape(name.split('.')[-1])}\b")
                    self.assertRegex(audited, rf"#print axioms {re.escape(name)}\n")
            for name in row["references"]:
                with self.subTest(key=key, test=name):
                    module, group, test = name.split(".")
                    self.assertTrue(callable(getattr(getattr(importlib.import_module(module), group), test, None)))


if __name__ == "__main__":
    unittest.main()
