"""The environment and the denormal modes in the programs of `region_float.program_of` (Phase 2.9, 29A09 to 29A12).

test_float_modes.py has the acceptance tests of the function pipeline. This file has the tests of the programs and of their
executor, which have a site for each operation, and of the bit operations in each mode. `Environment` and `Execution` use Python
only. `Lean` compares the Lean functions with the Python executor. `Production` runs `gmir diff` and strict replay.
"""
from fractions import Fraction
import itertools
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import dependencies
import float_env
import float_model
import mode_cases
import region_float as rf
import region_replay
import target
from arith_site_cases import binary, fcmp, test
from float_site_cases import CASES, trip, wide
from float_env import Mode, Modes
from float_format import READINGS
from mode_cases import LIMITS, PROVED, REFUTED, limited, moded
from region_choice import behaviors, refines
from region_float import BFLOAT, DOUBLE, FORMATS, HALF, SINGLE, Env, Unsupported
from region_program import Program, location
from test_regions import gmir

ROOT = Path(__file__).resolve().parents[1]
MODE_CASES = {name: case for name, case in mode_cases.build().items() if case[4] in (PROVED, REFUTED)}
KINDS = ("ieee", "preservesign", "positivezero")
SAMPLE = [0, 0x8000, 1, 0x8001, 0x3FF, 0x400, 0x3C00, 0x7C00, 0x7C01, 0x7E01, 0x7F81]
# The targets that differ in the open points of the modes only.
TARGETS = [Env(widened=w, mandated=m, same_sign=s, stepped=t) for w, m, s, t in READINGS]


def snapshot(lines, attribute=None):
    return moded({"f": (lines, attribute)})


def program(lines, attribute=None):
    return rf.program_of(snapshot(lines, attribute), "f")


class Environment(unittest.TestCase):
    def test_the_old_form_of_the_attribute(self):
        """29A10, 29A11: a form that llvm-as upgrades."""
        ieee, plus = Mode(), Mode("positivezero", "positivezero")
        text = snapshot(trip("f16")).replace("attributes #1 = { ", 'attributes #1 = { "denormal-fp-math-f32"="positive-zero" ')
        self.assertEqual(float_env.read(text, "f"), Modes(ieee, plus))

    def test_a_missing_environment_is_unknown(self):
        """29A11: there is no program for a snapshot without its IR function."""
        text = snapshot(trip("f16"))
        with self.assertRaisesRegex(Unsupported, "fp-environment-unknown"):
            rf.program_of(text[text.index("---\nname:"):], "f")

    def test_the_ieee_mode_of_a_shader(self):
        """SIModeRegisterDefaults.h: the attribute "amdgpu-ieee" gives the value of a shader too."""
        text = snapshot(trip("f16")).replace("define void", "define amdgpu_ps void")
        self.assertEqual(rf.environment(text, "f"), "fp-environment: ieee")
        self.assertIsNone(rf.environment(text.replace("attributes #1 = { ", 'attributes #1 = { "amdgpu-ieee"="true" '), "f"))

    @fx.real_library_check
    def test_strict_and_dynamic(self):
        """29A12: no program for `strictfp` or for a dynamic mode that an operation uses."""
        text = snapshot(trip("f16")).replace("attributes #1 = { ", "attributes #1 = { strictfp ")
        with self.assertRaisesRegex(Unsupported, "fp-environment: strictfp"):
            rf.program_of(text, "f")
        for attribute in ("dynamic", "float: ieee|dynamic"):
            with self.subTest(attribute=attribute), self.assertRaisesRegex(Unsupported, "a dynamic denormal mode"):
                program(trip("f16"), attribute)
        # A canonicalize has a program in each mode. `FPEnv.mandated` is the open point of an output flush.
        for attribute in ("preservesign|ieee", "ieee|preservesign", "preservesign"):
            program(MODE_CASES["canonicalize_flush"][2], attribute)

    def test_arithmetic_and_a_comparison_need_the_default_mode(self):
        """The two sources agree, so only the mode is the gap. GMIR has no meaning for these operations in another mode."""
        root = wide("f32", "$vgpr0", "%1:_(f32) = G_FSQRT %0", result="%1")
        for lines in (test("f32", fcmp("f32", "oeq")), root, *(
                binary("f32", op, "1.0") for op in ("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV"))):
            program(lines, "ieee|ieee")
            for attribute in ("preservesign", "positivezero", "dynamic", "float: preservesign", "ieee|preservesign"):
                with self.subTest(line=lines[-3], attribute=attribute):
                    float_env.read(snapshot(lines, attribute), "f")
                    with self.assertRaisesRegex(Unsupported, "fp-environment: a denormal mode"):
                        program(lines, attribute)
                    with self.assertRaises(Unsupported):
                        Program(region_replay.project(snapshot(lines, attribute), "f", "old")[2].doc)

    def test_an_access_to_the_environment_has_no_program(self):
        """29A12: the import names the instruction. Nothing uses its result."""
        program(limited())
        for name, (_, reason, line) in LIMITS.items():
            with self.subTest(name=name):
                with self.assertRaises(Unsupported) as caught:
                    program(limited(line))
                self.assertEqual(str(caught.exception), reason)

    def test_a_function_header_with_a_colon(self):
        text = snapshot(trip("f16")).replace("attributes #1 = { ", "attributes #1 = { memory(argmem: read) ")
        self.assertIn("memory ( argmem : read )", target.describe(text)["functions"]["f"]["header"])

    def test_the_file_is_a_checker_file(self):
        for name in ("integration/float_env.py", "GMIR/FPMode.lean", "GMIR/FPRound.lean", "GMIR/FPModeTrip.lean"):
            self.assertIn(name, dependencies.checker_files())


class Reference:
    """The permitted results for a value that is not a NaN, by a search. It shares no code with region_float.py.

    LangRef.md, "denormal_fpenv": an input subnormal is zero in a flushing mode, and an output subnormal can be zero.
    """
    SIZES = {"f16": (5, 10), "bf16": (8, 7), "f32": (8, 23), "f64": (11, 52)}

    @classmethod
    def value(cls, name, magnitude):
        exponent, fraction = cls.SIZES[name]
        e, m = divmod(magnitude, 1 << fraction)
        return Fraction(2) ** (max(e, 1) + 1 - (1 << (exponent - 1)) - fraction) * (m + (1 << fraction) * (e > 0))

    @classmethod
    def nearest(cls, name, value):
        """Bisection over the magnitudes. The infinity has the place of the next power of two."""
        exponent, fraction = cls.SIZES[name]
        low, high = 0, ((1 << exponent) - 1) << fraction
        if value >= cls.value(name, high):
            return high
        while high - low > 1:
            middle = (low + high) // 2
            low, high = (middle, high) if cls.value(name, middle) <= value else (low, middle)
        below, above = value - cls.value(name, low), cls.value(name, high) - value
        return low if below < above or below == above and low % 2 == 0 else high

    @classmethod
    def results(cls, a, b, output, given, x):
        exponent, fraction = cls.SIZES[a]
        sign, magnitude = divmod(x, 1 << (exponent + fraction))
        if given != "ieee" and 0 < magnitude < 1 << fraction:
            sign, magnitude = sign if given == "preservesign" else 0, 0
        top = ((1 << exponent) - 1) << fraction
        out_exponent, out_fraction = cls.SIZES[b]
        minus = 1 << (out_exponent + out_fraction)
        y = ((1 << out_exponent) - 1) << out_fraction if magnitude == top else cls.nearest(b, cls.value(a, magnitude))
        found = {sign * minus + y}
        if output != "ieee" and 0 < y < 1 << out_fraction:
            found.add(sign * minus if output == "preservesign" else 0)
        return found


def patterns(rng, a, b, count):
    """Boundary patterns of `a`, and random ones near the range and near the middles of `b`."""
    yield from (s | x for s in (0, a.signbit) for x in (
        0, 1, (1 << a.frac) - 1, 1 << a.frac, (a.top << a.frac) - 1, a.top << a.frac))
    for _ in range(count):
        e = min(max(rng.randrange(-b.bias - b.frac - 3, b.bias + 4) + a.bias, 0), a.top - 1)
        drop = max(a.frac - b.frac, 0)
        low = rng.choice((rng.getrandbits(a.frac), rng.getrandbits(b.frac + 1) << max(drop - 1, 0),
                          (rng.getrandbits(b.frac + 1) << max(drop - 1, 0)) + rng.choice((-1, 1)))) % (1 << a.frac)
        yield rng.getrandbits(1) * a.signbit | e << a.frac | low


class Execution(unittest.TestCase):
    def test_each_mode_of_each_conversion(self):
        """29A09, 29A10: each pair of formats, each input mode and each output mode, in each reading of `flush-widened`."""
        rng, pairs = random.Random(10), [(a, b) for a in FORMATS.values() for b in FORMATS.values() if a.width != b.width]
        self.assertEqual(len(pairs), 10)
        for a, b in pairs:
            for i, w, u, o in itertools.product(KINDS, KINDS, KINDS, KINDS):
                for x in patterns(rng, a, b, 20):
                    for env, given in ((Env(), i), (Env(widened=True), w), (Env(widened=True, stepped=True), w)):
                        want = Reference.results(a.name, b.name, o, given, x)
                        if env.widened and (a, b) == (DOUBLE, BFLOAT):
                            # The lowering has an f32 value, in the modes `w` and `u`. float_model.py calculates each step.
                            steps = float_model.Target(widened=True, stepped=env.stepped, base=(o, i), single=(u, w))
                            want = set(float_model.convert(a.name, b.name, x, steps))
                        self.assertEqual(rf.permitted(a, b, x, env, (i, w, u, o)), want, (a.name, b.name, i, w, u, o, hex(x)))

    def test_one_rounding(self):
        """29A09: `f64` to `bf16` and the other narrow conversions have the nearest value, ties to even."""
        rng = random.Random(9)
        for a, b in ((DOUBLE, BFLOAT), (DOUBLE, HALF), (DOUBLE, SINGLE), (SINGLE, HALF), (SINGLE, BFLOAT)):
            different = 0
            for x in patterns(rng, a, b, 1500):
                want, = Reference.results(a.name, b.name, "ieee", "ieee", x)
                self.assertEqual(rf.cast_value(a, b, x), want, (a.name, b.name, hex(x)))
                cut = [y for y in (want - 1, want) if y >= 0 and not b.is_nan(y) and b.exponent(y) != b.top
                       and abs(b.value(y)) <= abs(a.value(x))] if a.exponent(x) != a.top else [want]
                different += bool(cut) and cut[-1] != want
            self.assertGreater(different, 100, "no case separates truncation")

    def test_a_nan_does_not_depend_on_the_mode(self):
        for a, b in ((HALF, SINGLE), (SINGLE, HALF), (BFLOAT, SINGLE), (DOUBLE, BFLOAT)):
            x = a.nan(1, 0, 1 << (a.frac - 2))
            for modes in itertools.product(KINDS, KINDS, KINDS, KINDS):
                self.assertEqual(rf.permitted(a, b, x, Env(), modes), rf.permitted(a, b, x))

    def test_cases(self):
        """Each pair has the expected result, which LangRef.md gives before the run, in each target."""
        for name, (_, attribute, old, new, want) in MODE_CASES.items():
            sides = program(old, attribute), program(new, attribute)
            inputs = SAMPLE if "COPY $vgpr0" in "".join(old) else [0]
            for env in TARGETS:
                with self.subTest(name=name, env=env):
                    pair = [p.at(env) for p in sides]
                    found = all(refines(*(behaviors(p, {(32, location("$vgpr0")): x}) for p in pair)) for x in inputs)
                    self.assertEqual(found, want == PROVED)

    def test_the_mode_is_a_part_of_the_program(self):
        """29A11: one body has a different program in each mode that changes an operation of it."""
        lines = trip("f16")
        seen = {json.dumps(program(lines, m).echo()) for m in (
            None, "preservesign", "positivezero", "ieee|preservesign", "preservesign|ieee", "float: preservesign")}
        self.assertEqual(len(seen), 6)
        self.assertEqual(program(lines).echo(), program(lines, "ieee|ieee, float: ieee|ieee").echo())
        self.assertEqual(program(lines, "float: preservesign").echo()["blocks"][0]["insts"][2:4],
                         [["castIn", "ieee", "ieee", "ieee", "preservesign", "f16", "f32", 2, 1],
                          ["castIn", "preservesign", "preservesign", "ieee", "ieee", "f32", "f16", 3, 2]])
        # The bit operations have one program in all modes.
        bits = CASES["double_neg"][0]
        self.assertEqual(program(bits).echo(), program(bits, "preservesign").echo())


class Lean(unittest.TestCase):
    """This test runs `lake env lean`, so it needs the built library."""

    def lean(self, path):
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                             env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
        if run.returncode:
            self.fail(f"lean exited with {run.returncode}\n{run.stdout[:6000]}\n{run.stderr[:2000]}")
        return run.stdout

    def test_the_lean_functions_give_the_same_results(self):
        rng, rows, want = random.Random(12), [], []
        lean = {f: "FPFormat" + f.lean for f in FORMATS.values()}

        def add(name, run, formats, modes, x, n):
            env = rng.choice(TARGETS)
            flags = " ".join(str(v).lower() for v in env.reading)
            rows.append(f"{name} (env {flags}) {' '.join(rf.LEAN[m] for m in modes)} {' '.join(lean[f] for f in formats)} {x} {n}")
            want.append(run(env, *formats, modes)(x, n))
        for a in FORMATS.values():
            for b in FORMATS.values():
                if a.width != b.width:
                    for x in patterns(rng, a, b, 24):
                        add("castIn", rf.Cast, (a, b), tuple(rng.choice(KINDS) for _ in range(4)), x, rng.getrandbits(3))
            for x in (1, a.signbit | 1, (1 << a.frac) - 1, 1 << a.frac, a.signbit | 1 << a.frac, a.nan(0, 0, 1)):
                for modes in itertools.product(KINDS, KINDS):
                    for n in (0, 1):
                        add("canonIn", rf.Canon, (a,), modes, x, n)
        parts = [rows[k:k + 100] for k in range(0, len(rows), 100)]
        text = ("import GMIR.FPMode\nopen GMIR Lean\nset_option maxRecDepth 100000\n"
                "def env (w m s t : Bool) : FPEnv := ⟨fun _ _ _ => false, fun _ => none, w, m, s, t, false, false, false, false, fun _ _ x _ => x, fun _ _ xs _ => xs.headD 0⟩\n"
                + "".join(f"#eval IO.println (toJson ([{', '.join(p)}] : List Nat)).compress\n" for p in parts))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Values.lean"
            path.write_text(text)
            got = [x for line in self.lean(path).splitlines() for x in json.loads(line)]
        self.assertEqual([(r, g, w) for r, g, w in zip(rows, got, want, strict=True) if g != w], [])


@fx.real_library_check
class Production(unittest.TestCase):
    """29A11: a bit operation in each mode, with `gmir diff` and strict replay. All tests use the evidence of one run.

    test_float_modes.py has the conversions in each mode, two environments, the limits and the forged evidence."""
    MODES = {"default": None, "flush": "preservesign", "positive": "positivezero", "flush32": "float: preservesign",
             "input": "ieee|preservesign", "dynamic": "dynamic"}

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        neg, right, wrong = *CASES["double_neg"][:2], CASES["drop_abs"][:2]
        cls.pairs = {"proved_" + k: ((neg, m), (right, m)) for k, m in cls.MODES.items()}
        cls.pairs["refuted_flush"] = tuple((x, "preservesign") for x in wrong)
        for k, side in enumerate(("before", "after")):
            (cls.root / (side + ".mir")).write_text(moded({n: p[k] for n, p in cls.pairs.items()}))
        cls.out = cls.root / "out"
        run = gmir("diff", cls.root / "before.mir", cls.root / "after.mir", "--forward", "--output", cls.out)
        if not (cls.out / "report.json").is_file():
            raise AssertionError(run.stdout + run.stderr)
        cls.rows = json.loads((cls.out / "report.json").read_text())["functions"]

    def found(self, name):
        return self.rows[name]["status"], (self.rows[name]["function"] or {}).get("status")

    def test_each_environment_has_its_own_verdict(self):
        """29A11: a bit operation does not depend on the mode. Each mode has its own claim about its own machine."""
        self.assertEqual(self.rows.keys(), self.pairs.keys())
        for k in self.MODES:
            self.assertEqual(self.found("proved_" + k), ("PROVED",) * 2, k)
        self.assertEqual(self.found("refuted_flush"), ("REFUTED",) * 2)
        self.assertEqual(len({self.rows["proved_" + k]["semanticKey"] for k in self.MODES}), len(self.MODES))

    def test_strict_replay(self):
        run = gmir("replay", "--evidence", self.out, "--strict")
        self.assertEqual(run.returncode, 0, run.stdout[-3000:] + run.stderr[-3000:])
        self.assertEqual(json.loads(run.stdout)["status"], "ACCEPTED")


if __name__ == "__main__":
    unittest.main()
