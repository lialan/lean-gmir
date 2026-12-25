"""The environment and the denormal modes in the programs of `region_float.program_of` (Phase 2.9, 29A09 to 29A12).

test_float_modes.py has the acceptance tests of the function pipeline. This file has the tests of the programs and of their
executor, which have a site for each operation, and of the bit operations in each mode. `Environment` and `Execution` use Python
only. `Lean` compares the Lean functions with the Python executor. `Production` runs `gmir diff` and strict replay.
"""
from fractions import Fraction
import json
import os
from pathlib import Path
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
from mode_cases import LIMITS, PROVED, REFUTED, limited, moded
from region_choice import refines
from explicit_semantics import behaviors
from region_float import FORMATS, HALF, SINGLE, Env, Unsupported
from region_program import Program, location
from test_regions import gmir

ROOT = Path(__file__).resolve().parents[1]
MODE_CASES = {name: case for name, case in mode_cases.build().items() if case[4] in (PROVED, REFUTED)}
def snapshot(lines, attribute=None):
    return moded({"f": (lines, attribute)})


def program(lines, attribute=None):
    return rf.program_of(snapshot(lines, attribute), "f")


class Environment(unittest.TestCase):
    def test_choice_reasons_by_site(self):
        keys = ["G_UITOFP:i32:bf16", "G_SITOFP:i64:bf16", "FP_REWRITE:f32:contract,afn:expr:operand",
                "FP_HOLE:f32:G_FDIV:arcp", "G_IMPLICIT_DEF"]
        graph = dict(instrs=[dict(id=k, opKey=key, effects=dict(unknowns=["nondeterministic-value"]))
                             for k, key in enumerate(keys)])
        reason = float_env.unresolved({"old": graph})
        self.assertEqual(reason.count("no precision contract"), 2)
        for k, key in enumerate(keys[:4]):
            label = "environment readings" if k < 2 else "no precision contract"
            self.assertIn(f"{label} at old/{k}={key}", reason)
        self.assertNotIn(keys[-1], reason)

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

    def test_arithmetic_and_comparisons_read_static_modes(self):
        root = wide("f32", "$vgpr0", "%1:_(f32) = G_FSQRT %0", result="%1")
        for lines in (test("f32", fcmp("f32", "oeq")), root, *(
                binary("f32", op, "1.0") for op in ("G_FADD", "G_FSUB", "G_FMUL", "G_FDIV"))):
            for attribute in ("preservesign", "positivezero", "float: preservesign", "ieee|preservesign"):
                with self.subTest(line=lines[-3], attribute=attribute):
                    doc = region_replay.project(snapshot(lines, attribute), "f", "old")[2].doc
                    self.assertEqual(rf.FPProgram(doc).echo(), program(lines, attribute).echo())
            with self.assertRaisesRegex(Unsupported, "dynamic"):
                program(lines, "dynamic")

    def test_an_access_to_the_environment_has_no_program(self):
        """29A12: the import names the instruction. Nothing uses its result."""
        program(limited())
        for name, (_, reason, line) in LIMITS.items():
            with self.subTest(name=name):
                with self.assertRaises(Unsupported) as caught:
                    program(limited(line))
                self.assertEqual(str(caught.exception), reason)

    def test_quoted_text_is_not_a_mode(self):
        text = snapshot(trip("f16")).replace("attributes #1 = { ", 'attributes #1 = { "note"=" denormal_fpenv ( positivezero ) " ')
        self.assertIn('"note"', text)
        self.assertEqual(float_env.read(text, "f"), Modes())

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


class Execution(unittest.TestCase):
    def test_each_mode_of_each_conversion(self):
        for purpose, (a, b, x, modes, reading, n, want, _) in mode_cases.SITES.items():
            w, m, s, t = reading
            env = Env(widened=w, mandated=m, same_sign=s, stepped=t)
            site = rf.Cast(env, FORMATS[a], FORMATS[b], modes) if b else rf.Canon(env, FORMATS[a], modes)
            self.assertEqual(site(x, n), want, purpose)
            if b and not w:
                self.assertEqual(rf.permitted(FORMATS[a], FORMATS[b], x, env, modes),
                                 Reference.results(a, b, modes[-1], modes[0], x), purpose)

    def test_one_rounding(self):
        # The lower significand is odd. At the midpoint the upper value wins.
        for a, b in mode_cases.PAIRS:
            f, g = FORMATS[a], FORMATS[b]
            if f.width > g.width:
                x = (f.bias << f.frac) + (3 << (f.frac - g.frac - 1))
                want = (g.bias << g.frac) + 2
                self.assertEqual(Reference.results(a, b, "ieee", "ieee", x), {want})
                self.assertEqual(rf.cast_value(f, g, x), want)

    def test_a_nan_does_not_depend_on_the_mode(self):
        modes = ("positivezero", "ieee", "ieee", "preservesign")
        want = float_model.convert("f16", "f32", 0xfc01, float_model.Target())
        self.assertEqual(rf.permitted(HALF, SINGLE, 0xfc01, Env(), modes), set(want))

    def test_cases(self):
        for name, (_, attribute, old, new, want) in MODE_CASES.items():
            sides = program(old, attribute), program(new, attribute)
            state = {(32, location("$vgpr0")): mode_cases.live_in(name)} if "COPY $" in "".join(old) else {}
            with self.subTest(name=name):
                self.assertEqual(refines(*(behaviors(p.at(Env()), state) for p in sides)), want == PROVED)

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
        rows, want = [], []
        for a, b, x, modes, reading, n, result, _ in mode_cases.SITES.values():
            flags = " ".join(str(v).lower() for v in reading)
            formats = " ".join(FORMATS[t].lean for t in (a, b) if t)
            name = "castIn" if b else "canonIn"
            rows.append(f"{name} (env {flags}) {' '.join(rf.LEAN[m] for m in modes)} {formats} {x} {n}")
            want.append(result)
        parts = [rows[k:k + 100] for k in range(0, len(rows), 100)]
        text = ("import GMIR.FPMode\nopen GMIR Lean\nset_option maxRecDepth 100000\n"
                "def env (w m s t : Bool) : FPEnv := ⟨fun _ _ _ => false, fun _ => none, w, m, s, t, false, false, false, false, fun _ _ x _ => x, fun _ _ xs _ => xs.headD 0, false⟩\n"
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
