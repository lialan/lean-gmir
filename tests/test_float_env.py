"""The environment, rounding and denormal modes of floating-point operations (Phase 2.9, 29A09 to 29A12).

`Environment` and `Execution` use Python only. `Lean` checks tests/RegionFloatMode.lean, compares its programs with
the import of tests/mode_cases.py, and compares the Lean functions with the Python executor. `Production` runs
`gmir diff` and strict replay.
"""
from fractions import Fraction
import json
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import dependencies
import float_env
import proof
import region_capture
import region_float as rf
import region_replay
import target
from float_arith_cases import binary, fcmp, test
from float_site_cases import CASES, trip, wide
from float_env import Mode, Modes
from float_format import Gap
from mode_cases import LIMITS, MODE_CASES, limited, machine_mode, moded
from region_choice import behaviors, refines
from region_core.canon import loads
from region_float import BFLOAT, DOUBLE, FLUSHES, FORMATS, HALF, SINGLE, Env, Unsupported
from region_program import Program, location
from test_region_replay import edit, reseal
from test_regions import gmir

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
KINDS = ("ieee", "preservesign", "positivezero")
SAMPLE = [0, 0x8000, 1, 0x8001, 0x3FF, 0x400, 0x3C00, 0x7C00, 0x7C01, 0x7E01, 0x7F81]


def snapshot(lines, attribute=None):
    return moded({"f": (lines, attribute)})


def program(lines, attribute=None):
    return rf.program_of(snapshot(lines, attribute), "f")


class Environment(unittest.TestCase):
    def gap(self, text, reason, name="f"):
        with self.assertRaisesRegex(Gap, reason):
            float_env.read(text, name)

    def test_the_forms_of_the_attribute(self):
        """29A10, 29A11: each example of LangRef.md, "denormal_fpenv", and the forms that llvm-as upgrades."""
        ieee, flush, plus = Mode(), Mode("preservesign", "preservesign"), Mode("positivezero", "positivezero")
        table = {None: Modes(), "ieee": Modes(), "ieee|ieee": Modes(), "preservesign": Modes(flush, flush),
                 "float: preservesign": Modes(ieee, flush),
                 "dynamic, float: preservesign|ieee": Modes(Mode("dynamic", "dynamic"), Mode("preservesign", "ieee")),
                 "ieee|ieee, float: preservesign|preservesign": Modes(ieee, flush),
                 "ieee|dynamic, float: preservesign|ieee": Modes(Mode("ieee", "dynamic"), Mode("preservesign", "ieee")),
                 "positivezero|ieee, float: ieee|positivezero": Modes(Mode("positivezero", "ieee"), Mode("ieee", "positivezero"))}
        for attribute, want in table.items():
            with self.subTest(attribute=attribute):
                self.assertEqual(float_env.read(snapshot(trip("f16"), attribute), "f"), want)
        text = snapshot(trip("f16")).replace("attributes #1 = { ", 'attributes #1 = { "denormal-fp-math-f32"="positive-zero" ')
        self.assertEqual(float_env.read(text, "f"), Modes(ieee, plus))
        self.assertEqual([Modes(ieee, flush).of(f) for f in FORMATS], [ieee, ieee, flush, ieee])

    def test_a_wrong_printed_form_is_unknown(self):
        for words in ("denormal_fpenv", "denormal_fpenv ( )", "denormal_fpenv ( new )", "denormal_fpenv ( ieee , )",
                      "denormal_fpenv ( , float : ieee )", "denormal_fpenv ( ieee float : ieee )",
                      "denormal_fpenv ( double : ieee )", "denormal_fpenv ( ieee | ieee | ieee )",
                      "denormal_fpenv ( ieee ) denormal_fpenv ( ieee )"):
            with self.subTest(words=words), self.assertRaisesRegex(Gap, "fp-environment-unknown"):
                float_env.attribute(words.split())

    def test_the_two_sources_must_agree(self):
        """29A11: SIMode has a false field for `preservesign` only. A field that LLVM does not print is true."""
        text = snapshot(trip("f16"), "float: preservesign")
        float_env.read(text, "f")
        self.gap(text.replace(machine_mode("float: preservesign"), ""), "fp-environment-mismatch: fp32-input")
        self.gap(text.replace("fp32-output-denormals: false", "fp32-output-denormals: true"), "mismatch: fp32-output")
        self.gap(text.replace("fp32-input", "fp64-fp16-input"), "fp-environment-mismatch")
        self.gap(text.replace("fp32-input-denormals: false", "fp32-input-denormals: maybe"), "fp-environment-unknown")
        self.gap(text.replace("fp32-input-denormals: false", "fp32-round: 1"), "fp-environment-unknown: machine")

    def test_a_missing_environment_is_unknown(self):
        """29A11: there is no default for a snapshot without its IR function."""
        text = snapshot(trip("f16"))
        self.gap(text[text.index("---\nname:"):], "fp-environment-unknown")
        self.gap(text.replace("define void @f(", "define void @g("), "fp-environment-unknown: no IR definition")
        with self.assertRaisesRegex(Unsupported, "fp-environment-unknown"):
            rf.program_of(text[text.index("---\nname:"):], "f")

    def test_the_ieee_mode_of_a_shader(self):
        """SIModeRegisterDefaults.h: a shader has IEEE = false, unless "amdgpu-ieee" gives a value."""
        text = snapshot(trip("f16"))
        for convention, ok in (("amdgpu_kernel", True), ("amdgpu_gfx", True), ("amdgpu_ps", False), ("amdgpu_cs", False)):
            changed = text.replace("define void", f"define {convention} void")
            with self.subTest(convention=convention):
                self.assertEqual(rf.environment(changed, "f"), None if ok else "fp-environment: ieee")
        changed = text.replace("define void", "define amdgpu_ps void").replace(
            "attributes #1 = { ", 'attributes #1 = { "amdgpu-ieee"="true" ')
        self.assertIsNone(rf.environment(changed, "f"))

    @fx.real_library_check
    def test_strict_and_dynamic(self):
        """29A12: no program for `strictfp` or for a dynamic mode that an operation uses."""
        text = snapshot(trip("f16")).replace("attributes #1 = { ", "attributes #1 = { strictfp ")
        self.gap(text, "fp-environment: strictfp")
        with self.assertRaisesRegex(Unsupported, "denormal mode is dynamic"):
            program(trip("f16"), "dynamic")
        with self.assertRaisesRegex(Unsupported, "denormal mode is dynamic"):
            program(trip("f16"), "float: ieee|dynamic")
        # A canonicalize with an output flush only: LangRef.md has two texts that do not agree.
        for attribute, ok in (("preservesign|ieee", False), ("ieee|preservesign", True), ("preservesign", True)):
            lines = MODE_CASES["canonicalize_flush"][1]
            with self.subTest(attribute=attribute):
                if ok:
                    program(lines, attribute)
                else:
                    with self.assertRaisesRegex(Unsupported, "output flush only"):
                        program(lines, attribute)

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

    def test_an_access_to_the_environment_is_not_removed(self):
        """29A12: the import names the instruction. Nothing uses its result, and it stays in the graph."""
        program(limited())
        for name, (reason, line) in LIMITS.items():
            with self.subTest(name=name):
                with self.assertRaises(Unsupported) as caught:
                    program(limited(line))
                self.assertEqual(str(caught.exception), reason)
                graph = region_replay.project(snapshot(limited(line)), "f", "old")[2].doc
                self.assertEqual(float_env.reported(graph), reason)
                self.assertEqual(len(graph["instrs"]), 5)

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
        """29A09, 29A10: each pair of formats, each input mode and each output mode."""
        rng, pairs = random.Random(10), [(a, b) for a in FORMATS.values() for b in FORMATS.values() if a.width != b.width]
        self.assertEqual(len(pairs), 10)
        for a, b in pairs:
            for i in KINDS:
                for o in KINDS:
                    for x in patterns(rng, a, b, 60):
                        self.assertEqual(rf.permitted(a, b, x, Env(), FLUSHES[i], FLUSHES[o]),
                                         Reference.results(a.name, b.name, o, i, x), (a.name, b.name, i, o, hex(x)))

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
            for i in FLUSHES.values():
                for o in FLUSHES.values():
                    self.assertEqual(rf.permitted(a, b, x, Env(), i, o), rf.permitted(a, b, x))

    def test_cases(self):
        """Each pair has the expected result, which LangRef.md gives before the run."""
        for name, (attribute, old, new, expected, witness) in MODE_CASES.items():
            sides = program(old, attribute), program(new, attribute)
            reads = "COPY $vgpr0" in old[0]
            for x in [witness] if witness is not None else SAMPLE if reads else [0]:
                with self.subTest(name=name, x=hex(x)):
                    self.assertEqual(refines(*(behaviors(p.at(Env()), {(32, location("$vgpr0")): x}) for p in sides)), expected)

    def test_the_mode_is_a_part_of_the_program(self):
        """29A11: one body has a different program in each mode that changes an operation of it."""
        lines = trip("f16")
        seen = {json.dumps(program(lines, m).echo()) for m in (
            None, "preservesign", "positivezero", "ieee|preservesign", "preservesign|ieee", "float: preservesign")}
        self.assertEqual(len(seen), 6)
        self.assertEqual(program(lines).echo(), program(lines, "ieee|ieee, float: ieee|ieee").echo())
        self.assertEqual(program(lines, "float: preservesign").echo()["blocks"][0]["insts"][2:4],
                         [["castIn", "ieee", "preservesign", "f16", "f32", 2, 1],
                          ["castIn", "preservesign", "ieee", "f32", "f16", 3, 2]])
        # The bit operations have one program in all modes.
        bits = CASES["double_neg"][0]
        self.assertEqual(program(bits).echo(), program(bits, "preservesign").echo())


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def lean(self, path):
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                             env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
        if run.returncode:
            self.fail(f"lean exited with {run.returncode}\n{run.stdout[:6000]}\n{run.stderr[:2000]}")
        return run.stdout

    def test_theorems_are_about_the_imported_programs(self):
        output = self.lean("tests/RegionFloatMode.lean")
        self.assertNotIn("sorry", output)
        audits = dict(re.findall(r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output))
        for name, axioms in audits.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)
        self.assertLessEqual({"RegionFloatModeTest." + name for name in MODE_CASES}, audits.keys())
        self.assertLessEqual({"GMIR." + name for name in (
            "FPFormat.round_nearest", "FPFormat.round_even", "castValue_round", "castIn_value_iff", "input_boundary",
            "trip_valid_single")}, audits.keys())
        table, = [json.loads(x) for x in output.splitlines() if x.startswith("{")]
        want = {name: [program(old, m).echo(), program(new, m).echo()] for name, (m, old, new, *_) in MODE_CASES.items()}
        self.assertEqual(table, want)
        # The direction of each theorem is the expected result of the case.
        text = (ROOT / "tests/RegionFloatMode.lean").read_text()
        for name, (_, _, _, expected, _) in MODE_CASES.items():
            statement = re.search(rf"theorem {name} : (.*?) :=", text, re.S)[1]
            self.assertIn(".Refines (" if expected else ".Refuted (", statement, name)

    def test_the_lean_functions_give_the_same_results(self):
        rng, rows, want = random.Random(12), [], []
        lean = {f: "FPFormat" + f.lean for f in FORMATS.values()}
        for a in FORMATS.values():
            for b in FORMATS.values():
                if a.width == b.width:
                    continue
                for x in patterns(rng, a, b, 24):
                    i, o, n = rng.choice(list(FLUSHES.values())), rng.choice(list(FLUSHES.values())), rng.getrandbits(3)
                    rows.append(f"castIn env {i.lean} {o.lean} {lean[a]} {lean[b]} {x} {n}")
                    want.append(rf.Cast(Env(), a, b, i, o)(x, n))
            for x in (1, a.signbit | 1, (1 << a.frac) - 1, 1 << a.frac, a.signbit | 1 << a.frac, a.nan(0, 0, 1)):
                for i in FLUSHES.values():
                    for o in FLUSHES.values():
                        for n in (0, 1):
                            rows.append(f"canonIn env {i.lean} {o.lean} {lean[a]} {x} {n}")
                            want.append(rf.Canon(Env(), a, i, o)(x, n))
        parts = [rows[k:k + 100] for k in range(0, len(rows), 100)]
        text = ("import GMIR.FPMode\nopen GMIR Lean\nset_option maxRecDepth 100000\n"
                "def env : FPEnv := ⟨fun _ _ _ => false, fun _ => none, false, false⟩\n"
                + "".join(f"#eval IO.println (toJson ([{', '.join(p)}] : List Nat)).compress\n" for p in parts))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Values.lean"
            path.write_text(text)
            got = [x for line in self.lean(path).splitlines() for x in json.loads(line)]
        self.assertEqual([(r, g, w) for r, g, w in zip(rows, got, want, strict=True) if g != w], [])


@fx.real_library_check
class Production(unittest.TestCase):
    """29A11 and 29A12 with `gmir diff` and strict replay. All tests use the evidence of one run."""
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
        # The two sides run in different environments, or one side does not show its environment.
        cls.pairs["mode_changed"] = (neg, None), (right, "preservesign")
        cls.pairs["mode32_changed"] = (neg, "preservesign"), (right, "preservesign, float: ieee")
        for name, (_, line) in LIMITS.items():
            cls.pairs["removed_" + name] = (limited(line), None), (limited(), None)
        for name in ("strict_add", "set_rounding", "round_upward"):
            kept = [*limited(LIMITS[name][1])[:3], "%4:_(i32) = G_BITCAST %1(f32)",
                    "%5:_(i32) = G_CONSTANT i32 -2147483648", "%6:_(i32) = G_XOR %4, %5", "$vgpr0 = COPY %6(i32)"]
            cls.pairs["kept_" + name] = (limited(LIMITS[name][1]), None), (kept, None)
        for name, (m, old, new, *_) in MODE_CASES.items():
            cls.pairs["case_" + name] = (old, m), (new, m)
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

    def test_two_environments_have_no_claim(self):
        for name in ("mode_changed", "mode32_changed"):
            self.assertEqual((*self.found(name), self.rows[name]["reason"]), ("UNSUPPORTED", None, "target-mismatch"))

    def test_the_report_names_the_limit(self):
        """29A12: also if only one side has the instruction and nothing uses its result."""
        for name, row in self.rows.items():
            kind, _, limit = name.partition("_")
            if kind in ("removed", "kept"):
                with self.subTest(name=name):
                    self.assertEqual((*self.found(name), row["reason"]), ("UNSUPPORTED", None, LIMITS[limit][0]))

    def test_a_conversion_in_another_mode_has_no_verdict(self):
        """WAITS FOR 29-A: a function verdict in a denormal mode that is not the default one."""
        for name, (mode, *_) in MODE_CASES.items():
            if mode is not None:
                self.assertNotIn("PROVED", self.found("case_" + name), name)
                self.assertNotIn("REFUTED", self.found("case_" + name), name)

    def test_a_conversion_in_the_default_mode_has_no_wrong_verdict(self):
        """A wrong pair is refuted. A correct pair can be without a proof, because the search has no step for each constant."""
        for name, (mode, _, _, expected, _) in MODE_CASES.items():
            if mode is None and expected:
                self.assertNotIn("REFUTED", self.found("case_" + name), name)
            elif mode is None:
                self.assertEqual(self.found("case_" + name), ("REFUTED",) * 2, name)

    def test_strict_replay(self):
        run = gmir("replay", "--evidence", self.out, "--strict")
        self.assertEqual(run.returncode, 0, run.stdout[-3000:] + run.stderr[-3000:])
        self.assertEqual(json.loads(run.stdout)["status"], "ACCEPTED")

    def test_a_proof_does_not_move_to_another_environment(self):
        """29A11: the snapshots of the evidence get another mode, or no mode. The proof files do not change."""
        source, = self.out.glob("evidence/*-proved_default")
        ident = loads((source / "capture.json").read_bytes())
        names = sorted(k for k, x in ident["snapshots"].items() if "sha256" in x)
        self.assertEqual(len(names), 2)
        for attribute in ("preservesign", "float: preservesign", None):
            for side in (names, names[:1], names[1:]):
                with self.subTest(attribute=attribute, side=side), tempfile.TemporaryDirectory() as tmp:
                    run = Path(tmp) / "run"
                    (run / "evidence").mkdir(parents=True)
                    for part in ("snapshots", "evidence/" + source.name):
                        subprocess.run(["cp", "-r", self.out / part, run / part], check=True)
                    for path in self.out.glob("*.*"):
                        if path.suffix in (".mir", ".gmir"):
                            (run / path.name).write_bytes(path.read_bytes())
                    path = run / "evidence" / source.name

                    def change(doc):
                        for name in side:
                            text = (run / "snapshots" / doc["snapshots"][name]["sha256"]).read_text()
                            bodies = {n: p[0 if name == "base.before" else 1] for n, p in self.pairs.items()}
                            if attribute:
                                bodies["proved_default"] = bodies["proved_default"][0], attribute
                                text = moded(bodies)
                            else:
                                text = text.replace("define void @proved_default(", "define void @other(")
                            doc["snapshots"][name]["sha256"] = region_capture.store(run, text.encode())
                    edit(path, "capture.json", change)
                    reseal(path)
                    with self.assertRaises(proof.Rejected) as caught:
                        region_replay.strict(path)
                    # The mode is a part of the target profile, and strict replay reads the profile again.
                    self.assertRegex(str(caught.exception), r": (profile|graph)\.(old|new)\.json")


if __name__ == "__main__":
    unittest.main()
