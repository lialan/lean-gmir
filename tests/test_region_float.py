"""Floating-point formats, constants and NaN results (Phase 2.9, 29A01 to 29A08).

`Formats`, `Constants`, `Import` and `Execution` use Python only. `Lean` runs the kernel: it checks
tests/RegionFloat.lean, compares its programs with the import of tests/float_cases.py, and compares
the Lean functions with the Python executor.

The references here use the host only to test the integer code. The product code never does that.
"""
from fractions import Fraction
import json
import os
from pathlib import Path
import random
import re
import struct
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import dependencies
import region_float as rf
from float_cases import CASES, HISTORY, keep, narrow, trip
from region_choice import behaviors, paths, refines
from region_float import BFLOAT, DOUBLE, FORMATS, HALF, SINGLE, Env, Unsupported
from region_program import Program, location
from test_regions import gmir

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CODES = {"f16": "<e", "f32": "<f", "f64": "<d"}
# Extra payloads of an imaginary target, to show that a result does not depend on their absence.
EXTRA = Env({("G_FPEXT:f16:f32", 0x7C01): (5, 1 << 21), ("G_FPTRUNC:f32:f16", 0x7FC00000): (3,)})
ENVS = (Env(), Env(single_nan=True), EXTRA)


def program(lines, **kw):
    return rf.program_of(fx.module({"f": lines}, **kw), "f")


def entry(value):
    return {(32, location("$vgpr0")): value}


def host(f, x):
    """The value of a pattern as the host reads it. bf16 is the upper half of binary32."""
    if f is BFLOAT:
        return struct.unpack("<f", (x << 16).to_bytes(4, "little"))[0]
    return struct.unpack(CODES[f.name], x.to_bytes(f.width // 8, "little"))[0]


class Formats(unittest.TestCase):
    def test_boundary_patterns(self):
        """29A01. GMIR.FPFormat.boundary_classes is the theorem about the same list."""
        self.assertEqual([SINGLE.class_bit(x) for x in (
            0, 0x80000000, 1, 0x007FFFFF, 0x00800000, 0x7F7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7FA00000)],
            [64, 32, 128, 128, 256, 256, 512, 4, 2, 1])
        for f in FORMATS.values():
            inf = f.top << f.frac
            table = {0: 64, f.signbit: 32, 1: 128, f.signbit | 1: 16, (1 << f.frac) - 1: 128, 1 << f.frac: 256,
                     f.signbit | 1 << f.frac: 8, inf - 1: 256, inf: 512, f.signbit | inf: 4,
                     inf | 1 << (f.frac - 1): 2, inf | 1: 1, f.signbit | inf | 1: 1}
            self.assertEqual({x: f.class_bit(x) for x in table}, table, f.name)
            self.assertEqual(len(table), 13)

    def test_the_format_decides_the_value(self):
        """29A02."""
        self.assertEqual((HALF.value(0x3C00), BFLOAT.value(0x3C00)), (1, Fraction(1, 128)))
        self.assertEqual((HALF.class_bit(0x7C01), BFLOAT.class_bit(0x7C01)), (1, 256))
        for f in (HALF, BFLOAT):
            for x in range(1 << 16):
                if f.exponent(x) != f.top:
                    self.assertEqual(float(f.value(x)), host(f, x))

    def test_a_width_is_not_a_format(self):
        self.assertIs(rf.format_of("i32"), SINGLE)
        self.assertIs(rf.format_of("i64"), DOUBLE)
        for ty in ("i16", "s16"):
            with self.assertRaisesRegex(Unsupported, "fp-format-unknown"):
                rf.format_of(ty)


class Constants(unittest.TestCase):
    def test_spellings(self):
        """LangRef.md, "Floating-point constants". The zero sign and each NaN bit stay."""
        table = {
            HALF: {"0xH7C01": 0x7C01, "0xH7E01": 0x7E01, "f0x7C01": 0x7C01, "+snan(0x1)": 0x7C01, "+nan(0x1)": 0x7E01,
                   "+qnan": 0x7E00, "-qnan": 0xFE00, "+inf": 0x7C00, "-inf": 0xFC00, "0.000000e+00": 0, "-0.0": 0x8000,
                   "1.0": 0x3C00, "1.591800e-01": 0x3118, "0x1.0p-24": 1, "0x1.0p0": 0x3C00},
            BFLOAT: {"0xR3C00": 0x3C00, "0xR7F81": 0x7F81, "+snan(0x1)": 0x7F81, "1.000000e+00": 0x3F80,
                     "7.812500e-03": 0x3C00},
            SINGLE: {"f0x7FA00000": 0x7FA00000, "-0.000000e+00": 0x80000000, "0x3FF0000000000000": 0x3F800000,
                     "0x36A0000000000000": 1, "0x7FF0000000000000": 0x7F800000, "-snan(0x200000)": 0xFFA00000},
            DOUBLE: {"0x7FF0000000000001": 0x7FF0000000000001, "f0x8000000000000000": 1 << 63, "+qnan": 0x7FF8 << 48}}
        for f, rows in table.items():
            for text, want in rows.items():
                self.assertEqual(hex(rf.constant(f, text)), hex(want), (f.name, text))

    def test_rejected(self):
        for f, text in ((HALF, "f0x07C01"), (HALF, "0xR3C00"), (BFLOAT, "0xH3C00"), (HALF, "+snan(0x0)"),
                        (HALF, "+nan(0x200)"), (HALF, "qnan"), (HALF, "inf"), (HALF, "65520.0"), (HALF, "1.0e-30"),
                        (SINGLE, "0x7FF0000000000001"), (SINGLE, "0x3FF0000000000001"), (HALF, "1"), (HALF, "")):
            with self.subTest(f=f.name, text=text), self.assertRaises(Unsupported):
                rf.constant(f, text)

    def test_decimal_values(self):
        """Each pattern of the 16-bit formats, and random f32 and f64 values, in exact decimal notation."""
        rng = random.Random(29)
        for f in (HALF, BFLOAT):
            for x in rng.sample(range(f.top << f.frac), 1500):
                self.assertEqual(rf.constant(f, f"{host(f, x):.60e}" if x else "0.0"), x)
        for f in (SINGLE, DOUBLE):
            for _ in range(1000):
                x = rng.randrange(1, f.top << f.frac)
                self.assertEqual(rf.constant(f, "-" + repr(host(f, x)) if "." in repr(host(f, x)) else f"-{host(f, x):.17e}"),
                                 x | f.signbit)


class Import(unittest.TestCase):
    def gap(self, lines, reason, **kw):
        with self.assertRaisesRegex(Unsupported, reason):
            program(lines, **kw)

    def test_the_historical_case_has_no_format(self):
        """29A08: `s16` names no format, so there is no claim. 29D04 repeats this pair with evidence for a format."""
        self.gap(HISTORY[0], "fp-format-unknown")
        for ty in ("s16", "i16"):
            self.gap(trip(ty), "fp-format-unknown")

    def test_the_deterministic_model_accepts_no_conversion(self):
        """The production path has no verdict for these functions until 2.6 C2 connects the choices."""
        for name, (old, new, *_) in CASES.items():
            for lines in (old, new):
                if any(op in s for s in lines for op in rf.OPERATIONS):
                    with self.subTest(name=name), self.assertRaises(Unsupported):
                        Program(rf.graph_of(fx.module({"f": lines}), "f", "old"))

    def test_formats_must_agree(self):
        self.gap(narrow("f16", "%2:_(bf16) = COPY %1(f16)", "%3:_(f32) = G_FPEXT %2(bf16)", "%4:_(i32) = G_BITCAST %3(f32)",
                        result=None, wide="%4"), "fp-format-change")
        self.gap(narrow("f16", "%2:_(bf16) = G_FNEG %1(f16)", "%3:_(i32) = G_ZEXT %2(bf16)", result=None, wide="%3"),
                 "fp-format-mismatch")
        self.gap(["%0:_(bf16) = G_FCONSTANT half 1.0", "%1:_(i32) = G_ZEXT %0(bf16)", "$vgpr0 = COPY %1(i32)"],
                 "fp-format-mismatch")
        self.gap(["%0:_(f64) = COPY $vgpr0_vgpr1", "%1:_(bf16) = G_FPTRUNC %0(f64)", "%2:_(i32) = G_ZEXT %1(bf16)",
                  "$vgpr0 = COPY %2(i32)"], "f64 to bf16")

    def test_a_flag_or_an_undefined_operand_is_a_gap(self):
        self.gap(narrow("f16", "%2:_(f32) = nnan G_FPEXT %1(f16)", "%3:_(i32) = G_BITCAST %2(f32)", result=None, wide="%3"),
                 "fp-flags")
        self.gap(narrow("f16", "%2:_(f16) = nsz G_FNEG %1", result="%2"), "fp-flags")
        self.gap(narrow("f16", "%2:_(f16) = G_FNEG undef %1(f16)", result="%2"), "fp-undef-operand")
        self.gap(["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = G_ADD %0, %0", "$vgpr0 = COPY %1(f32)"], "fp-operand")
        self.gap(["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = G_FADD %0, %0", "$vgpr0 = COPY %1(f32)"], "fp-operand")

    def test_the_environment_must_be_shown(self):
        text = fx.module({"f": trip("f16")})
        self.assertIsNone(rf.environment(text, "f"))
        for attribute in ('denormal_fpenv(preservesign)', 'denormal_fpenv(dynamic)', 'strictfp',
                          '"no-nans-fp-math"="true"', '"amdgpu-ieee"="false"'):
            changed = text.replace("attributes #0 = { ", "attributes #0 = { " + attribute + " ")
            with self.subTest(attribute=attribute), self.assertRaisesRegex(Unsupported, "fp-environment"):
                rf.program_of(changed, "f")
        # A form that the reader of the IR does not know is also a gap.
        changed = text.replace("attributes #0 = { ", "attributes #0 = { denormal_fpenv(float: preservesign) ")
        with self.assertRaisesRegex(Unsupported, "fp-environment"):
            rf.program_of(changed, "f")
        for mode, ok in (("fp32-input-denormals: false", False), ("fp64-fp16-output-denormals: false", False),
                         ("ieee: false", False), ("new-mode: true", False), ("fp32-input-denormals: true", True)):
            changed = text.replace("body:", f"machineFunctionInfo:\n  mode:\n    {mode}\nbody:")
            with self.subTest(mode=mode):
                self.assertEqual(rf.environment(changed, "f") is None, ok)
        dump = text[text.index("---\nname:"):]
        self.assertRegex(rf.environment(dump, "f"), "fp-environment-unknown")

    def test_a_bit_operation_needs_no_environment(self):
        text = fx.module({"f": CASES["double_neg"][0]}).replace("attributes #0 = { ", "attributes #0 = { strictfp ")
        self.assertRegex(rf.environment(text, "f"), "strictfp")
        rf.program_of(text, "f")

    def test_an_undefined_value_and_a_phi(self):
        """A value with an FP type goes through the choice sites and the edges of the integer model."""
        p = program(["bb.0:", "successors: %bb.1", "%0:_(f32) = COPY $vgpr0", "%1:_(f32) = G_IMPLICIT_DEF",
                     "%2:_(f32) = G_FREEZE %1", "G_BR %bb.1", "bb.1:", "%3:_(f32) = G_PHI %0(f32), %bb.0",
                     "%4:_(f32) = G_FABS %3", "$vgpr0 = COPY %4(f32)", "$vgpr1 = COPY %2(f32)"])
        self.assertEqual([i[0] for i in p.blocks[0][0]], [32, "pick", "freeze"])
        self.assertFalse(p.ambiguous)

    def test_every_source_file_is_classified(self):
        self.assertIn("integration/region_float.py", dependencies.checker_files())
        self.assertIn("GMIR/FPSemantics.lean", dependencies.checker_files())


class Reference:
    """The permitted NaN results as sets of bit strings. It shares no code with region_float.py.

    LangRef.md, "Behavior of Floating-Point NaN values": the sign is free. The rest is the preferred
    NaN, the quieted operand, the unchanged operand, or a quiet NaN with a payload of the target.
    `fpext` and `fptrunc` move the payload at its high end. A result with a zero fraction is not a NaN.
    """
    SIZES = {"f16": (5, 10), "bf16": (8, 7), "f32": (8, 23), "f64": (11, 52)}

    @classmethod
    def conversion(cls, a, b, x, extra=()):
        (ea, fa), (eb, fb) = cls.SIZES[a], cls.SIZES[b]
        text = format(x, f"0{1 + ea + fa}b")
        fraction = text[1 + ea:]
        assert set(text[1:1 + ea]) == {"1"} and "1" in fraction
        moved = (fraction + "0" * fb)[:fb]
        found = {"1" + "0" * (fb - 1), "1" + moved[1:], moved, *("1" + format(p, f"0{fb - 1}b") for p in extra)}
        return {int(s + "1" * eb + rest, 2) for s in "01" for rest in found if "1" in rest}


class Execution(unittest.TestCase):
    def test_permitted_results(self):
        """29A04: each NaN of the 16-bit formats, and random NaNs of the others."""
        rng = random.Random(8)
        pairs = [(a, b) for a in FORMATS.values() for b in FORMATS.values()
                 if a.width != b.width and (a, b) != (DOUBLE, BFLOAT)]
        self.assertEqual(len(pairs), 9)
        for a, b in pairs:
            fractions = range(1, 1 << a.frac) if a.width == 16 else [1, (1 << a.frac) - 1, 1 << (a.frac - 1), *(
                rng.randrange(1, 1 << rng.randrange(1, a.frac + 1)) for _ in range(500))]
            for fraction in fractions:
                x = a.top << a.frac | fraction | rng.choice((0, a.signbit))
                extra = rng.choice(((), (1, 6)))
                env = Env({(rf.cast_key(a, b), x): extra})
                self.assertEqual(rf.permitted(a, b, x, env), Reference.conversion(a.name, b.name, x, extra), (a, b, hex(x)))

    def test_values(self):
        """29A04: a result that is not a NaN has one pattern, with the rounding of the host or of exact fractions."""
        rng = random.Random(4)
        for a, b in ((DOUBLE, SINGLE), (DOUBLE, HALF), (SINGLE, HALF), (HALF, SINGLE), (HALF, DOUBLE), (SINGLE, DOUBLE)):
            for _ in range(3000):
                e = min(max(rng.randrange(-b.bias - b.frac - 3, b.bias + 4) + a.bias, 0), a.top - 1)
                low = rng.choice((rng.getrandbits(a.frac), rng.getrandbits(4) << (a.frac - 4),
                                  rng.getrandbits(b.frac + 2) << max(a.frac - b.frac - 2, 0) & (1 << a.frac) - 1))
                x = rng.getrandbits(1) << (a.width - 1) | e << a.frac | low
                try:
                    want = int.from_bytes(struct.pack(CODES[b.name], host(a, x)), "little")
                except OverflowError:
                    want = b.signbit * a.sign(x) | b.top << b.frac
                self.assertEqual(hex(rf.cast_value(a, b, x)), hex(want), (a.name, b.name, hex(x)))
        for _ in range(3000):
            x = rng.randrange(0x7F7F0000)
            low, high = x >> 16, (x >> 16) + 1
            below, above = SINGLE.value(x) - BFLOAT.value(low), BFLOAT.value(high) - SINGLE.value(x)
            self.assertEqual(rf.cast_value(SINGLE, BFLOAT, x), low if below < above or below == above and low % 2 == 0 else high)

    def test_cases(self):
        """Each pair has the expected result in each environment. The kernel proves the general statement."""
        for name, (old, new, expected, witness) in CASES.items():
            sides = program(old), program(new)
            for x in [witness] if witness is not None else [0, 0x8000, 1, 0x3C00, 0x7C00, 0x7C01, 0x7E01, 0x7F81, 0xFC01]:
                for env in ENVS:
                    with self.subTest(name=name, x=hex(x)):
                        self.assertEqual(refines(*(behaviors(p.at(env), entry(x)) for p in sides)), expected)

    def test_one_difference_is_not_a_refutation(self):
        """29A08: the source of the fold has more than one result for 0x7c01, and 0x7c01 is one of them."""
        sides = [program(x).at(Env()) for x in (trip("f16"), keep("f16"))]
        results = [{end[2][0][2] for _, end in paths(p, entry(0x7C01))} for p in sides]
        self.assertEqual(results, [{0x7C01, 0x7E00, 0x7E01, 0xFC01, 0xFE00, 0xFE01}, {0x7C01}])

    def test_which_bits_can_change(self):
        """29A07: the results for the signaling NaN 0x7c01, as (sign, quiet bit, payload)."""
        def fields(op):
            p = program(narrow("f16", f"%2:_(f16) = {op} %1", result="%2")).at(Env())
            return {(HALF.sign(v), HALF.quiet(v), HALF.payload(v)) for _, end in paths(p, entry(0x7C01))
                    for _, _, v in end[2]}
        self.assertEqual(fields("G_FNEG"), {(1, 0, 1)})
        self.assertEqual(fields("G_FABS"), {(0, 0, 1)})
        self.assertEqual(fields("G_FCANONICALIZE"), {(0, 1, 1), (1, 1, 1)})
        self.assertEqual(rf.Canon(Env(single_nan=True), HALF)(0x7C01, 0), 0x7E00)


class Production(unittest.TestCase):
    def test_no_function_verdict_before_the_choice_semantics_is_connected(self):
        """`gmir diff` reads each pair and the historical pair, and claims nothing about a function."""
        pairs = {name: (old, new) for name, (old, new, *_) in CASES.items()} | {"history": HISTORY}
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
                self.assertNotIn((row["function"] or {}).get("status"), ("PROVED", "REFUTED"), row)


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def lean(self, path):
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                             env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
        if run.returncode:
            self.fail(f"lean exited with {run.returncode}\n{run.stdout[:6000]}\n{run.stderr[:2000]}")
        return run.stdout

    def test_theorems_are_about_the_imported_programs(self):
        output = self.lean("tests/RegionFloat.lean")
        self.assertNotIn("sorry", output)
        audits = dict(re.findall(r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output))
        for name, axioms in audits.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)
        self.assertGreaterEqual(len(audits), 41)
        self.assertLessEqual({"RegionFloatTest." + name for name in CASES}, audits.keys())
        table, = [json.loads(x) for x in output.splitlines() if x.startswith("{")]
        self.assertEqual(table, {name: [program(old).echo(), program(new).echo()] for name, (old, new, *_) in CASES.items()})

    def test_the_lean_functions_give_the_same_results(self):
        rng, rows, want = random.Random(5), [], []
        names = {f: "FPFormat" + f.lean for f in FORMATS.values()}
        for a in FORMATS.values():
            for b in FORMATS.values():
                if a.width == b.width or (a, b) == (DOUBLE, BFLOAT):
                    continue
                for k in range(60):
                    x = rng.getrandbits(a.width)
                    if k % 3 == 0:
                        x |= a.top << a.frac
                    elif k % 3 == 1:
                        # An exponent near the range of the result format.
                        e = min(max(rng.randrange(-b.bias - b.frac - 2, b.bias + 3) + a.bias, 0), a.top)
                        x = x & (a.signbit | (1 << a.frac) - 1) | e << a.frac
                    n = rng.choice((rng.getrandbits(3), 8 * 5 + 6 + rng.getrandbits(1), rng.getrandbits(b.coins)))
                    rows.append(f"castRun env {names[a]} {names[b]} {x} {n}")
                    want.append(rf.Cast(Env({(rf.cast_key(a, b), x): (5,)}), a, b)(x, n))
            for _ in range(20):
                x, n = rng.getrandbits(a.width) | rng.choice((0, a.top << a.frac)), rng.getrandbits(4)
                rows += [f"canonRun env {names[a]} {x} {n}", f"{names[a]}.classBit {x}"]
                want += [rf.Canon(Env(), a)(x, n), a.class_bit(x)]
        text = ("import GMIR.FPSemantics\nopen GMIR Lean\n"
                "def env : FPEnv := ⟨fun _ _ p => p == 5, false⟩\n"
                f"#eval IO.println (toJson ([{', '.join(rows)}] : List Nat)).compress\n")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Values.lean"
            path.write_text("set_option maxRecDepth 100000\n".join(text.split("\n", 1)[:1]) + "\nset_option maxRecDepth 100000\n"
                            + text.split("\n", 1)[1])
            got = json.loads(self.lean(path))
        self.assertEqual([r for r, g, w in zip(rows, got, want, strict=True) if g != w], [])


if __name__ == "__main__":
    unittest.main()
