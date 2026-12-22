"""Precision and integer conversions, saturation and exact round trips (Phase 2.9, 29C01 to 29C07).

`Table`, `Rules`, `Import` and `Execution` use Python only. `Lean` checks tests/RegionConvert.lean, compares its
programs with the import of `CASES`, and compares the Lean functions with the Python executor. `Production` runs
`gmir diff` on `PAIRS` and `OPEN`, and one strict replay.

The expected results are in convert_cases.py. `Reference` uses exact fractions and shares no code with the product.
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
import mir
import region_convert as rc
import region_float as rf
from convert_cases import CASES, OPEN, PAIRS, ROWS, SIZES, TWICE
from region_choice import behaviors, refines
from region_float import FORMATS, SINGLE, Env, Unsupported
from region_program import Program, location
from region_replay import project
from test_regions import gmir

if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def program(lines, **kw):
    return rf.program_of(fx.module({"f": lines}, **kw), "f")


def entry(lines, value):
    """The entry state for the one input of a function."""
    if any("$vgpr0_vgpr1" in x for x in lines):
        return {(64, location("$vgpr0_vgpr1")): value}
    return {(32, location("$vgpr0")): value}


class Reference:
    """LangRef.md in exact fractions."""
    FIELDS = {"f16": (5, 10), "bf16": (8, 7), "f32": (8, 23), "f64": (11, 52)}

    @classmethod
    def value(cls, ty, x):
        """A fraction, "nan", "+inf" or "-inf"."""
        e, f = cls.FIELDS[ty]
        text = format(x, f"0{1 + e + f}b")
        sign, exponent, fraction = text[0] == "1", int(text[1:1 + e], 2), int(text[1 + e:], 2)
        if exponent == 2 ** e - 1:
            return "nan" if fraction else "-inf" if sign else "+inf"
        bias = 2 ** (e - 1) - 1
        size = Fraction(fraction + (2 ** f if exponent else 0)) * Fraction(2) ** (max(exponent, 1) - bias - f)
        return -size if sign else size

    @classmethod
    def to_integer(cls, op, ty, w, x):
        signed, saturating = "TOSI" in op, op.endswith("_SAT")
        low, high = (-2 ** (w - 1), 2 ** (w - 1) - 1) if signed else (0, 2 ** w - 1)
        v = cls.value(ty, x)
        if v == "nan":
            return 0 if saturating else None
        if isinstance(v, str):
            return (high if v == "+inf" else low) % 2 ** w if saturating else None
        n = int(v)  # toward zero
        if saturating:
            n = max(low, min(high, n))
        return n % 2 ** w if low <= n <= high else None

    @classmethod
    def from_integer(cls, op, ty, v, x):
        """The nearest pattern, from a search in the ordered list of the positive patterns."""
        n = x - 2 ** v if op == "G_SITOFP" and x >= 2 ** (v - 1) else x
        e, f = cls.FIELDS[ty]
        low, high = 0, (2 ** e - 1) * 2 ** f
        # The next value after the greatest finite one is the bound for the rounding to infinity.
        size = lambda p: Fraction(2) ** 2 ** (e - 1) if p == high else cls.value(ty, p)  # noqa: E731
        top = high
        while top - low > 1:
            mid = (low + top) // 2
            low, top = (mid, top) if size(mid) <= abs(n) else (low, mid)
        below, above = abs(n) - size(low), size(top) - abs(n)
        best = low if below < above or below == above and low % 2 == 0 else top
        return best + (2 ** (e + f) if n < 0 else 0)


class Table(unittest.TestCase):
    def test_rows(self):
        """29C04 to 29C06: each boundary of the table, in the product and in the reference."""
        for op, ty, w, x, want in ROWS:
            source, out = (w, SIZES[ty]) if op in rc.FROM_INTEGER else (SIZES[ty], w)
            x %= 1 << source
            want = None if want is None else want % (1 << out)
            reference = Reference.from_integer if op in rc.FROM_INTEGER else Reference.to_integer
            with self.subTest(op=op, ty=ty, w=w, x=hex(x)):
                self.assertEqual(rc.apply(op, FORMATS[ty], w, x), want)
                self.assertEqual(reference(op, ty, w, x), want)

    def every_operand(self, ty):
        """29C04 and 29C05: each pattern, to i8 and to i32."""
        for op in (*rc.TO_INTEGER, *rc.SATURATING):
            for w in (8, 32):
                bad = [x for x in range(1 << 16) if rc.apply(op, FORMATS[ty], w, x) != Reference.to_integer(op, ty, w, x)]
                self.assertEqual(bad, [], (ty, op, w))

    def test_all_f16_operands(self):
        self.every_operand("f16")

    def test_all_bf16_operands(self):
        self.every_operand("bf16")

    def test_random_operands(self):
        rng = random.Random(29)
        for ty, size in SIZES.items():
            for op in rc.KEYS:
                for _ in range(300):
                    w = rng.choice((1, 8, 16, 24, 32, 64))
                    if op in rc.FROM_INTEGER:
                        x = rng.getrandbits(w) >> rng.randrange(w)
                        want = Reference.from_integer(op, ty, w, x)
                    else:
                        # Most random exponents are far out of range. Use the exponents near the integer range.
                        f = FORMATS[ty]
                        e = min(max(f.bias + rng.randrange(-3, w + 3), 0), f.top)
                        x = rng.getrandbits(1) << (size - 1) | e << f.frac | rng.getrandbits(f.frac)
                        want = Reference.to_integer(op, ty, w, x)
                    self.assertEqual(rc.apply(op, FORMATS[ty], w, x), want, (op, ty, w, hex(x)))

    def test_the_saturating_result_refines_the_ordinary_one(self):
        """29C05: the two are equal where the ordinary conversion is defined. The converse has a poison result."""
        for op, ty, w, x, want in ROWS:
            if op in rc.TO_INTEGER:
                other = rc.apply(op + "_SAT", FORMATS[ty], w, x)
                self.assertIsNotNone(other)
                if want is not None:
                    self.assertEqual(other, want % (1 << w))


class Rules(unittest.TestCase):
    """`region_convert.rule` gives a term only if its side condition is true. Lean checks the term again."""

    def trip(self, back, there, v, f, mask=None):
        x = ["in", 0, v]
        nodes = []
        if mask is not None:
            nodes.append(["G_AND", [v], [x, ["lit", v, format(mask, f"0{(v + 3) // 4}x")]]])
            x = ["n", 0, 0]
        k = len(nodes)
        nodes += [[there, [f], [x]], [back, [v], [["n", k, 0]]]]
        return rc.rule(nodes, ["n", k + 1, 0], x)

    def test_the_width_is_the_fact(self):
        for f, limit in (16, 11), (32, 24), (64, 53):
            for back in ("G_FPTOUI", "G_FPTOUI_SAT"):
                self.assertIn("trip_width", self.trip(back, "G_UITOFP", limit, f))
                self.assertIsNone(self.trip(back, "G_UITOFP", limit + 1, f))
            for back in ("G_FPTOSI", "G_FPTOSI_SAT"):
                self.assertIn("trip_width", self.trip(back, "G_SITOFP", limit + 1, f))
                self.assertIsNone(self.trip(back, "G_SITOFP", limit + 2, f))

    def test_the_mask_is_the_fact(self):
        self.assertIn("trip_masked", self.trip("G_FPTOUI", "G_UITOFP", 32, 32, 1 << 24))
        self.assertIsNone(self.trip("G_FPTOUI", "G_UITOFP", 32, 32, (1 << 24) + 1))
        # The mask is small but it keeps the sign bit.
        self.assertIsNone(self.trip("G_FPTOSI", "G_SITOFP", 32, 32, 1 << 31))
        self.assertIsNone(self.trip("G_FPTOUI", "G_UITOFP", 32, 32))

    def test_a_user_of_the_result(self):
        """The rule goes through a resize and a strict binary operation, and through no other operation."""
        def under(op, out, *more):
            x = ["in", 0, 16]
            nodes = [["G_SITOFP", [32], [x]], ["G_FPTOSI", [16], [["n", 0, 0]]],
                     [op, [out], [["n", 1, 0], *more]], [op, [out], [x, *more]]]
            return rc.rule(nodes, ["n", 2, 0], ["n", 3, 0])
        self.assertIn("mono1 (f := resizeVal false) rfl (refineEq", under("G_ZEXT", 32))
        self.assertIn("mono1 (f := resizeVal true) rfl (refineEq", under("G_SEXT", 32))
        self.assertIn("refineBin .xor (refineEq", under("G_XOR", 16, ["in", 1, 16]))
        self.assertIsNone(under("G_UDIV", 16, ["in", 1, 16]))

    def through_bfloat(self, back, there, v, mask=None, **changed):
        """The nodes of a bf16 round trip. `changed` replaces nodes of the sequence, by number."""
        def lit(value, w=32):
            return ["lit", w, format(value, f"0{(w + 3) // 4}x")]
        x, first = ["in", 0, v], []
        if mask is not None:
            first, x = [["G_AND", [v], [x, lit(mask, v)]]], ["n", 0, 0]

        def n(k):
            return ["n", len(first) + k, 0]
        nodes = [[there, [32], [x]], ["G_ADD", [32], [n(0), lit(0x7FFF)]], ["G_LSHR", [32], [n(0), lit(16)]],
                 ["G_AND", [32], [n(2), lit(1)]], ["G_ADD", [32], [n(1), n(3)]], ["G_LSHR", [32], [n(4), lit(16)]],
                 ["G_TRUNC", [16], [n(5)]], ["G_ZEXT", [32], [n(6)]], ["G_SHL", [32], [n(7), lit(16)]], [back, [v], [n(8)]]]
        for k, node in changed.items():
            nodes[int(k[1:])] = node
        return rc.rule(first + nodes, n(9), x)

    def test_bf16(self):
        """29C07: the limit of bf16 is 2^8, not the limit of the binary32 value in the sequence."""
        for there, back, limit in ("G_UITOFP", "G_FPTOUI", 8), ("G_SITOFP", "G_FPTOSI_SAT", 9):
            self.assertIn("trip_bfloat_width", self.through_bfloat(back, there, limit))
            self.assertIsNone(self.through_bfloat(back, there, limit + 1))
        self.assertIn("trip_bfloat_masked", self.through_bfloat("G_FPTOSI", "G_SITOFP", 16, 256))
        self.assertIsNone(self.through_bfloat("G_FPTOSI", "G_SITOFP", 16, 257))
        # Another constant or another operand is not this sequence.
        x = ["n", 0, 0]
        for changed in (dict(_1=["G_ADD", [32], [x, ["lit", 32, "00008000"]]]), dict(_8=["G_SHL", [32], [["n", 7, 0], ["lit", 32, "0000000f"]]]),
                        dict(_2=["G_LSHR", [32], [["in", 1, 32], ["lit", 32, "00000010"]]]), dict(_4=["G_ADD", [32], [["n", 1, 0], x]]),
                        dict(_7=["G_SEXT", [32], [["n", 6, 0]]])):
            self.assertIsNone(self.through_bfloat("G_FPTOUI", "G_UITOFP", 8, **changed), changed)

    def test_the_signs_must_agree(self):
        self.assertIsNone(self.trip("G_FPTOSI", "G_UITOFP", 8, 32))
        self.assertIsNone(self.trip("G_FPTOUI", "G_SITOFP", 8, 32))

    def test_no_rule_from_the_saturating_to_the_ordinary_conversion(self):
        nodes = [[op, [8], [["in", 0, 32]]] for op in ("G_FPTOSI", "G_FPTOSI_SAT", "G_FPTOUI_SAT")]
        self.assertIn("saturate", rc.rule(nodes, ["n", 0, 0], ["n", 1, 0]))
        self.assertIsNone(rc.rule(nodes, ["n", 1, 0], ["n", 0, 0]))
        self.assertIsNone(rc.rule(nodes, ["n", 0, 0], ["n", 2, 0]))


class Import(unittest.TestCase):
    def gap(self, name, reason):
        old, new = OPEN[name]
        with self.assertRaisesRegex(Unsupported, reason):
            for lines in (old, new):
                program(lines)

    def test_open_pairs(self):
        self.gap("si_s16", "fp-format-unknown")
        self.gap("ui_nneg", "fp-flags")
        self.gap("si_wide_bf16", "integer to bf16")
        # The FP program has a meaning for a choice before a conversion. The production path has not.
        for lines in OPEN["si_through_f64"]:
            program(lines)
        with self.assertRaises(Unsupported):
            for lines in OPEN["si_through_f64"]:
                Program(project(fx.module({"f": lines}), "f", "old")[2].doc)
        # Both programs of the guarded round trip have a meaning. Only the fact of the edge is missing.
        for lines in OPEN["guarded_trip"]:
            Program(project(fx.module({"f": lines}), "f", "old")[2].doc)

    def test_a_wide_integer_to_bf16_is_a_gap(self):
        """Two roundings through binary32 are not one. WAITS FOR 2.9 A3."""
        lines = ["%0:_(i32) = COPY $vgpr0", "%1:_(bf16) = G_SITOFP %0(i32)", "%2:_(i32) = G_ZEXT %1(bf16)",
                 "$vgpr4 = COPY %2(i32)"]
        with self.assertRaisesRegex(Unsupported, "integer to bf16"):
            program(lines)

    def test_one_reading(self):
        """The production graph and the FP program have the same instructions."""
        for name, (old, new, _) in PAIRS.items():
            for lines in (old, new):
                text = fx.module({"f": lines})
                with self.subTest(name=name):
                    graph = project(text, "f", "old")[2].doc
                    self.assertEqual(Program(graph).echo()["blocks"], rf.program_of(text, "f").echo()["blocks"])

    def test_the_environment(self):
        """A conversion needs the rounding mode. A denormal mode has no effect (`toInt_small`, `fromInteger_normal`)."""
        for name in ("si_to_sat", "bf16_si_to_sat", "bf16_257"):
            with self.subTest(name=name):
                self.environment(fx.module({"f": PAIRS[name][0]}))

    def environment(self, text):
        def reads(changed):
            try:
                Program(project(changed, "f", "old")[2].doc)
            except (Unsupported, mir.Unsupported):
                return False
            return True
        self.assertTrue(reads(text))
        for attribute, want in (("strictfp", False), ('"no-nans-fp-math"="true"', False),
                                ("denormal_fpenv(preservesign)", True), ('"amdgpu-ieee"="false"', True)):
            changed = text.replace("attributes #0 = { ", "attributes #0 = { " + attribute + " ")
            self.assertNotEqual(changed, text)
            with self.subTest(attribute=attribute):
                self.assertEqual(reads(changed), want)
        # A dump without the IR function does not show the attributes.
        self.assertFalse(reads(text[text.index("---\nname:"):]))


class Execution(unittest.TestCase):
    # 0x801 is 2049, the first integer that f16 does not have.
    SAMPLES = (0, 1, 0x7F, 0x801, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x3C00, 0x7C00, 0x7E00, (1 << 24) - 1, 1 << 24, (1 << 24) + 1,
               0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x3FE00000, 0xBFE00000, 0x43960000, 0xC3480000, 0x7F800000, 0x7FC00000,
               (1 << 53) + 1, 0x3FF8000000000000, 0x41F0000000000000, 0xC1F0000000000000, 0x7FF0000000000000,
               0x7FF8000000000000, (1 << 64) - 1)

    def test_pairs(self):
        """A proved pair has no counterexample in the samples, and a refuted pair has one."""
        for name, (old, new, expected) in PAIRS.items():
            sides = [program(x).at(Env()) for x in (old, new)]
            size = 64 if any("$vgpr0_vgpr1" in x for x in old) else 32
            found = all(refines(*(behaviors(p, entry(old, x % (1 << size))) for p in sides)) for x in self.SAMPLES)
            self.assertEqual(found, expected, name)

    def test_cases(self):
        for name, (old, new, expected, witness) in CASES.items():
            sides = program(old), program(new)
            for x in [witness] if witness is not None else [0, 1, 0x3C00, 0x7C00, 0x7C01, 0x7E01, 0xFC01, 0x3F800001]:
                with self.subTest(name=name, x=hex(x)):
                    self.assertEqual(refines(*(behaviors(p.at(Env()), entry(old, x)) for p in sides)), expected)

    def test_two_roundings(self):
        """29C03, with the two bit patterns."""
        half, double = FORMATS["f16"], FORMATS["f64"]
        single = rf.cast_value(double, SINGLE, TWICE)
        self.assertEqual((hex(single), hex(rf.cast_value(SINGLE, half, single)), hex(rf.cast_value(double, half, TWICE))),
                         ("0x3f801000", "0x3c00", "0x3c01"))

    def test_the_bf16_sequences(self):
        """`bfloat_steps` gives the one correct rounding, and each bf16 operand."""
        rng = random.Random(7)
        for op, w in (("G_SITOFP", 24), ("G_UITOFP", 24), ("G_SITOFP", 8), ("G_FPTOSI", 32), ("G_FPTOUI_SAT", 8)):
            into = op in rc.FROM_INTEGER
            source, out = (f"i{w}", "bf16") if into else ("bf16", f"i{w}")
            size = w if into else 16
            lines = ["%9:_(i32) = COPY $vgpr0", f"%0:_({source}) = G_TRUNC %9(i32)", f"%1:_({out}) = {op} %0({source})"]
            lines += ["$vgpr4 = COPY %1(i32)"] if out == "i32" else [f"%2:_(i32) = G_ZEXT %1({out})", "$vgpr4 = COPY %2(i32)"]
            p = program(lines).at(Env())
            for _ in range(200):
                x = rng.getrandbits(size)
                want = (Reference.from_integer if into else Reference.to_integer)(op, "bf16", w, x)
                (end,), = [behaviors(p, entry(lines, x))]
                got = end[2][0][2] if isinstance(end[2][0], tuple) else end[2][0]
                self.assertEqual(got if isinstance(got, int) else None, want, (op, w, hex(x)))


class Production(unittest.TestCase):
    def compare(self, d, pairs):
        for k, side in enumerate(("before", "after")):
            (d / (side + ".mir")).write_text(fx.module({n: p[k] for n, p in pairs.items()}))
        run = gmir("diff", d / "before.mir", d / "after.mir", "--forward", "--output", d / "out")
        self.assertTrue((d / "out/report.json").is_file(), run.stdout + run.stderr)
        rows = json.loads((d / "out/report.json").read_text())["functions"]
        self.assertEqual(rows.keys(), pairs.keys())
        if "guarded_trip" in rows:
            # The function has an output. The alignment does not pair the blocks, so no step asks for the edge fact yet.
            self.assertEqual(rows["guarded_trip"]["reason"], "route-mismatch")
        for name, row in rows.items():
            expected, found = pairs[name][2] if len(pairs[name]) > 2 else None, (row["function"] or {}).get("status")
            with self.subTest(name=name):
                if expected is None:
                    self.assertNotIn(found, ("PROVED", "REFUTED"), row)
                    self.assertNotIn(row["status"], ("PROVED", "REFUTED", "NO_GMIR_CHANGE"), row)
                else:
                    self.assertEqual((row["status"], found), ("PROVED",) * 2 if expected else ("REFUTED",) * 2, row)

    def share(self, k):
        pairs = {**PAIRS, **OPEN}
        with tempfile.TemporaryDirectory() as tmp:
            self.compare(Path(tmp), {n: pairs[n] for n in [*pairs][k::6]})

    # Six independent parts, so that the groups of the gate can run them at the same time.
    def test_function_verdicts_0(self):
        self.share(0)

    def test_function_verdicts_1(self):
        self.share(1)

    def test_function_verdicts_2(self):
        self.share(2)

    def test_function_verdicts_3(self):
        self.share(3)

    def test_function_verdicts_4(self):
        self.share(4)

    def test_function_verdicts_5(self):
        self.share(5)

    @real_library_check
    def test_strict_replay(self):
        """One pair for each rule and each direction, with the library check in the kernel."""
        names = ("si_to_sat", "sat_to_si", "ui_to_sat", "si_three_quarters", "sat_300_modular", "si_2_24_1", "si_or_ui",
                 "trip_si_i16_f32", "trip_sat_i32_f64", "trip_masked_ui", "trip_ui_i32_f32", "zext_si",
                 "bf16_si_to_sat", "bf16_sat_to_si", "bf16_257", "bf16_257_up", "bf16_trip_si_i8", "bf16_trip_si_i16")
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            self.compare(d, {n: PAIRS[n] for n in names})
            again = gmir("replay", "--evidence", d / "out", "--strict")
            self.assertEqual(again.returncode, 0, again.stdout[-3000:] + again.stderr[-3000:])
            self.assertEqual(json.loads(again.stdout)["status"], "ACCEPTED")


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built library."""

    def lean(self, path):
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                             env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
        if run.returncode:
            self.fail(f"lean exited with {run.returncode}\n{run.stdout[:6000]}\n{run.stderr[:2000]}")
        return run.stdout

    def test_theorems_are_about_the_imported_programs(self):
        output = self.lean("tests/RegionConvert.lean")
        self.assertNotIn("sorry", output)
        audits = dict(re.findall(r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output))
        for name, axioms in audits.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)
        self.assertLessEqual({"RegionConvertTest." + name for name in CASES}, audits.keys())
        table, = [json.loads(x) for x in output.splitlines() if x.startswith("{")]
        self.assertEqual(table, {name: [program(old).echo(), program(new).echo()] for name, (old, new, *_) in CASES.items()})

    def test_the_lean_functions_give_the_same_results(self):
        """`Expr.eval` and the executor agree on the table and on random operands of the formats that it has."""
        rng = random.Random(11)
        rows = [(op, FORMATS[ty], w, x) for op, ty, w, x, _ in ROWS if ty != "bf16"]
        for op in rc.KEYS:
            for ty in ("f16", "f32", "f64"):
                f = FORMATS[ty]
                for _ in range(40):
                    w = rng.choice((8, 16, 32, 64))
                    e = min(max(f.bias + rng.randrange(-3, w + 3), 0), f.top)
                    x = rng.getrandbits(w) if op in rc.FROM_INTEGER else (
                        rng.getrandbits(1) << (f.width - 1) | e << f.frac | rng.getrandbits(f.frac))
                    rows.append((op, f, w, x))
        text, want = [], []
        for op, f, w, x in rows:
            source, out = (w, f.width) if op in rc.FROM_INTEGER else (f.width, w)
            x %= 1 << source
            want.append(rc.apply(op, f, w, x))
            text.append(f"show (({rc.SHAPES[op][1].format(f'(.lit {x}#{source})')} : Expr {out}).eval none)")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Values.lean"
            path.write_text("import GMIR.Region\nopen GMIR Lean\nset_option maxRecDepth 100000\n"
                            "def none : Env := ⟨fun _ _ => .poison, fun _ _ => ⟨0, 0⟩⟩\n"
                            "def show {w : Nat} : Value w → Option Nat\n  | .poison => Option.none\n  | .val x => some x.toNat\n"
                            f"#eval IO.println (toJson ([{', '.join(text)}] : List (Option Nat))).compress\n"
                            .replace("show", "shown"))
            got = json.loads(self.lean(path))
        self.assertEqual([r for r, g, w in zip(rows, got, want, strict=True) if g != w], [])


if __name__ == "__main__":
    unittest.main()
