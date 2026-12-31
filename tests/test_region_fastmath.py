"""Fast-math flags, poison and refusal (Phase 2.9, 29C08 to 29C15), and the branch fact of 29C07.

test_fastmath.py has the acceptance cases of the ledger. This module has more pairs and forms (region_fastmath_cases.py).
`Meaning` compares each value flag on each operation with the sentences of LangRef.md, which `reference` states a second
time with the numbers of the host. `Execution` runs the pairs. `Import` tests each pair of an operation and a flag, and the
refusals. `Boundary` tests the classes of section E, and `Ledger` the names in flag_ledger.py.
`Production` runs `gmir diff` and strict replay. `Lean` checks the theorems of RegionTripFact.lean about complete functions and
compares their programs with the import.
"""
import json
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx
import float_flags
import region_float as rf
from convert_cases import GUARDED
import fastmath_cases as fm
from flag_ledger import AXIOM_LISTS, CONVERSIONS, LEDGER, MINIMUM, UNDECIDED
from explicit_semantics import behaviors
from region_fastmath_cases import CHOICES, GAPS, LICENCES, PAIRS, binary, literal
from region_float import Env
from region_program import Program, location
from region_replay import project
from test_float_sites import AXIOMS, host
from test_regions import gmir

if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

ROOT = Path(__file__).resolve().parents[1]
ZERO, MINUS, ONE, PINF, MINF, QUIET, SIGNALING = 0, 1 << 31, 0x3F800000, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001


def program(lines):
    return rf.program_of(fx.module({"f": lines}), "f")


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

    def test_each_operation_has_a_form(self):
        self.assertEqual(FORMS.keys(), float_flags.LEGAL.keys())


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

    def test_each_theorem_exists(self):
        source = "\n".join(p.read_text() for p in [*sorted((ROOT / "GMIR").glob("FP*.lean")), ROOT / "tests/RegionTripFact.lean"])
        audited = "\n".join((ROOT / p).read_text() for p in AXIOM_LISTS)
        for key, row in LEDGER.items():
            for name in row["mathematics"]:
                with self.subTest(key=key, theorem=name):
                    self.assertRegex(source, rf"theorem (?:\w+\.)*{re.escape(name.split('.')[-1])}\b")
                    # RegionFastMath.lean has a list of names, and it reads the axioms of each one.
                    self.assertRegex(audited, rf"(#print axioms (?:\w+\.)*{re.escape(name)}\n|, ``(?:\w+\.)*{re.escape(name)}\))")


def report(d, pairs):
    """The rows of `gmir diff` and their strict replay for a table of pairs."""
    for k, side in enumerate(("before", "after")):
        (d / (side + ".mir")).write_text(fx.module({n: p[k] for n, p in pairs.items()}))
    run = gmir("diff", d / "before.mir", d / "after.mir", "--forward", "--output", d / "out")
    if not (d / "out/report.json").is_file():
        raise AssertionError(run.stdout + run.stderr)
    rows = native_report.functions(d / "out")
    replay = gmir("replay", "--evidence", d / "out", "--strict")
    if replay.returncode or json.loads(replay.stdout)["status"] != "ACCEPTED":
        raise AssertionError(replay.stdout[-3000:] + replay.stderr[-3000:])
    claims = {x["name"]: x["claim"]["status"]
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
