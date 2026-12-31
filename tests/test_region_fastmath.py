"""Fast-math flags, poison and refusal (Phase 2.9, 29C08 to 29C15), and the branch fact of 29C07.

test_fastmath.py has the acceptance cases of the ledger. This module has more pairs and forms (region_fastmath_cases.py).
`Meaning` compares each value flag on each operation with the sentences of LangRef.md, which `reference` states a second
time with the numbers of the host. `Execution` runs the pairs. `Import` tests each pair of an operation and a flag, and the
refusals. `Boundary` tests the classes of section E, and `Ledger` the names in flag_ledger.py.
`Production` runs `gmir diff` and strict replay. `Lean` checks the theorems of RegionTripFact.lean about complete functions and
compares their programs with the import.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx
from convert_cases import GUARDED
import fastmath_cases as fm
from flag_ledger import AXIOM_LISTS, CONVERSIONS, LEDGER, MINIMUM, UNDECIDED
from float_reject_cases import FLAGS
from region_fastmath_cases import CHOICES, GAPS, LICENCES, PAIRS, binary, literal
from test_float_sites import AXIOMS
from test_region_report import replay
from test_regions import gmir

if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

ROOT = Path(__file__).resolve().parents[1]
ZERO, MINUS, ONE, PINF, MINF, QUIET, SIGNALING = 0, 1 << 31, 0x3F800000, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001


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
        self.assertEqual(set(MINIMUM), {*FLAGS, "nneg"})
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
    # `accepted` compares nothing itself: strict replay makes each row again, and it stops if a row is different.
    native_report.accepted(d / "out", replay(d / "out"))
    return rows


@real_library_check
class Production(unittest.TestCase):
    """Verdicts. The pairs without a choice have six independent parts, so that they can run at the same time."""

    def verdicts(self, rows, pairs):
        self.assertEqual(rows.keys(), pairs.keys())
        for name, row in rows.items():
            with self.subTest(name=name):
                expected, found = pairs[name][2], (row["function"] or {}).get("status")
                # None is one program with two texts. The driver compares the texts, so it makes a claim (c558532b).
                self.assertEqual((row["status"], found), ("REFUTED" if expected is False else "PROVED",) * 2, row)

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
        makes one rewrite for each instruction. A pair with None is undecided, so each verdict for it is wrong. A wrong pair with `arcp` has
        no counterexample."""
        gaps = {"gap_" + n: (lines, binary("G_FADD", literal(0), literal(0))) for n, (lines, _) in GAPS.items()}
        pairs = {**CHOICES, **LICENCES, **gaps}
        with tempfile.TemporaryDirectory() as tmp:
            rows = report(Path(tmp), pairs)
        self.assertEqual(rows.keys(), pairs.keys())
        for name, row in rows.items():
            with self.subTest(name=name):
                expected = None if name in gaps else pairs[name][2]
                wrong = {None: native_report.DECIDED, True: ("REFUTED",), False: ("PROVED", "LICENSED")}[expected]
                self.assertNotIn((row["function"] or {}).get("status"), wrong, row)
                self.assertNotIn(row["status"], (*wrong, "NO_GMIR_CHANGE"), row)
        self.assertEqual({n: rows[n]["status"] for n, p in LICENCES.items() if p[2] is False}, dict(reciprocal_nnan_moved="UNKNOWN"))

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
        """29C07: the theorems of the two functions, and their axioms."""
        self.assertEqual(self.table("tests/RegionTripFact.lean", 5).keys(), {"guarded_trip", "guarded_trip_wide"})
        self.assertEqual(CONVERSIONS["trip_ui_i32_f32"][3], "REFUTED")


if __name__ == "__main__":
    unittest.main()
