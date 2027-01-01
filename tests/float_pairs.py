"""The common parts of tests/test_float_vectors.py and tests/test_float_memory.py: production runs and the Lean file with the theorems.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

import native_report
import region_fixtures as fx
import float_cases
import float_verdicts
import mode_cases
from lean_audit import AXIOMS, axiom_rows
from gmir_cli import gmir, replay

ROOT = fx.ROOT
DECIDED = native_report.DECIDED


def table(cases):
    return {**cases.BITS, **cases.CHOICES, **getattr(cases, "ENVIRONMENT", {})}


def snapshots(pairs):
    """Declare every physical input and make the outputs explicit at the end of each block."""
    def body(lines):
        outputs = dict.fromkeys(m[1] for line in lines if (m := re.match(r"(\$\w+) = COPY ", line)))
        return [*float_cases.live(lines)[0], "S_ENDPGM 0" + "".join(f", implicit {r}" for r in outputs)]
    return [mode_cases.moded({n: (body(p[k]), p[3] if len(p) > 3 else None) for n, p in pairs.items()}) for k in (0, 1)]


class Pairs:
    """Verdicts for a table of pairs. A subclass gives `CASES`: BITS and CHOICES have verdicts."""
    CASES = None

    def report(self, d, pairs):
        for side, text in zip(("before", "after"), snapshots(pairs), strict=True):
            (d / (side + ".mir")).write_text(text)
        run = gmir("diff", d / "before.mir", d / "after.mir", "--forward", "--output", d / "out")
        native_report.completed(run)
        rows = native_report.functions(d / "out")
        self.assertEqual(rows.keys(), pairs.keys())
        return rows

    def limits(self):
        """The known limits of the table: the pairs without their verdict."""
        return getattr(self.CASES, "LIMITS", {})

    def verdicts(self, rows, pairs):
        for name, row in rows.items():
            with self.subTest(name=name):
                want = "PROVED" if pairs[name][2] else "REFUTED"
                limit = self.limits().get(name)
                if limit:
                    self.assertEqual(limit.wanted, want)
                    native_report.at_limit(self, row, limit)
                    continue
                self.assertEqual((row["status"], (row["function"] or {}).get("status")), (want, want), row)
                self.assertEqual(row["scope"], "Function")
                if want == "PROVED":
                    self.assertLessEqual(set(row["function"]["axioms"]), AXIOMS)

    def legal(self):
        for text in snapshots(table(self.CASES)):
            self.assertIsNone(float_verdicts.illegal(text))

    def undecided(self, other, invalid=()):
        """A gap gives no verdict, except the pairs of native_report.NOW_DECIDED. `other` is the new side of each gap."""
        gaps = {"gap_" + n: (lines, other) for n, (lines, _) in self.CASES.GAPS.items()}
        for n in invalid:
            text = snapshots({n: gaps.pop("gap_" + n)})[0]
            if float_verdicts.compiler() or os.environ.get("GMIR_TEST_FLOAT_REQUIRED"):
                self.assertIsNotNone(float_verdicts.rejected(text), n)
        pairs = {**getattr(self.CASES, "OPEN", {}), **gaps}
        for text in snapshots(pairs):
            self.assertIsNone(float_verdicts.illegal(text))
        with tempfile.TemporaryDirectory() as tmp:
            rows = self.report(Path(tmp), pairs)
        for name, row in rows.items():
            with self.subTest(name=name):
                if name in native_report.NOW_DECIDED:
                    self.assertEqual((row["status"], row["scope"]), (native_report.NOW_DECIDED[name], "Function"), row)
                    self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
                    continue
                self.assertNotIn((row["function"] or {}).get("status"), DECIDED, row)
                self.assertNotIn(row["status"], (*DECIDED, "NO_GMIR_CHANGE"), row)

    def replayed(self, k, count):
        """A run without the library cache, and strict replay, for each pair of `share(k, count)`.

        The class of the caller has `real_library_check`. `whole_replay` tests that the classes give all production pairs.
        """
        pairs = dict(list(table(self.CASES).items())[k::count])
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            rows = self.report(d, pairs)
            self.verdicts(rows, pairs)
            again = native_report.accepted(d / "out", replay(d / "out"))
            self.assertEqual({x["name"]: x["claim"]["status"] for x in again},
                             {n: self.limits()[n].status if n in self.limits() else "PROVED" if p[2] else "REFUTED" for n, p in pairs.items()})
            self.assertEqual(len(again), len(pairs))
            return rows


def whole_replay(module):
    """The pairs that the classes with a `PART` in a test module replay together. Each class has one strict replay test."""
    classes = [c for c in vars(module).values() if isinstance(c, type) and hasattr(c, "PART")]
    count = len(classes)
    assert sorted(c.PART for c in classes) == [(k, count) for k in range(count)], classes
    found = []
    for cls in classes:
        assert "real_library_check" in cls.setUpClass.__qualname__, cls
        asked = []

        class Record(cls):
            def replayed(self, *part):
                asked.append(part)
        Record("test_strict_replay").test_strict_replay()
        assert asked == [cls.PART], asked
        found += list(table(cls.CASES))[cls.PART[0]::count]
    return found


class Theorems:
    """The Lean file has a theorem with the name of each case."""
    FILE = SPACE = CASES = None

    def test_each_case_has_its_theorem(self):
        run = subprocess.run(["lake", "env", "lean", self.FILE], cwd=ROOT, capture_output=True, text=True,
                             env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
        self.assertEqual(run.returncode, 0, run.stdout[:6000] + run.stderr[:2000])
        self.assertNotIn("sorry", run.stdout)
        audits = dict(axiom_rows(run.stdout))
        for name, axioms in audits.items():
            self.assertLessEqual(axioms, AXIOMS, name)
        self.assertLessEqual({f"{self.SPACE}.{n}" for n in self.CASES.CHOICES}, audits.keys())
        # The theorem says what the table of the cases expects.
        source = (ROOT / self.FILE).read_text()
        for name, (_, _, want) in self.CASES.CHOICES.items():
            text = re.search(rf"^theorem {name} : (.*?) :=", source, re.M | re.S)[1]
            self.assertEqual(re.findall(r"\.(Refines|Refuted)\s", text), ["Refines" if want else "Refuted"], name)
