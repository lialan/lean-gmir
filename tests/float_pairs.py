"""The common parts of tests/test_float_vectors.py and tests/test_float_memory.py: production runs, the comparison with the
independent model, and the Lean file with the theorems.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

import region_fixtures as fx
import float_text_model
import float_cases
import float_verdicts
import mode_cases
from test_regions import gmir

ROOT = fx.ROOT
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECIDED = ("PROVED", "REFUTED")


def lanes(inputs):
    """{register: value} from a counterexample of the report, which names each lane of a vector register."""
    found = {}
    for name, value in inputs.items():
        m = re.fullmatch(r"(\$\w+)\[(\d+):\d+xi(\d+)\]", name)
        register, shift = (m[1], int(m[2]) * int(m[3])) if m else (name, 0)
        found[register] = found.get(register, 0) | value << shift
    return found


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
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        rows = json.loads((d / "out/report.json").read_text())["functions"]
        self.assertEqual(rows.keys(), pairs.keys())
        return rows

    def verdicts(self, rows, pairs):
        for name, row in rows.items():
            with self.subTest(name=name):
                want = "PROVED" if pairs[name][2] else "REFUTED"
                self.assertEqual((row["status"], (row["function"] or {}).get("status")), (want, want), row)
                self.assertEqual(row["scope"], "Function")
                if want == "PROVED":
                    self.assertLessEqual(set(row["function"]["axioms"]), AXIOMS)

    def legal(self):
        for text in snapshots(table(self.CASES)):
            self.assertIsNone(float_verdicts.illegal(text))

    def undecided(self, other, invalid=()):
        """A gap gives no verdict. `other` is the new side of each gap."""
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
                self.assertNotIn((row["function"] or {}).get("status"), DECIDED, row)
                self.assertNotIn(row["status"], (*DECIDED, "NO_GMIR_CHANGE"), row)

    def replayed(self, k, count):
        """A run without the library cache, and strict replay, for each pair of `share(k, count)`.

        The class of the caller has `real_library_check`. `whole_replay` tests that the classes give all production pairs.
        """
        pairs = dict(list(table(self.CASES).items())[k::count])
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            start = time.monotonic()
            rows = self.report(d, pairs)
            self.verdicts(rows, pairs)
            again = gmir("replay", "--evidence", d / "out", "--strict")
            self.assertEqual(again.returncode, 0, again.stdout[-3000:] + again.stderr[-3000:])
            answer = json.loads(again.stdout)
            self.assertEqual(answer["status"], "ACCEPTED")
            found = {x["evidence"].split("/")[-1].split("-", 1)[1]: x["claim"]["status"] for x in answer["manifests"]}
            self.assertEqual(found, {n: "PROVED" if p[2] else "REFUTED" for n, p in pairs.items()})
            self.assertEqual(len(answer["manifests"]), len(pairs))
            float_verdicts.retain(d, answer["manifests"], "core", time.monotonic() - start)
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


class Model:
    """Each expected result agrees with tests/float_text_model.py."""
    CASES = None
    def state(self, name, old):
        raise NotImplementedError

    def test_the_expected_results(self):
        for name, (old, new, want) in {**self.CASES.BITS, **self.CASES.CHOICES}.items():
            with self.subTest(name=name):
                state = self.state(name, old)
                self.assertNotIn("undefined", float_text_model.outcomes(old, *state))
                self.assertEqual(float_text_model.refines(old, new, *state), want)


class Theorems:
    """The Lean file has a theorem with the name of each case, about the programs that the import makes."""
    FILE = SPACE = CASES = None

    @staticmethod
    def programs(old, new):
        raise NotImplementedError

    def test_theorems_are_about_the_imported_programs(self):
        run = subprocess.run(["lake", "env", "lean", self.FILE], cwd=ROOT, capture_output=True, text=True,
                             env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
        self.assertEqual(run.returncode, 0, run.stdout[:6000] + run.stderr[:2000])
        self.assertNotIn("sorry", run.stdout)
        audits = dict(re.findall(r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", run.stdout))
        for name, axioms in audits.items():
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)
        self.assertLessEqual({f"{self.SPACE}.{n}" for n in self.CASES.CHOICES}, audits.keys())
        table, = [json.loads(x) for x in run.stdout.splitlines() if x.startswith("{")]
        self.assertEqual(table, {n: [p.echo() for p in self.programs(old, new)] for n, (old, new, _) in self.CASES.CHOICES.items()})
        # The theorem says what the table of the cases expects.
        source = (ROOT / self.FILE).read_text()
        for name, (_, _, want) in self.CASES.CHOICES.items():
            text = re.search(rf"^theorem {name} : (.*?) :=", source, re.M | re.S)[1]
            self.assertEqual(re.findall(r"\.(Refines|Refuted)\s", text), ["Refines" if want else "Refuted"], name)
