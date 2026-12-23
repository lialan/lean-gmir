"""The production and tampering helpers of the floating-point tests (Phase 2.9): test_region_float.py, test_region_arith.py and
test_region_convert.py.

A class has `cases`, a table with the form of `float_cases.CASES`. These classes have no test of their own.
"""
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import region_float
import region_fixtures as fx
import region_program
import region_replay
from region_core.canon import RegionError
from slots import each, slot
from test_choice_production import run_pairs
from test_flags import AXIOMS
from test_region_replay import edit, reseal

PROVED, REFUTED = "PROVED", "REFUTED"
TOP = "GMIR.{0}.Refines Composition.old Composition.new"


def graph_of(name, body):
    """The graph of the production path. Generation and strict replay both call `region_replay.project`."""
    return region_replay.project(fx.module({name: body}), name, "old")[2].doc


def model_of(name, case):
    """The program class of the claim about a pair."""
    return region_program.model({s: graph_of(name, case[1 + k]) for k, s in enumerate(("old", "new"))})


def run_lean(test, *paths, text=None):
    """The output of Lean for the files or for the text. An error is a failure of `test`."""
    with tempfile.TemporaryDirectory() as tmp, slot():
        if text is not None:
            paths = Path(tmp) / "Test.lean",
            paths[0].write_text(text)
        run = subprocess.run(["lake", "env", "lean", *map(str, paths)], cwd=fx.ROOT, capture_output=True, text=True)
    test.assertEqual(run.returncode, 0, (run.stdout + run.stderr)[:3000])
    return run.stdout


class Verdicts:
    """`gmir diff` and strict replay of all cases, in `shards` runs at the same time."""
    shards = 2

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)

        def job(k):
            # Each replay checks the library, so few groups are faster than many. The AMDGPU legalizer replaces the `bf16`
            # conversions, so the snapshots come from before it, as in the historical pair.
            return run_pairs(cls.root / str(k), {n: cls.cases[n][1:3] for n in list(cls.cases)[k::cls.shards]}, legalized=False)
        found = each(job, range(cls.shards))
        cls.enterClassContext(slot())
        cls.rows = {n: row for rows, _ in found for n, row in rows.items()}
        cls.replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for _, manifests in found for x in manifests}

    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    def decided(self, want, *names):
        """The function verdict, its scope, its theorem, its axioms and the same verdict from strict replay."""
        for name in names:
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                self.assertEqual(self.cases[name][3], want)
                self.assertEqual((row["status"], row["scope"], row["function"]["status"]), (want, "Function", want), row)
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]), ("ACCEPTED", want, want))
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                if model_of(name, self.cases[name]) is region_float.FPProgram:
                    claim = "GMIR.FPProgram.Refuted Refutation.old Refutation.new" if want == REFUTED else TOP.format("FPProgram")
                else:
                    claim = "¬ GMIR.Program.Refines Refutation.old Refutation.new" if want == REFUTED else TOP.format("Program")
                self.assertEqual(row["function"]["theorem"], claim)

    def refused(self, *names):
        for name in names:
            with self.subTest(name):
                self.assertEqual((self.rows[name]["status"], self.replays[name]["claim"]["status"]), ("UNSUPPORTED",) * 2)
                # Strict replay does not read report.json, so the report has its own check.
                self.assertNotIn((self.rows[name]["function"] or {}).get("status"), (PROVED, REFUTED), self.rows[name])
                self.assertFalse(self.replays[name].get("function"))
                self.assertTrue((self.rows[name]["reason"] or "").startswith(self.cases[name][3] or ""), self.rows[name]["reason"])

    def of(self, case, want):
        found = [n for n, (ids, _, _, w) in self.cases.items() if case in ids and w == want]
        self.assertTrue(found, case)
        return found

    def steps(self, name):
        doc = json.loads((self.evidence(name) / "composition.json").read_text())
        return [s.get("rule", s["kind"]) for b in doc["blocks"] for s in b["steps"]]


class Forged:
    def forged(self, name, file, *changes, lean=()):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        run_pairs(root / "0", {name: self.cases[name][1:3]})
        out = root / "0/out"
        source, = out.glob(f"evidence/*-{name}")

        def attempt(change):
            copy = Path(tempfile.mkdtemp(dir=root)) / "out"
            shutil.copytree(out, copy)
            path = copy / source.relative_to(out)
            if change:
                edit(path, file, change)
            reseal(path)
            try:
                return region_replay.strict(path)["status"]
            except (RegionError, region_replay.proof.Rejected) as exc:
                return f"REJECTED: {exc}"
        results = each(attempt, (None, *changes))
        for change, result in zip((None, *changes), results, strict=True):
            with self.subTest(change.__name__ if change else "unchanged"):
                self.assertRegex(result, "^REJECTED: " if change else "^ACCEPTED$")
                self.assertNotRegex(result, "digest|stale|hash")
                self.assertEqual(bool(re.search(r"\berror: ", result)), change in lean, result)

    @staticmethod
    def step(doc, rule):
        return next(s for b in doc["blocks"] for s in b["steps"] if s.get("rule") == rule)
