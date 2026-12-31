"""Regression tests for the deferred review findings of Phase 2.7.

A finding with a table of cases has its test there: F27-042 test_vector_ops.py, F27-045 vector_cases.py, vector_ops_cases.py, fact_cases.py
and join_cases.py, F27-090 vector_flow_cases.py, F27-102 to 105 test_shared_choices.py and test_integer_flows.py.
"""
import json
from pathlib import Path
import tempfile
import unittest

import fact_cases
import legal_mir
import mixed_cases
import native_report
import region_fixtures as fx
import region_replay
import regions
import test_flags
from flag_cases import OPEN, PROVED, REFUTED
from region_core import evidence
from test_region_report import environment
from test_regions import gmir


@fx.real_library_check
class Contexts(unittest.TestCase):
    """F27-032, 034 and 035: the pair `extend_ult_128` of fact_cases.py has one region with a contextual statement."""
    NAMES = ("extend_ult_128", "relation_two_facts") if "relation_two_facts" in fact_cases.build() else ("extend_ult_128",)

    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(test_flags.slot())
        cls.root = Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
        cases = fact_cases.build()
        cls.texts = [legal_mir.module({n: cases[n][k] for n in cls.NAMES}) for k in (0, 1)]
        for name, text in zip(("before", "after"), cls.texts, strict=True):
            (cls.root / f"{name}.mir").write_text(text)
        run = gmir("diff", cls.root / "before.mir", cls.root / "after.mir", "--forward", "--output", cls.root / "out", env=environment({}))
        assert not run.returncode, run.stdout + run.stderr
        cls.row = native_report.functions(cls.root / "out")[cls.NAMES[0]]
        cls.path, = (cls.root / "out/evidence").glob(f"*-{cls.NAMES[0]}")

    def test_the_report_counts_the_contextual_statement(self):
        """F27-035: its size is the largest one, and the report has the number of statements with facts."""
        self.assertEqual(self.row["status"], PROVED)
        doc = json.loads((self.path / "composition.json").read_text())
        used = {s["context"]["region"] for b in doc["blocks"] for s in b["steps"] if "context" in s}
        self.assertTrue(used)
        metrics = json.dumps(self.row)
        self.assertIn('"contextGoals"', metrics)
        sizes = [len((self.root / "out" / x["rewrite"]).read_bytes()) if "rewrite" in x and (self.root / "out" / x["rewrite"]).is_file() else 0
                 for x in doc["contexts"]]
        largest = next(v for k, v in walk(self.row) if k == "maxGoalBytes")
        self.assertGreaterEqual(largest, max(sizes))

    def test_the_budget_is_checked_before_the_proof(self):
        """F27-032: replay applies the limit of the contextual statement, so the generator makes no evidence that replay rejects."""
        doc = json.loads((self.path / "composition.json").read_text())
        self.assertTrue(doc["contexts"])
        capture = json.loads((self.path / "capture.json").read_text())
        plain = next(v for k, v in walk(self.row) if k == "maxGoalBytes")
        text = "x" * plain
        self.assertIsNone(region_replay.context_failure(text, capture, evidence.budget(limits=dict(bytes=plain))))
        self.assertEqual(region_replay.context_failure(text, capture, evidence.budget(limits=dict(bytes=plain - 1)))["reason"], "verifier-limit")
        batch = regions.Batch(self.root / "small", "diff", cache=False, used_budget=evidence.budget(limits=dict(bytes=plain - 1)))
        (self.root / "small").mkdir()
        rows = {}
        batch.add([t.encode().decode() for t in self.texts], self.NAMES[0], capture, "base.after_refines_base.before", rows.__setitem__
                  if False else lambda row: rows.update(row=row))
        batch.finish()
        self.assertNotEqual(rows["row"]["status"], PROVED)
        self.assertIn("verifier-limit", json.dumps(rows["row"]) + "".join(
            p.read_text() for p in (self.root / "small").rglob("attempts.jsonl")))


def walk(value, key=None):
    if type(value) is dict:
        for k, v in value.items():
            yield k, v
            yield from walk(v)
    elif type(value) is list:
        for v in value:
            yield from walk(v)


@fx.real_library_check
class Mixed(test_flags.Pairs, unittest.TestCase):
    """F27-058: vector lanes and a floating-point conversion in one function."""
    CASES = mixed_cases
    SHARDS = 1
    UNDECIDED = (*test_flags.Pairs.UNDECIDED, "REGIONS_REFUTED")

    def test_the_verdicts_agree_with_langref(self):
        """The two lanes differ in the input of the wrong lane, and the sign bit of a number differs after G_FNEG."""
        given = self.rows["wrong_lane"]["function"]["inputs"]
        self.assertNotEqual(given["$vgpr0"], given["$vgpr1"])
        half = self.rows["wrong_format"]["function"]["inputs"]["$vgpr2"] & 0x7fff
        self.assertLessEqual(half, 0x7c00)

    def test_the_theorem_is_about_a_floating_point_program(self):
        self.assertIn("FPProgram.Refines", self.rows["fold"]["function"]["theorem"])


class Results(unittest.TestCase):
    def test_missing_live_ins_across_an_edge(self):
        lines = ["bb.0:", "liveins: $vgpr0", "G_BR %bb.1", "bb.1:", "%0:_(s32) = COPY $vgpr0",
                 "%1:_(s64) = COPY $sgpr2_sgpr3", "S_ENDPGM 0"]
        body = fx.with_inputs(lines)
        self.assertEqual(body[1], "liveins: $vgpr0, $sgpr2, $sgpr3")
        self.assertEqual(fx.with_inputs(body), body)


if __name__ == "__main__":
    unittest.main()
