from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import TOOL, XOR, pinned
from synthesis import search, prepare, solve
from worker import checked_registry
from history import run


class ScalarSearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rule, = [r for r in pinned(TOOL/"rules.json")["rules"] if r["id"] == XOR]
        cls.case, = prepare([rule])
        cls.jobs, cls.key = solve([cls.case])
        cls.certs, _ = run(":memory:", cls.jobs, checked_registry(), 1)

    def test_search(self):
        result = search(self.case, self.key, self.certs)
        self.assertTrue(result["recovered"])
        self.assertEqual(result["stats"]["counterexamples"], 1)
        self.assertGreater(result["stats"]["pruned_by_cex"], 0)
        self.assertEqual(len(result["valid"][0][1]), 4)

    def test_partial(self):
        for i in range(4):
            key = {k:v for k,v in self.key.items() if v != i}
            result = search(self.case, key, self.certs)
            self.assertFalse(result["valid"])
            self.assertGreater(result["stats"]["unknown"], 0)

    def test_missing_negative(self):
        key = {k:v for k,v in self.key.items() if self.certs[v]["status"] != "refuted"}
        result = search(self.case, key, self.certs)
        self.assertTrue(result["recovered"])
        self.assertEqual(result["stats"]["counterexamples"], 0)
        self.assertEqual(result["stats"]["pruned_by_cex"], 0)
        self.assertGreater(result["stats"]["unknown"], 0)

    def test_unrelated_negative(self):
        certs = [dict(c,dag=self.case["dags"][0]) if c["status"] == "refuted" else c
                 for c in self.certs]
        with self.assertRaisesRegex(ValueError, "wrong counterexample"):
            search(self.case,self.key,certs)

    def test_budget_is_not_a_refutation(self):
        from girs.synth import SynthLimits
        short = search(self.case,self.key,self.certs,SynthLimits(max_solver_calls=1))
        self.assertTrue(short["stats"]["budget_exhausted"])
        self.assertFalse(short["valid"])
        self.assertTrue(search(self.case,self.key,self.certs)["recovered"])
