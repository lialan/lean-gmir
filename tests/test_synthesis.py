from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import TOOL, XOR, pinned
from synthesis import facts, prepare, search, solve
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

    def test_constant_bindings(self):
        src, _, widths, _ = self.case["schedules"][0]
        samples = self.case["witnesses"][0]
        for binding in (["poison","ff","00"], [samples[0][0],"00","00"], ["01","ff","00"]):
            bad = [binding,samples[1]]
            with self.assertRaisesRegex(ValueError, "inexact constant"):
                facts(bad,src,widths,(0,))

    def test_binary32_facts(self):
        from girs import precond
        rule, = [r for r in pinned(TOOL/"rules.json")["rules"] if r["id"] == "synth_sitofp_85481d55"]
        case, = prepare([rule])
        src, _, widths, _ = case["schedules"][0]
        for bits, allowed in [("00000000",True), ("80000000",False),
                              ("3f000000",False), ("7fc00000",False)]:
            f = facts([[bits,"00000000","00000000"]],src,widths,())
            self.assertEqual(precond.eval_pred(case["pred"],f,widths,32),allowed)
