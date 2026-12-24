from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import TOOL, XOR, pinned
from synthesis import prepare, search, solve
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
        self.assertEqual(len(result["proofs"]), 4)

    def test_partial(self):
        for i in range(4):
            key = {k:v for k,v in self.key.items() if v != i}
            self.assertFalse(search(self.case, key, self.certs)["recovered"])

    def test_missing_negative(self):
        self.assertTrue(all(c["status"] == "proved" for c in self.certs))
        self.assertTrue(search(self.case, self.key, self.certs)["recovered"])

    def test_unrelated_statement(self):
        certs = [dict(c, dag=self.case["dags"][0]) for c in self.certs]
        with self.assertRaisesRegex(ValueError, "wrong guarded statement"):
            search(self.case,self.key,certs)

    def test_budget_is_not_a_refutation(self):
        missing = [dict(status="unknown", reason="limit"), *self.certs[1:]]
        self.assertEqual(search(self.case,self.key,missing), dict(recovered=False, proofs=[]))
        self.assertTrue(search(self.case,self.key,self.certs)["recovered"])

    def test_constant_bindings(self):
        from copy import deepcopy
        changed = deepcopy(self.certs)
        changed[0]["dag"]["guard"] = ["true"]
        with self.assertRaisesRegex(ValueError, "wrong guarded statement"):
            search(self.case, self.key, changed)

    def test_binary32_facts(self):
        from girs import precond, valuefacts
        rule, = [r for r in pinned(TOOL/"rules.json")["rules"] if r["id"] == "synth_sitofp_85481d55"]
        case, = prepare([rule])
        src, _, widths, _ = case["schedules"][0]
        for bits, allowed in [("00000000",True), ("80000000",False),
                              ("3f000000",False), ("7fc00000",False)]:
            f = valuefacts.concrete((0,0,True),int(bits,16),32)
            self.assertEqual(precond.eval_pred(case["pred"],[f],widths,src[1]),allowed)
