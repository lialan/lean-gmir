from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from egraph import match, patterns, statements
from worker import call, issue, replay


class EGraph(unittest.TestCase):
    def test_dump(self):
        lines = [f"{name}: {lhs} => {rhs}" + (" ; exact-defined: a" if drops else "")
                 for name,lhs,rhs,drops in patterns()]
        self.assertEqual(match(lines + ["other: ?a => ?a"]), ["other"])
        for bad in [lines[:-1], lines + lines[:1], lines[:-1] + [lines[-1].split(" ;")[0]]]:
            with self.assertRaises(ValueError):
                match(bad)

    def test_direction(self):
        forward, reverse = statements("(G_XOR ?a ?a)", "0", True, 8)
        jobs = [dict(dag=d, samples=[[["poison","00","00"]]])
                for d in [forward, reverse, dict(reverse,guard=["true"])]]
        rows = [r["rows"][0] for r in call("evalBatch",jobs)]
        self.assertEqual([(r["guard"],r["refines"]) for r in rows],
                         [(True,True),(False,False),(True,False)])
        bad = jobs[-1:]
        cert, = replay(bad, issue(bad))
        self.assertEqual(cert["status"], "refuted")

    def test_keep_overflow_slot(self):
        for dag in statements("(G_UADDO:0 ?a ?b)", "(G_ADD ?a ?b)", False, 8):
            sample = [["ff","00","00"],["01","00","00"]]
            result, = call("evalBatch",[dict(dag=dag,samples=[sample])])
            self.assertEqual(result["rows"][0]["outputs"], [["00","00"],["1","1"]])
            self.assertEqual([n[0] for n in dag["nodes"]].count("G_UADDO"), 1)
