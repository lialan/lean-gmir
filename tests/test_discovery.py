from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from discover import propose, search
from worker import call, canonical, digest


class Search(unittest.TestCase):
    def setUp(self):
        x = dict(w=8, type="s8", zero="0x0", one="0x0")
        self.row = dict(expr=dict(x, op="G_XOR", flags=[], args=[{"in":0},{"in":1}]),
                        inputs=[x,dict(x,zero="0xff")])
        self.registry = {canonical(d):"xorZero.left" for d in call("capabilities",[])["checked"]
                         if d["guard"] == ["zero",8,1] and d["nodes"][0][0] == "G_XOR"}

    def test_minimize(self):
        (_, dag, mask), = propose(self.row)
        result = search(dag, mask, self.registry)
        self.assertEqual(result["counterexamples"], 9)
        alternate = result["evidence"]["body"]["certificates"][-1]
        self.assertEqual(alternate["dag"]["outputs"], [[["n",0,0],["in",1,8]]])
        self.assertEqual(alternate["status"], "refuted")
        self.assertEqual(alternate["observed"]["outputs"], [["01","00"]])
        self.assertEqual(len(result["retained"]), 1)
        self.assertEqual(search(dag, 254, self.registry)["retained"], [])
        self.assertEqual(search(dag, mask, self.registry, result["evidence"]), result)
        bad = deepcopy(result["evidence"])
        bad["body"]["certificates"].pop()
        bad["sha256"] = digest(bad["body"])
        with self.assertRaises(ValueError):
            search(dag, mask, self.registry, bad)
        bad = deepcopy(result["evidence"])
        bad["body"]["certificates"][-1]["observed"]["guard"] = False
        bad["sha256"] = digest(bad["body"])
        with self.assertRaisesRegex(ValueError, "replay rejected"):
            search(dag, mask, self.registry, bad)

    def test_inconclusive(self):
        (_, dag, mask), = propose(self.row)
        with patch("discover.call", return_value=[dict(diagnostic="timeout")]*9):
            with self.assertRaisesRegex(ValueError, "inconclusive"):
                search(dag, mask, self.registry)

    def test_type_and_flag(self):
        for key, value in [("type","v1s8"), ("flags",["nsw"])]:
            row = deepcopy(self.row)
            row["expr"][key] = value
            with self.assertRaises(ValueError):
                list(propose(row))

    def test_joint_search(self):
        from catalog import JOINT, obligations
        from discover import joint_search
        dag, = [d for name,_,_,d in obligations() if name == JOINT]
        registry = {canonical(dag):"andSub"}
        row = dict(inputs=[dict(w=64),dict(const="0xF")],
                   instrs=[dict(op="G_AND"),dict(op="G_SUB")])
        with patch("discover.check_joint"):
            result = joint_search(row,registry)
            self.assertEqual(result["retained"], [dag])
            self.assertEqual(result["counterexamples"], 5)
            manifest = result["evidence"]
            self.assertEqual(joint_search(row,registry,manifest), result)
            bad = deepcopy(manifest)
            bad["body"]["certificates"].pop()
            with self.assertRaises(ValueError):
                joint_search(row,registry,bad)
            row["inputs"][1]["const"] = "0x1F"
            with self.assertRaises(ValueError):
                joint_search(row,registry,manifest)

    def test_parallel_evidence(self):
        from parallel import recover
        (_, dag, mask), = propose(self.row)
        record = dict(search(dag, mask, self.registry), window=self.row, dropped=1)
        self.assertEqual(recover(record, self.registry), record["evidence"]["body"]["certificates"])
        for key, bad in (("counterexamples", 7), ("retained", []), ("evidence", {})):
            with self.assertRaisesRegex(ValueError, "changed search " + key):
                recover({**record, key:bad}, self.registry)
        with patch("parallel.search", side_effect=TimeoutError), self.assertRaises(TimeoutError):
            recover(record, self.registry)

    def test_parallel_emission(self):
        from catalog import obligations
        from parallel import render
        from pilot import selection
        certs = [dict(status="proved", dag=d) for _,_,_,d in obligations()] + [None]*4
        rows = selection(certs)["records"]
        proofs = [r[-1] for r in rows]
        self.assertEqual(render([proofs], rows), render([proofs[::-1]], rows))
        for group in (proofs[1:], proofs + proofs[:1], proofs[1:] + proofs[1:2]):
            with self.assertRaisesRegex(ValueError, "pilot search coverage"):
                render([group], rows)
        with self.assertRaisesRegex(ValueError, "pilot proof changed"):
            render([[dict(proofs[0],lemma="wrong"), *proofs[1:]]], rows)
