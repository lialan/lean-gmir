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
        self.assertEqual(result["counterexamples"], 8)
        self.assertEqual(len(result["retained"]), 1)
        self.assertEqual(search(dag, 254, self.registry)["retained"], [])
        self.assertEqual(search(dag, mask, self.registry, result["evidence"]), result)
        bad = deepcopy(result["evidence"])
        bad["body"]["certificates"][1]["observed"]["guard"] = False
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
