from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from borrow import CASES, bind, extract, search


class Borrow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = CASES / "borrow.mir"
        cls.rows, cls.pair = extract(cls.source)

    def test_capture(self):
        self.assertEqual(bind(self.rows,self.pair), (("var",0),("var",1)))
        for field, value in [("uses",2), ("flags",["samesign"]), ("type","s1"),
                             ("pred","slt"), ("reg","%4"), ("args",[{"in":1},{"in":0}])]:
            rows = deepcopy(self.rows)
            rows[3]["expr"][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                bind(rows,self.pair)

    def test_inputs(self):
        for field, value in [("noundef",False), ("reg","%3"), ("type","s32"), ("def","COPY")]:
            rows = deepcopy(self.rows)
            for r in rows[2:4]:
                r["inputs"][0][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError,"unstable"):
                bind(rows,self.pair)

    def test_replay(self):
        report = search(self.source)
        refuted, = report["results"]["G_UADDO"]["body"]["certificates"]
        self.assertEqual(refuted["observed"]["outputs"],[["80000000","80000000"],["1","0"]])
        report["results"]["G_USUBO"]["proofs"][0]["dag"]["outputs"].reverse()
        with self.assertRaisesRegex(ValueError,"changed sibling evidence"):
            search(self.source,report)
