from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from borrow import CASES, bind, extract, check_borrow
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


@real_library_check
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
        report = check_borrow(self.source)
        refuted, = report["results"]["G_UADDO"]["body"]["certificates"]
        result, flags = refuted["observed"]["outputs"]
        self.assertEqual(result[0], result[1])
        self.assertEqual(flags, ["1", "0"])
        report["results"]["G_USUBO"]["proofs"][0]["dag"]["outputs"].reverse()
        with self.assertRaisesRegex(ValueError,"changed sibling evidence"):
            check_borrow(self.source,report)


@real_library_check
class VectorBorrow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from borrow import vector_capture
        cls.source = CASES / "vector-borrow.mir"
        cls.before, cls.pair, cls.after = vector_capture(cls.source,"G_USUBO")

    def test_bindings(self):
        from borrow import vector_dag
        for target, index, field, value in [
            (False,2,"lanes",4), (False,3,"pred","slt"), (False,3,"uses",2),
            (True,3,"mi","%5"), (True,2,"res",1), (True,3,"res",0),
            (True,2,"flags",["nuw"]), (True,3,"type","i1"),
            (True,3,"args",[{"in":1},{"in":0}]), (True,4,"op","G_SEXT")
        ]:
            before, after = deepcopy((self.before,self.after))
            (after if target else before)[index]["expr"][field] = value
            with self.subTest(field=field,target=target), self.assertRaises(ValueError):
                vector_dag(before,self.pair,after,"G_USUBO")
        for index, field, value in [(0,"lanes",1),(4,"reg","%4"),(4,"def","G_UADDO")]:
            after = deepcopy(self.after)
            after[index]["inputs"][0][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError,"wrong vector use"):
                vector_dag(self.before,self.pair,after,"G_USUBO")
        pair = deepcopy(self.pair)
        pair.inst.lifted = False
        with self.assertRaises(ValueError):
            vector_dag(self.before,pair,self.after,"G_USUBO")

    def test_vector_replay(self):
        from borrow import check_vector_borrow
        result = check_vector_borrow(self.source)
        cert, = result["refutation"]["body"]["certificates"]
        lo, hi, *flags = cert["observed"]["outputs"]
        self.assertEqual(lo[0], lo[1])
        self.assertEqual(hi[0], hi[1])
        self.assertEqual(flags, [["0","0"],["1","0"],["0000","0000"],["0001","0000"]])
        dag = result["proofs"][0]["dag"]
        self.assertEqual(dag["inputs"],[16]*4)
        self.assertEqual(len(dag["outputs"]),6)
        from candidates import proof_identity
        self.assertEqual(result["prover"], proof_identity()["prover"])
        with self.assertRaisesRegex(ValueError,"changed vector borrow"):
            check_vector_borrow(self.source,dict(result,prover="stale"))
        result["after"]["G_USUBO"][3]["expr"]["mi"] = "%5"
        with self.assertRaisesRegex(ValueError,"changed vector borrow"):
            check_vector_borrow(self.source,result)
