from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from opcheck import compare


class FoldSamples(unittest.TestCase):
    def test_exact_result(self):
        shift = dict(w=8, ops=["8:0x01","8:0x08"], out=None)
        carry = dict(w=1, res=1, ops=["8:0xff","8:0x1"], out="0x1")
        for name, row in [("G_SHL",shift), ("G_UADDO",carry)]:
            self.assertEqual(compare(name,[row]), 1)
            with self.assertRaisesRegex(ValueError, name):
                compare(name,[dict(row,out="0x0")])

    def test_profile(self):
        row = dict(w=32, ops=["32:0x3fc00000"], out="0x1")
        self.assertEqual(compare("G_FPTOSI",[row,dict(row,w=8)]), 1)
        self.assertEqual(compare("G_STRICT_FPTOSI",[row]), 0)
        with self.assertRaises(ValueError):
            compare("G_FPTOSI",[dict(row,out="0x100000001")])

    def test_ieee_bits(self):
        def cmp(pred, a, b, out):
            return dict(w=1, pred=pred, ops=[f"16:{a}",f"16:{b}"], out=out)
        rows = [cmp("oeq","8000","0","1"), cmp("ole","fc00","8001","1"),
                cmp("uno","7c01","3c00","1"), cmp("one","fe01","0","0")]
        self.assertEqual(compare("G_FCMP",rows), 4)
        self.assertEqual(compare("G_STRICT_FCMP",rows), 0)
        self.assertEqual(compare("G_IS_FPCLASS",[
            dict(w=1,imm=1,ops=["16:7c01"],out="1"),
            dict(w=1,imm=2,ops=["16:7e01"],out="1")]), 2)
        self.assertEqual(compare("G_FCOPYSIGN",[
            dict(w=16,ops=["16:7c01","32:80000000"],out="fc01")]), 1)
        with self.assertRaisesRegex(ValueError, "G_FNEG"):
            compare("G_FNEG",[dict(w=16,ops=["16:7c01"],out="fe01")])

    def test_overflow_pair(self):
        from worker import call
        for name, result in [("G_UADDO","0"),("G_SADDO","1"),("G_SMULO","1"),
                             ("G_UMULO","0"),("G_USUBO","1"),("G_SSUBO","0")]:
            refs = [["n",0,i] for i in range(2)]
            dag = dict(inputs=[8,8],guard=["true"],outputs=[[r,r] for r in refs],
                       nodes=[[name,[8,1],[["in",0,8],["in",1,8]]]])
            xs = ("01","02") if "SUB" in name else ("7f","02")
            values = [["poison","00","00"],["02","00","00"]]
            samples = [[[x,"00","00"] for x in xs], values]
            a,b = call("evalBatch",[dict(dag=dag,samples=samples)])[0]["rows"]
            self.assertEqual(a["outputs"][1], [result,result])
            self.assertEqual(b["outputs"], [["poison","poison"]]*2)
