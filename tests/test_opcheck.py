from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import bits
from opcheck import PROBES, STATUS, number
from worker import exchange, require
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


def probe(name, rows):
    jobs = []
    for row in rows:
        operands = []
        for encoded in row["ops"]:
            w, x = encoded.split(":")
            operands.append([int(w),bits(int(w), number(int(w),x))])
        require(("rm" in row) == name.startswith("G_STRICT_") and
                ("status" in row) == (name in STATUS), "fold environment")
        jobs.append([name,row.get("rm",1),row["w"],row.get("pred",row.get("imm")),
                     row.get("res",0),operands])
    for i in range(0,len(jobs),4096):
        requests = [("evalPinnedFold",jobs[j:j+128]) for j in range(i,min(i+4096,len(jobs)),128)]
        results = (r for batch in exchange(requests) for r in batch)
        for row, got in zip(rows[i:i+4096],results,strict=True):
            w, expected = row["w"], row["out"]
            want = None if expected is None else bits(w,number(w,expected))
            require(type(got) is list and len(got) == 2 and got[0] == want and
                    ("status" not in row or got[1] == row["status"]),
                    f"{name} {row} evaluated to {got}")
    return len(rows)


def compare(name, rows):
    if name in PROBES:
        return probe(name, rows)
    return 0


class FoldSamples(unittest.TestCase):
    def test_profile(self):
        row = dict(w=32, ops=["32:0x3fc00000"], out="0x1")
        self.assertEqual(compare("G_FPTOSI",[row,dict(row,w=8)]), 2)
        self.assertEqual(compare("G_STRICT_FPTOSI",[row]), 0)
        with self.assertRaises(ValueError):
            compare("G_FPTOSI",[dict(row,out="0x100000001")])

    def test_ieee_bits(self):
        def cmp(pred, a, b, out):
            return dict(w=1, pred=pred, ops=[f"16:{a}",f"16:{b}"], out=out)
        rows = [cmp("oeq","8000","0","1"), cmp("ole","fc00","8001","1"),
                cmp("uno","7c01","3c00","1"), cmp("one","fe01","0","0")]
        self.assertEqual(compare("G_STRICT_FCMP",[dict(r,rm=1) for r in rows]), 4)

    def test_overflow_pair(self):
        from test_worker import call
        for name, result in [("G_UADDO","0"),("G_SADDO","1"),("G_SMULO","1"),
                             ("G_UMULO","0"),("G_USUBO","1"),("G_SSUBO","0")]:
            refs = [["n",0,i] for i in range(2)]
            dag = dict(inputs=[8,8],guard=["true"],outputs=[[r,r] for r in refs],
                       nodes=[[name,[8,1],[["in",0,8],["in",1,8]]]])
            xs = ("01","02") if "SUB" in name else ("7f","02")
            values = [["poison","00","00"],["02","00","00"]]
            observations = [[[x,"00","00"] for x in xs], values]
            a,b = call("eval", [dict(dag=dag, inputs=row) for row in observations])
            self.assertEqual(a["outputs"][1], [result,result])
            self.assertEqual(b["outputs"], [["poison","poison"]]*2)

    @real_library_check
    def test_strict_status(self):
        from test_worker import call
        a = dict(w=16,ops=["16:3c00","16:0000"],out="7c00",status=2,rm=1)
        self.assertEqual(compare("G_STRICT_FDIV",[a]),1)
        for key, val in (("rm",5),("out","fc00"),("status",0)):
            with self.assertRaisesRegex(ValueError, "G_STRICT_FDIV"):
                compare("G_STRICT_FDIV",[dict(a,**{key:val})])
        with self.assertRaisesRegex(ValueError,"environment"):
            compare("G_STRICT_FDIV",[{k:v for k,v in a.items() if k != "status"}])
        probes = [[name,1,1,"uno",0,[[16,x],[16,"0000"]]]
                  for name in ("G_STRICT_FCMP","G_STRICT_FCMPS")
                  for x in ("7d00","7e00")]
        self.assertEqual(call("evalFold",probes),[["1",1],["1",0],["1",1],["1",1]])

    def test_rounding(self):
        from test_worker import call
        # Halfway between 1 and its successor in binary16.
        rows = [["G_STRICT_FADD",rm,16,None,0,[[16,"3c00"],[16,"1000"]]]
                for rm in range(5)]
        self.assertEqual(call("evalFold",rows),[[x,16] for x in
                         ("3c00","3c00","3c01","3c00","3c01")])
        # (1 + 2^-10) * (1 - 2^-10) - 1 cancels only after double rounding.
        rows = [[op,1,16,None,0,[[16,"3c01"],[16,"3bfe"],[16,"bc00"]]]
                for op in ("G_FMA","G_FMAD")]
        self.assertEqual([r[0] for r in call("evalFold",rows)], ["8010","0000"])

    def test_conversions_and_nan(self):
        for op, out in (("G_FPTOSI",None),("G_FPTOSI_SAT","7f"),("G_FPTOUI_SAT","ff")):
            self.assertEqual(compare(op,[dict(w=8,ops=["16:7c00"],out=out)]),1)
        for op, out in (("G_FMINIMUMNUM","3c00"), ("G_FMINNUM","7f00"), ("G_FMINIMUM","7f00")):
            self.assertEqual(compare(op,[dict(w=16,ops=["16:7d00","16:3c00"],out=out)]),1)
        with self.assertRaisesRegex(ValueError,"G_FMINIMUM"):
            compare("G_FMINIMUM",[dict(w=16,ops=["16:7d00","16:3c00"],out="7e00")])

    def test_minmax_single_nan(self):
        from test_worker import call
        for w, snan, qnan, one in [(16,"7d00","7f00","3c00"),
                                   (32,"7f800001","7fc00001","3f800000"),
                                   (64,"7ff0000000000001","7ff8000000000001","3ff0000000000000")]:
            for op in ("G_FMINNUM","G_FMAXNUM"):
                for x in (snan,qnan):
                    for a,b in ((x,one),(one,x)):
                        jobs = [[op+suffix,1,w,None,0,[[w,a],[w,b]]]
                                for suffix in ("","_IEEE")]
                        self.assertEqual(call("evalFold",jobs),
                                         [[one,0],[qnan if x == snan else one,0]])

    def test_integer_fold_widths(self):
        from test_worker import call
        jobs = [[op,1,8,k,0,[[8,"01"]]] for op in ("G_ASSERT_SEXT","G_ASSERT_ZEXT")
                for k in (7,8,9)]
        jobs.extend([["G_INSERT",1,8,0,0,[[8,"a1"],[4,"b"]]],
                     ["G_INSERT",1,8,0,0,[[8,"01"],[8,"ab"]]]])
        results = call("evalFold",jobs)
        for valid, equal, wider in (results[:3],results[3:6]):
            self.assertEqual(valid, ["01",0])
            self.assertEqual(equal["diagnostic"], "malformed")
            self.assertEqual(wider["diagnostic"], "malformed")
        self.assertEqual(results[-2:], [["ab",0],[None,0]])

    def test_bitfield_index_types(self):
        from test_worker import call
        for op, expected in [("G_SBFX","f8"), ("G_UBFX","08")]:
            for i,k in [(8,16), (16,8), (16,16)]:
                args = [[8,"80"],[i,"04".zfill(i//4)],[k,"04".zfill(k//4)]]
                result, = call("evalFold", [[op,1,8,None,0,args]])
                if i == k:
                    self.assertEqual(result,[expected,0])
                else:
                    self.assertEqual(result["diagnostic"],"malformed")

    def test_integer_probes(self):
        rows = [
            ("G_INSERT",dict(w=8,ops=["8:ff","4:5"],imm=2,out="d7")),
            ("G_SBFX",dict(w=8,ops=["8:80","8:04","8:04"],out="f8")),
            ("G_BSWAP",dict(w=16,ops=["16:1234"],out="3412")),
            ("G_SREM",dict(w=8,ops=["8:80","8:ff"],out=None)),
            ("G_FSHL",dict(w=8,ops=["8:11","8:22","8:0c"],out="12")),
            ("G_ASSERT_SEXT",dict(w=8,ops=["8:f0"],imm=4,out=None)),
            ("G_SADDE",dict(w=1,ops=["8:7f","8:00","1:1"],res=1,out="1")),
            ("G_USUBE",dict(w=8,ops=["8:00","8:00","1:1"],res=0,out="ff")),
        ]
        for name, row in rows:
            self.assertEqual(compare(name,[row]),1)
            with self.assertRaisesRegex(ValueError,name):
                compare(name,[dict(row,out="0")])
        with self.assertRaises(ValueError):
            compare("G_USUBE",[dict(rows[-1][1],res=1)])
