from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import bits, literal
from opcheck import OPS, PROBES, STATUS, check_observations, fold_jobs, number, scalar_jobs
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
    if name not in OPS:
        return 0
    statements = scalar_jobs(name, rows)
    for start in range(0, len(statements), 64):
        check_observations(statements[start:start+64], "GMIR.Quote", name)
    return len(statements)


def division_jobs(samples):
    """Check both DIVREM slots against llc's separate DIV and REM results."""
    for prefix in ("G_U","G_S"):
        div, rem = prefix+"DIV", prefix+"REM"
        for q, r in zip(samples[div],samples[rem],strict=True):
            w = q["w"]
            require(q.keys() == r.keys() == {"w","ops","out"} and
                    type(w) is int and w == r["w"] and len(q["ops"]) == 2 and
                    q["ops"] == r["ops"] and
                    (q["out"] is None) == (r["out"] is None), "unpaired division")
            args = []
            for operand in q["ops"]:
                width, x = operand.split(":")
                require(int(width) == w, "division width")
                args.append(literal(w,number(w,x)))
            if q["out"] is None:
                continue
            nodes = [[div,[w],args], [rem,[w],args], [div+"REM",[w,w],args]]
            values = [literal(w,number(w,row["out"])) for row in (q,r)]
            outputs = []
            for refs in ((["n",0,0],["n",1,0]), (["n",2,0],["n",2,1])):
                for value, ref in zip(values,refs,strict=True):
                    outputs.extend([[value,ref],[ref,value]])
            yield dict(nodes=nodes,inputs=[],guard=["true"],outputs=outputs)


class FoldSamples(unittest.TestCase):
    def test_closed_results(self):
        from candidates import prove_chunk
        from test_worker import call

        low = dict(w=8, ops=["8:ff","8:01"], res=0, out="00")
        carry = dict(low, w=1, res=1, out="1")
        for rows in ([low], [low,carry,carry], [low,dict(carry,res=True)]):
            with self.assertRaises(ValueError):
                list(fold_jobs("G_UADDO",rows))
        pair, = fold_jobs("G_UADDO",[carry,low])
        self.assertEqual(pair["nodes"][0][1], [8,1])
        wrong, = fold_jobs("G_UADDO",[low,dict(carry,out="0")])
        result, = call("eval", [dict(dag=wrong, inputs=[])])
        self.assertFalse(result["refines"])
        reverse, = fold_jobs("G_BITREVERSE",[dict(w=32,ops=["32:1"],out="80000000")])
        self.assertEqual(len(prove_chunk([pair,reverse])),2)

    def test_paired_division(self):
        from candidates import prove_chunk
        from test_worker import call

        q = dict(w=8,ops=["8:f9","8:03"],out="fe")
        r = dict(q,out="ff")
        def jobs(div, rem):
            return list(division_jobs(dict(G_SDIV=[div],G_SREM=[rem],G_UDIV=[],G_UREM=[])))
        for mismatch in (dict(r,w=16), dict(r,ops=q["ops"][::-1]), dict(r,out=None),
                         dict(r,res=1)):
            with self.assertRaisesRegex(ValueError,"unpaired"):
                jobs(q,mismatch)
        for args in (["8:f9","8:00"],["8:80","8:ff"]):
            self.assertEqual(jobs(dict(q,ops=args,out=None),dict(r,ops=args,out=None)),[])
        args = ["8:f9","8:ff"]
        minus_one, = jobs(dict(q,ops=args,out="07"),dict(r,ops=args,out="00"))
        self.assertEqual(len(prove_chunk([minus_one])),1)
        dag, = jobs(q,r)
        self.assertEqual(len(prove_chunk([dag])),1)
        swapped, = jobs(r,q)
        row, = call("eval", [dict(dag=swapped, inputs=[])])
        self.assertFalse(row["refines"])
        self.assertEqual(len(row["outputs"]),8)
        self.assertTrue(all(a != b for a,b in row["outputs"]))

    def test_conversion_widths(self):
        rows = [dict(w=w,ops=["8:01"],out=x) for w,x in
                [(16,"3c00"),(32,"3f800000"),(64,"3ff0000000000000")]]
        jobs = list(fold_jobs("G_SITOFP",rows))
        self.assertEqual([d["nodes"][0][1] for d in jobs], [[16],[32],[64]])

    def test_all_conversion_results(self):
        from candidates import prove_chunk
        from test_worker import call

        rows = [dict(w=8,ops=["16:"+x],out=y) for x,y in
                [("7c00","7f"),("fc00","80"),("7e01","00")]]
        jobs = list(fold_jobs("G_FPTOSI_SAT",rows))
        self.assertEqual(len(jobs),3)
        jobs.extend(fold_jobs("G_FPTRUNC",[dict(w=16,ops=["32:3f801000"],out="3c00")]))
        for op in ("G_FPTOSI","G_FPTOUI"):
            observations = [dict(w=8,ops=["16:"+x],out=y) for x,y in
                       [("3c00","01"),("4000","02"),("7c00",None)]]
            jobs.extend(fold_jobs(op,observations))
        self.assertEqual(len(prove_chunk(jobs)),8)
        wrong, = fold_jobs("G_FPTOUI_SAT",rows[:1])
        result, = call("eval", [dict(dag=wrong, inputs=[])])
        self.assertFalse(result["refines"])
        for bad in (rows + rows[:1], [dict(rows[0],out=None)]):
            with self.assertRaises(ValueError):
                list(fold_jobs("G_FPTOSI_SAT",bad))

    def test_exact_result(self):
        shift = dict(w=8, ops=["8:0x01","8:0x08"], out=None)
        carry = dict(w=1, res=1, ops=["8:0xff","8:0x1"], out="0x1")
        for name, row in [("G_SHL",shift), ("G_UADDO",carry)]:
            self.assertEqual(compare(name,[row]), 1)
            with self.assertRaisesRegex(ValueError, name):
                compare(name,[dict(row,out="0x0")])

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
        self.assertEqual(compare("G_FCMP",rows), 4)
        self.assertEqual(compare("G_STRICT_FCMP",[dict(r,rm=1) for r in rows]), 4)
        self.assertEqual(compare("G_IS_FPCLASS",[
            dict(w=1,imm=1,ops=["16:7c01"],out="1"),
            dict(w=1,imm=2,ops=["16:7e01"],out="1")]), 2)
        self.assertEqual(compare("G_FCOPYSIGN",[
            dict(w=16,ops=["16:7c01","32:80000000"],out="fc01")]), 1)
        with self.assertRaisesRegex(ValueError, "G_FNEG"):
            compare("G_FNEG",[dict(w=16,ops=["16:7c01"],out="fe01")])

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

    def test_scalar_observations(self):

        carry = dict(w=1,ops=["8:ff","8:01"],res=1,out="1")
        shift = dict(w=8,ops=["8:01","8:08"],out=None)
        trap = dict(w=8,ops=["8:80","8:ff"],out=None)
        low = dict(w=8,ops=["8:ff","8:01","1:0"],res=0,out="0")
        for module, cases in [
                ("GMIR.Quote",[("G_UADDO",carry,"0"),("G_SHL",shift,"0")]),
                ("GMIR.IntegerFold",[("G_SDIV",trap,"80"),("G_UADDE",low,"1")])]:
            check_observations([s for name,row,_ in cases for s in scalar_jobs(name,[row])],
                               module,"scalar fold")
            for name,row,wrong in cases:
                with self.assertRaisesRegex(ValueError,"scalar fold proof"):
                    check_observations(scalar_jobs(name,[dict(row,out=wrong)]),module,"scalar fold")
        for bad in (dict(carry,res=0),dict(carry,res=True),dict(carry,imm=1)):
            with self.assertRaises(ValueError):
                scalar_jobs("G_UADDO",[bad])

    def test_unary_proofs(self):
        from opcheck import unary_jobs, check_observations

        def check(jobs):
            check_observations(jobs,"GMIR.FoldRequest","unary fold")

        nan = dict(w=32,ops=["32:7fc00000"],out=None)
        overflow = dict(w=8,ops=["16:5800"],out=None)
        half = dict(w=8,ops=["16:4100"],out="03")
        check(unary_jobs("G_FPTOSI",[nan,overflow]) + unary_jobs("G_LROUND",[half]) +
              unary_jobs("G_INTRINSIC_LRINT",[dict(half,out="02")]))
        for bad in (dict(nan,out="0"),dict(overflow,out="0"),dict(half,out=None)):
            with self.assertRaisesRegex(ValueError,"unary fold proof"):
                check(unary_jobs("G_FPTOSI",[bad]))
        for bad in (dict(nan,res=1),dict(nan,w=True),dict(nan,ops=["8:01"])):
            with self.assertRaises(ValueError):
                unary_jobs("G_FPTOSI",[bad])

    @real_library_check
    def test_non_strict_results(self):
        from opcheck import floating_jobs, check_observations

        # A tiny negative product rounds to -0. Adding +0 then gives +0.
        product = dict(w=16,ops=["16:8001","16:1","16:0"],out="8000")
        zero = dict(w=16,ops=["16:8000","16:0"],out="8000")
        nan = dict(w=16,ops=["16:7c01","16:3c00"],out="7e01")
        cases = {"G_FMA":product, "G_FMAD":dict(product,out="0"),
                 "G_FMINIMUM":zero, "G_FMAXIMUM":dict(zero,out="0"),
                 "G_FMINNUM":nan, "G_FMINNUM_IEEE":nan, "G_FMINIMUMNUM":dict(nan,out="3c00"),
                 "G_FDIV":dict(w=16,ops=["16:3c00","16:0"],out="7c00"),
                 "G_FLDEXP":dict(w=16,ops=["16:3c00","32:ffffffff"],out="3800")}
        def check(jobs):
            check_observations(jobs,"GMIR.FloatingFold","non-strict fold")
        check([s for name,row in cases.items() for s in floating_jobs(name,[row])])
        for name,wrong in (("G_FMAD",product),("G_FMAXIMUM",zero),("G_FMINIMUMNUM",nan)):
            with self.assertRaisesRegex(ValueError,"non-strict fold proof"):
                check(floating_jobs(name,[wrong]))
        for bad in (dict(product,status=0),dict(product,rm=1),dict(product,ops=zero["ops"])):
            with self.assertRaises(ValueError):
                floating_jobs("G_FMAD",[bad])

    @real_library_check
    def test_strict_proofs(self):
        from opcheck import check_strict, floating_jobs
        div = dict(w=16,ops=["16:3c00","16:0000"],out="7c00",status=2,rm=1)
        fma = dict(w=16,ops=["16:3c01","16:3bfe","16:bc00"],out="8010",status=0,rm=1)
        jobs = floating_jobs("G_STRICT_FDIV", [div,dict(div,rm=2)])
        self.assertEqual(len(jobs),2)
        check_strict(jobs + floating_jobs("G_STRICT_FMA",[fma]))
        from unittest.mock import patch
        from subprocess import CompletedProcess
        with patch("opcheck.subprocess.run",return_value=CompletedProcess([],0,"","")):
            with self.assertRaisesRegex(ValueError, "strict fold proof"):
                check_strict(jobs)
        for change in (dict(status=0),dict(out="fc00")):
            with self.assertRaisesRegex(ValueError, "strict fold proof"):
                check_strict(floating_jobs("G_STRICT_FDIV",[dict(div,**change)]))
        for change in (dict(status=True),dict(rm=5),dict(ops=["16:3c00","32:0"]),
                       dict(ops=["16:3c00"]),dict(res=1)):
            with self.assertRaises(ValueError):
                floating_jobs("G_STRICT_FDIV",[dict(div,**change)])

    @real_library_check
    def test_strict_value_only(self):
        from opcheck import check_strict, floating_jobs
        scale = dict(w=16,rm=1,ops=["16:3c00","32:ffffffff"],out="3800")
        cmp = dict(w=1,rm=1,pred="uno",ops=["16:7c01","16:3c00"],out="1")
        jobs = floating_jobs("G_STRICT_FLDEXP",[scale])
        for name in ("G_STRICT_FCMP","G_STRICT_FCMPS"):
            jobs.extend(floating_jobs(name,[cmp]))
        self.assertEqual(len(set(jobs)),3)
        check_strict(jobs)
        for name, row in (("G_STRICT_FLDEXP",scale),("G_STRICT_FCMP",cmp)):
            with self.assertRaisesRegex(ValueError, "strict fold proof"):
                check_strict(floating_jobs(name,[dict(row,out="0")]))
            with self.assertRaises(ValueError):
                floating_jobs(name,[dict(row,status=0)])
        with self.assertRaisesRegex(ValueError, "strict fold proof"):
            check_strict(floating_jobs("G_STRICT_FCMP",[dict(cmp,pred="bogus",out="0")]))
        for change in (dict(pred='bad"'),dict(w=16),dict(rm=0),dict(ops=["16:0","32:0"])):
            with self.assertRaises(ValueError):
                floating_jobs("G_STRICT_FCMPS",[dict(cmp,**change)])
        with self.assertRaises(ValueError):
            floating_jobs("G_STRICT_FLDEXP",[dict(scale,ops=["16:0","16:0"])])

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
