from itertools import product
from pathlib import Path
from unittest.mock import patch
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
from fact_implication import catalog, check, precond, validate


class Facts(unittest.TestCase):
    def test_minimum(self):
        # All concrete values have a sign bit, but unknown facts imply neither sign.
        sign = [[("msb", ("Z", 0))], [("msb", ("O", 0))]]
        empty = []
        zero = [("all", ("Z", 0))]
        one = [("one", 0)]
        defined = [("def", 0)]
        high = [("hiones", ("Z", 0), 1)]
        masks = [empty, zero, one, defined, high, zero+one, high+defined,
                 [("lowones", ("O", 0), "r")]]
        targets = [[], [empty], sign, *[[p] for p in masks]]
        jobs = [([2,1], 1, p, d) for p in masks for d in targets]
        answers = check(jobs)
        facts = [[(z,o,b),(0,0,False)] for z,o,b in product(range(4),range(4),[True,False])
                 if not z & o]
        for (vw,rw,p,d), result in zip(jobs, answers, strict=True):
            models = [f for f in facts if precond.eval_pred(p,f,vw,rw)]
            ok = all(precond.eval_dnf(d,f,vw,rw) for f in models)
            expected = "vacuous" if not models else "proved" if ok else "refuted"
            self.assertEqual(result["status"],expected,(p,d))
            if expected == "refuted":
                self.assertIn(result["facts"],models)
                self.assertFalse(precond.eval_dnf(d,result["facts"],vw,rw))

    def test_relations(self):
        for vw in ([2, 2], [2, 1], [1, 2]):
            atoms = [(k,0,1) for k in ("ule","ult","abits","ltw","ugew")]
            atoms += [(k,(b,0),1) for k in ("lead","trail","leadc","trailc") for b in "ZO"]
            if vw[0] == vw[1]:
                atoms.append(("all2",("O",0),("Z",1)))
            masks = [[a] for a in atoms] + [[], [("all",("O",0)), ("ltw",0,1)]]
            facts = list(product(*[[(z,o,False) for z,o in product(range(1 << w), repeat=2)
                                    if not z & o] for w in vw]))
            jobs = [(vw,1,p,[q]) for p,q in product(masks,repeat=2)]
            for (_,_,p,d), result in zip(jobs, check(jobs), strict=True):
                models = [f for f in facts if precond.eval_pred(p,f,vw,1)]
                ok = all(precond.eval_dnf(d,f,vw,1) for f in models)
                expected = "vacuous" if not models else "proved" if ok else "refuted"
                self.assertEqual(result["status"],expected,(vw,p,d))

    def test_wide_union(self):
        # Once the shared first union holds, choosing the bits of the second
        # union cannot falsify it. Avoid enumerating 2^64 such assignments.
        left = ("all2", ("O", 1), ("Z", 2))
        right = ("all2", ("Z", 0), ("O", 3))
        cross = ("all2", ("O", 1), ("O", 3))
        jobs = [([64]*4, 64, [left,right], [q]) for q in [[left], [cross,left]]]
        # Either side of the union suffices, even when a second wide
        # condition has exponentially many minimal satisfying assignments.
        for i in (1,3):
            jobs.append(([64]*4, 64, [("all",("O",i)),left], [[cross,left]]))
        self.assertEqual([r["status"] for r in check(jobs)],
                         ["proved", "refuted", "proved", "proved"])

    def test_fp_analysis(self):
        # Concrete integral values are finite. Reporting integrality need not
        # narrow a separate class mask, even if the inferred facts are sound.
        integral = [("fpintegral", 0)]
        finite = [("fpclass", 0, 504)]
        normal = [("fpclass", 0, 264)]
        jobs = [([32],32,p,[q]) for p,q in [(integral,finite), (normal,finite),
                (normal,integral), (finite+integral,normal), ([],[("fpclass",0,1023)])]]
        results = check(jobs)
        self.assertEqual([r["status"] for r in results],
                         ["refuted","proved","refuted","refuted","proved"])
        self.assertEqual(results[0]["facts"][0][3:5], (1023,True))

    def test_ranges(self):
        # Unsigned i8 and signed i8 imply separate tighter endpoints.
        unsigned = ("fprange",0,False,8)
        signed = ("fprange",0,True,8)
        larger = ("fprange",0,True,16)
        wide = ("fprange",0,True,32)
        huge = ("fprange",0,True,64)
        finite = ("fpclass",0,504)
        cases = [([unsigned],[signed]), ([signed],[unsigned]), ([unsigned,signed],[larger]),
                 ([larger],[finite]), ([finite],[larger]), ([],[huge]), ([huge],[wide])]
        jobs = [([w],w,p,[q]) for w in [16,32,64] for p,q in cases]
        for (vw,_,p,q),r in zip(jobs,check(jobs),strict=True):
            ok = len(p) == 2 or (p == [huge] and vw == [16])
            self.assertEqual(r["status"], "proved" if ok else "refuted", (vw,p,q))

    def test_precision(self):
        jobs = []
        for w,fw,precision in [(16,16,11), (32,32,24), (64,64,53)]:
            for signed in (False,True):
                for p in ([("all",("Z",0))], [("all",("O",0))],
                          [("hiones",("Z",0),1)], [("hiones",("Z",0),2)],
                          [("lowones",("Z",0),3)]):
                    jobs.append(([w,precision,precision+1,w-precision],w,p,
                                 [[("fitsfp",0,signed,fw)]]))
        expected = ["proved","refuted","proved","refuted","proved",
                    "proved","proved","proved","refuted","proved"]
        self.assertEqual([r["status"] for r in check(jobs)], expected*3)

    def test_evidence(self):
        data = catalog()
        rows = data["queries"]
        self.assertEqual(len(rows), 1162)
        self.assertEqual(sum(r["selected"] for r in rows[:595]), 557)
        self.assertTrue(all("dropped" in r for r in rows[595:]))
        index = next(i for i,r in enumerate(rows) if "facts" in r["result"])
        with patch("fact_implication.catalog",return_value=data):
            validate(data)
            for bad in (rows[:-1], rows[::-1], [*rows[:index],dict(rows[index], result={"status":"proved"}),
                                              *rows[index+1:]]):
                with self.assertRaisesRegex(ValueError,"changed guard evidence"):
                    validate(dict(data, queries=bad))

    def test_invalid(self):
        for atom in [("fpclass",0,1024), ("fpintegral",0), ("fitsfp",0,True,80),
                     ("fitsfp",0,1,16), ("def",True), ("all",("X",0)), ("one",-1), ("def",1),
                     ("ult",0,1), ("all2",("O",0),("Z",1)), ("lowones",("O",0),1)]:
            with self.assertRaises(ValueError):
                check([([8],8,[atom],[[]])])
