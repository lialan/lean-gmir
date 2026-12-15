from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
from fact_implication import check, precond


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

    def test_invalid(self):
        for atom in [("def",True), ("all",("X",0)), ("one",-1), ("def",1),
                     ("ult",0,1), ("all2",("O",0),("Z",1)), ("lowones",("O",0),1)]:
            with self.assertRaises(ValueError):
                check([([8],8,[atom],[[]])])
