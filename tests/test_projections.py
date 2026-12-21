from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from projections import projections, verify
from replay import sample
from worker import call
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


E, X, Y, F = [("var",i) for i in range(4)]
PHI = ("G_PHI",8,E,X,Y)
PREDS = {0:["left","right"]}
ZERO = ("lit",8,"0")


class Projections(unittest.TestCase):
    @real_library_check
    def test_replay(self):
        src = ("G_XOR",8,("G_PHI",8,E,X,X,X),Y)
        dst = ("G_XOR",8,X,Y)
        pred = {0:["a","b","c"]}
        saved = verify([2,8,8], pred, src, dst)
        self.assertEqual(len(saved["proofs"]), 3)
        with self.assertRaisesRegex(ValueError,"predecessor evidence"):
            verify([2,8,8], {0:["c","b","a"]}, src, dst, saved)

    def test_independent_edges(self):
        src = ("G_SUB",8,PHI,("G_PHI",8,F,X,Y))
        rows = list(projections([1,8,8,1], {**PREDS,3:["a","b"]}, src, ZERO))
        jobs = [dict(dag=d,samples=[[sample(8,7),sample(8,9)]]) for _,d in rows]
        self.assertEqual([r["rows"][0]["refines"] for r in call("evalBatch",jobs)],
                         [True,False,False,True])

    def test_poison_other_edge(self):
        dst = ("G_OR",8,("G_AND",8,X,Y),X)
        rows = list(projections([1,8,8], PREDS, PHI, dst))
        jobs = [dict(dag=d,samples=[[sample(8,7),["poison","00","00"]]]) for _,d in rows]
        self.assertEqual([r["rows"][0]["refines"] for r in call("evalBatch",jobs)], [False,True])

    def test_reject(self):
        for src, dst in [(PHI,E), (PHI,PHI), (("G_SUB",8,PHI,PHI),ZERO),
                         (("G_PHI",8,E,X,E),X), (("G_PHI",8,E,X,("G_ADD",8,X,Y)),X),
                         (("G_PHI",8,E,X,("lit",16,"0")),X), (X,X)]:
            with self.assertRaises(ValueError):
                list(projections([1,8,8], PREDS, src, dst))
        for widths, pred in [([2,8,8],PREDS), ([1,8,8],{0:["a","a"]}),
                             ([1,8,8],{0:["a"]}), ([1,8,8],{False:["a","b"]})]:
            with self.assertRaises(ValueError):
                list(projections(widths, pred, PHI, X))
