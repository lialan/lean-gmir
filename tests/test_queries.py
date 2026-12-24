from complete_domain import complete
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from worker import call


class Queries(unittest.TestCase):
    def test_cubes(self):
        masks = complete((2, 2), poison=False)
        models = {m: {x for x, in complete((2,), poison=False) if not x & m[0] and x & m[1] == m[1]} for m in masks}
        lhs = [dict(width=2,lhs=list(map(str,m))) for m in masks]
        for m,r in zip(masks,call("feasible",lhs),strict=True):
            if models[m]:
                self.assertIn(int(r["value"]),models[m])
                self.assertEqual(r["status"],"feasible")
            else:
                self.assertEqual(r["status"],"infeasible")
        for n in masks:
            jobs = [dict(x,rhs=list(map(str,n))) for x in lhs]
            for m,r in zip(masks,call("implies",jobs),strict=True):
                diff = models[m] - models[n]
                if not models[m]:
                    self.assertEqual(r["status"],"vacuous")
                elif diff:
                    self.assertEqual(r["status"],"refuted")
                    self.assertIn(int(r["value"]),diff)
                else:
                    self.assertEqual(r["status"],"proved")

    def test_invalid(self):
        for q in [dict(width=1,lhs=["0","2"]),dict(width=4,lhs=["f","0"],rhs=["0","0"])]:
            self.assertIn("diagnostic",call("feasible",[q])[0])


if __name__ == "__main__":
    unittest.main()
