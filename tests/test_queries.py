import unittest

from test_worker import call


# For each pair of masks (known zeros, known ones), the values of two bits that agree with them.
MODELS = {
    (0, 0): {0, 1, 2, 3}, (0, 1): {1, 3}, (0, 2): {2, 3}, (0, 3): {3},
    (1, 0): {0, 2}, (1, 1): set(), (1, 2): {2}, (1, 3): set(),
    (2, 0): {0, 1}, (2, 1): {1}, (2, 2): set(), (2, 3): set(),
    (3, 0): {0}, (3, 1): set(), (3, 2): set(), (3, 3): set()}


class Queries(unittest.TestCase):
    def test_cubes(self):
        masks = list(MODELS)
        lhs = [dict(width=2,lhs=list(map(str,m))) for m in masks]
        for m,r in zip(masks,call("feasible",lhs),strict=True):
            if MODELS[m]:
                self.assertIn(int(r["value"]),MODELS[m])
                self.assertEqual(r["status"],"feasible")
            else:
                self.assertEqual(r["status"],"infeasible")
        for n in masks:
            jobs = [dict(x,rhs=list(map(str,n))) for x in lhs]
            for m,r in zip(masks,call("implies",jobs),strict=True):
                diff = MODELS[m] - MODELS[n]
                if not MODELS[m]:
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
