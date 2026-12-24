from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import carry
from lanes import evaluate, verify
from test_worker import evaluate as evaluate_row
from replay import binding
from worker import canonical, checked_registry


class Lanes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = checked_registry()

    def setUp(self):
        poison = ["poison","00000000","00000000"]
        one = binding(32,1)
        xs = [[binding(32,-1),one], [poison,one], [one,one]]
        self.job = dict(lanes=3,source=[2,1,0,0],target=[2,1,0,0],dag=carry(),inputs=[xs])

    def test_paired(self):
        result, = evaluate(self.job, evaluate_row)
        self.assertEqual([[a[0] for a in r["outputs"]] for r in result],
                         [["00000002","0"],["poison","poison"],["00000000","1"],["00000000","1"]])
        cert = verify(self.job,self.registry)
        verify(self.job,self.registry,cert)
        with self.assertRaisesRegex(ValueError,"stale vector"):
            verify(dict(self.job,source=[1,0],target=[1,0]),self.registry,cert)

    def test_mismatch(self):
        for change in [dict(target=[2,0,1,0]), dict(lanes=4), dict(source=[-1],target=[-1]),
                       dict(source=[3],target=[3]),dict(target=[2,True,0,0]),dict(scalable=True)]:
            with self.assertRaises(ValueError):
                verify(dict(self.job,**change),self.registry)
