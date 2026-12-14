from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from compare import assess
from worker import ROOT, load


def pair(t):
    return dict(order=["lean","oracle"], oracle=dict(wallSeconds=1,maxProcessRSSKiB=10),
                lean=dict(wallSeconds=t,maxProcessRSSKiB=12))


class Comparison(unittest.TestCase):
    policy = load(ROOT/"integration/policy.json")["comparison"]

    def test_margins(self):
        report = assess([pair(1)]*5, self.policy)
        self.assertEqual(report["maxThroughputLoss"]["verdict"], "within")
        self.assertEqual(report["maxPeakRSSIncrease"]["verdict"], "outside")
        mixed = assess([pair(1)]*4+[pair(2)], self.policy)
        self.assertEqual(mixed["maxThroughputLoss"]["verdict"], "inconclusive")
        self.assertEqual(mixed["maxP95Increase"]["verdict"], "inconclusive")

    def test_incomplete(self):
        for pairs in [[pair(1)]*4, [pair(float("nan"))]*5, [pair(0)]*5,
                      [dict(pair(1),order=["lean","lean"])]*5]:
            with self.assertRaises(ValueError):
                assess(pairs, self.policy)
