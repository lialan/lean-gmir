from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from compare import assess, check_group, compare
from worker import ROOT, digest, load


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

    def test_catalog_schedule(self):
        rows = [(dict(role="joint"), [{}])] * 42
        seed = self.policy["seeds"][0]
        rng = random.Random(seed)
        replay = dict(registryQueries=42, kernelProofs=0, proofDigest=digest([]), certificateBytes=300)
        pairs = []
        for _ in range(5):
            p = pair(1)
            p["order"] = rng.sample(["oracle","lean"],2)
            p["oracle"].update(calls=42, workload=digest(rows), version="5.3.3")
            p["lean"].update(replay, workload=digest(rows))
            pairs.append(p)
        group = dict(pairs=pairs, count=42, roles=dict(joint=42), branches=42,
                     summary=compare(pairs,self.policy))

        def check(data):
            check_group("joint", data, rows, self.policy, random.Random(seed), replay)

        check(group)
        for field, value in [("certificateBytes",1), ("proofDigest","forged")]:
            forged = [dict(p,lean=dict(p["lean"],**{field:value})) for p in pairs]
            with self.assertRaisesRegex(ValueError, field):
                check(dict(group,pairs=forged))
        with self.assertRaisesRegex(ValueError, "summary"):
            check(dict(group,summary={}))
        for key, value in [("branches",43), ("roles",{}), ("pairs",pairs[:-1]),
                           ("pairs",pairs + [pairs[0]])]:
            with self.assertRaises(ValueError):
                check(dict(group, **{key:value}))
        for key, value in [("order",pairs[0]["order"][::-1]),
                           ("oracle",dict(pairs[0]["oracle"],version="other")),
                           ("lean",dict(pairs[0]["lean"],proofDigest="other")),
                           ("lean",dict(pairs[0]["lean"],registryQueries=41,kernelProofs=1))]:
            with self.assertRaises(ValueError):
                check(dict(group, pairs=[dict(pairs[0], **{key:value}),*pairs[1:]]))
