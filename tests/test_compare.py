from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from compare import assess, check_group, compare
from worker import ROOT, digest, load


def pair(t):
    return dict(order=["oracle","lean"], oracle=dict(wallSeconds=1,maxProcessRSSKiB=10),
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
        self.assertEqual(mixed["maxThroughputLoss"]["observedRange"], [0.0, 0.5])

    def test_parallel_order(self):
        from parallel import schedule
        windows = {"z": None, "a": None}
        rows = list(schedule(windows, self.policy))
        self.assertEqual([(r["workers"], r["windows"]) for r in rows],
                         [(1, ["a", "z"]), (self.policy["workers"], ["a", "z"])] *
                         (self.policy["minimumPairs"] * self.policy["parallelRounds"]))

    def test_incomplete(self):
        for pairs in [[pair(1)]*4, [pair(float("nan"))]*5, [pair(0)]*5,
                      [dict(pair(1),order=["lean","lean"])]*5]:
            with self.assertRaises(ValueError):
                assess(pairs, self.policy)

    def test_timing_identity(self):
        from unittest.mock import patch
        from compare import run

        report = load(ROOT/"integration/policy.json")
        timing = dict(scope="cold processes, pinned scalar catalog only", checker="c", prover="p",
                      leanThreads=2, policy=report["comparison"], results={})
        with patch.dict("os.environ", LEAN_NUM_THREADS="2"), \
             patch("compare.proof_identity", return_value=dict(checker="c", prover="p")):
            for change in [dict(leanThreads=1), dict(leanThreads=2.0), dict(scope="warm"),
                           dict(checker="other"), dict(prover="other"), dict(policy={})]:
                with patch("compare.load", side_effect=[dict(timing, **change), report]):
                    with self.assertRaisesRegex(ValueError, "stale timing"):
                        run()

    def test_catalog_schedule(self):
        rows = [(dict(role="joint"), [{}])] * 42
        replay = dict(registryQueries=42, kernelProofs=0, proofDigest=digest([]), certificateBytes=300)
        pairs = []
        for _ in range(5):
            p = pair(1)
            p["oracle"].update(calls=42, seconds=0.5, workload=digest(rows), version="5.3.3")
            p["lean"].update(replay, workload=digest(rows), seconds=0.1, replaySeconds=0.1,
                             initSeconds=0.5, kernelSeconds=0.01)
            pairs.append(p)
        group = dict(pairs=pairs, count=42, roles=dict(joint=42), branches=42,
                     summary=compare(pairs,self.policy))

        def check(data):
            check_group("joint", data, rows, self.policy, replay)

        check(group)
        for arm, fields in [("oracle", ["seconds"]),
                            ("lean", ["seconds","initSeconds","replaySeconds","kernelSeconds"])]:
            for field in fields:
                for bad in [None, True, 0, -1, float("nan"), 1.1] + ([0.99] if arm == "lean" else []):
                    invalid = dict(pairs[0][arm], **{field:bad})
                    if bad is None:
                        invalid.pop(field)
                    with self.assertRaisesRegex(ValueError, "phase"):
                        check(dict(group, pairs=[dict(pairs[0], **{arm:invalid}),*pairs[1:]]))
        for key, value in [("count",42.0), ("branches",42.0), ("roles",dict(joint=42.0))]:
            with self.assertRaisesRegex(ValueError, "domain"):
                check(dict(group, **{key:value}))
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
