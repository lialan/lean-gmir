from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from mibench import compare, inputs, summarize
from worker import ROOT, load


class MiBench(unittest.TestCase):
    off = dict(rc=0, seconds=1, insns=7, code_bytes=28, fallback=[])
    on = dict(off, insns=6, code_bytes=24, matched={"r":1}, passed={"r":1})

    def test_inputs(self):
        manifest = load(ROOT/"integration/mibench.json")
        with self.assertRaisesRegex(ValueError, "duplicated"):
            manifest["files"].popitem()
            inputs(ROOT, manifest)

    def test_incomplete(self):
        for change in [dict(rc=-1), dict(fallback=["f"]), dict(seconds=0), dict(seconds=True),
                       dict(seconds=float("inf")),
                       dict(passed={"r":2}), dict(passed={"unexpected":1})]:
            with self.assertRaises(ValueError):
                compare(dict(off=self.off, historical=dict(self.on, **change)), {"r"})

    def test_repetitions(self):
        def sample(i, on):
            return dict(pair=i, file="a", runs=dict(off=self.off, historical=on))
        first = sample(0,self.on)
        second = sample(1,self.on)
        deltas, hits = summarize([first,second], {"a"}, 2, {"r"})
        self.assertEqual(deltas["a"], dict(insns=-1, code_bytes=-4))
        self.assertEqual(hits, {"r":1})
        for rows in [[first], [first,first], [first,sample(1,dict(self.on,passed={}))],
                     [sample(0,self.off),sample(1,self.off)], [first,sample(1,self.off)]]:
            with self.assertRaises(ValueError):
                summarize(rows, {"a"}, 2, {"r"})
