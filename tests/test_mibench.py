from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from mibench import compare, inputs, summarize, schedule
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
                       dict(seconds=float("inf")), dict(insns=True), dict(code_bytes=1.5),
                       dict(rc=False), dict(passed={"r":True}), dict(matched={"r":1.5}),
                       dict(matched={"r":1,"unknown":1}), dict(passed={"r":2}), dict(passed={"unexpected":1})]:
            with self.assertRaises(ValueError):
                compare(dict(off=self.off, historical=dict(self.on, **change)), {"r"})

    def test_repetitions(self):
        def sample(i, on):
            return dict(pair=i, file="a", runs=dict(off=self.off, historical=on),
                        order=list(schedule({"a"}, 2, 17))[i][2])
        first = sample(0,self.on)
        second = sample(1,self.on)
        args = {"a"}, 2, {"r"}, 17
        deltas, hits = summarize([first,second], *args)
        self.assertEqual(deltas["a"], dict(insns=-1, code_bytes=-4))
        self.assertEqual(hits, {"r":1})
        for rows in [[first], [first,first], [first,sample(1,dict(self.on,passed={}))],
                     [sample(0,self.off),sample(1,self.off)], [first,sample(1,self.off)],
                     [second,first], [dict(first,pair=False),second],
                     [dict(first,order=first["order"][::-1]),second],
                     [first,dict(second,runs=dict(second["runs"],extra=self.off))]]:
            with self.assertRaises(ValueError):
                summarize(rows, *args)

    def test_shift_effect(self):
        from hashlib import sha256
        from mibench import check_shift
        before = ("  %12:_(i64) = nneg G_ZEXT %10:_(i32)\n"
                  "  %16:_(i64) = nuw G_SHL %15:_, %12:_(i64)\n"
                  "  %18:_(i64) = G_AND %16:_, %17:_\n")
        after = ("  %16:_(i64) = G_SHL %15:_, %10:_(i32)\n"
                 "  %18:_(i64) = G_AND %16:_, %17:_\n")
        fingerprint = sha256(before.encode()).hexdigest()
        check_shift(before, after, fingerprint)
        for body in [before, after.replace("%10:", "%11:"), after.replace("%16:_", "%15:_"),
                     after.replace("G_SHL", "nuw G_SHL"), after + "  RET\n"]:
            with self.assertRaises(ValueError):
                check_shift(before, body, fingerprint)
        with self.assertRaises(ValueError):
            check_shift(before + "  RET\n", after + "  RET\n", fingerprint)
