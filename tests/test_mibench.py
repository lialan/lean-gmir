from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from mibench import SHIFT_FILE, SHIFT_RULE, check_trace, compare, inputs, summarize, schedule, timing
from worker import ROOT, load


class MiBench(unittest.TestCase):
    off = dict(rc=0, seconds=1, user=0.6, metric_user=0.3, insns=7, code_bytes=28, fallback=[])
    on = dict(off, insns=6, code_bytes=24, matched={"r":1}, passed={"r":1})

    def test_inputs(self):
        manifest = load(ROOT/"integration/mibench.json")
        with self.assertRaisesRegex(ValueError, "duplicated"):
            manifest["files"].popitem()
            inputs(ROOT, manifest)

    def test_incomplete(self):
        for key in ("user","metric_user","seconds"):
            for bad in (None,True,-1,float("inf")):
                with self.assertRaises(ValueError):
                    compare(self.off, dict(self.on, **{key:bad}), {"r"})
            with self.assertRaises(ValueError):
                compare({k:v for k,v in self.off.items() if k != key}, self.on, {"r"})
        for change in [dict(rc=-1), dict(fallback=["f"]), dict(seconds=0), dict(seconds=True),
                       dict(seconds=float("inf")), dict(insns=True), dict(code_bytes=1.5),
                       dict(rc=False), dict(passed={"r":True}), dict(matched={"r":1.5}),
                       dict(matched={"r":1,"unknown":1}), dict(passed={"r":2}), dict(passed={"unexpected":1})]:
            with self.assertRaises(ValueError):
                compare(self.off, dict(self.on, **change), {"r"})

    def test_repetitions(self):
        on = dict(self.on, matched={SHIFT_RULE:1}, passed={SHIFT_RULE:1})

        def measurement(i, result):
            return dict(pair=i, file=SHIFT_FILE, runs=dict(off=self.off, historical=on, pilot=result),
                        order=list(schedule({SHIFT_FILE}, 2))[i][2])

        first = measurement(0,on)
        second = measurement(1,on)
        args = {SHIFT_FILE}, 2, {SHIFT_RULE}
        deltas = summarize([first,second], *args)
        self.assertEqual(deltas[SHIFT_FILE]["pilot"], dict(insns=-1, code_bytes=-4))
        for rows in [[first], [first,first], [first,measurement(1,dict(on,passed={}))],
                     [measurement(0,self.off),measurement(1,self.off)], [first,measurement(1,self.on)],
                     [second,first], [dict(first,pair=False),second],
                     [dict(first,order=first["order"][::-1]),second],
                     [dict(first,runs=dict(first["runs"],extra=self.off)),second]]:
            with self.assertRaises(ValueError):
                summarize(rows, *args)
        for change in [dict(insns=7),dict(code_bytes=28),dict(insns=8),dict(code_bytes=29),dict(matched={SHIFT_RULE:1,"r":1})]:
            with self.assertRaises(ValueError):
                summarize([measurement(i,dict(on, **change)) for i in range(2)], *args)

    def test_family_timing(self):
        def measurement(name, off, historical):
            return dict(file=name, runs=dict(off=dict(seconds=off), pilot=dict(seconds=off-1),
                                             historical=dict(seconds=historical)))

        rows = [measurement("validation/a/x",2,4), measurement("validation/a/y",7,11),
                measurement("validation/b/x",5,4), measurement("heldout/c/x",3,3)]
        report = timing(rows)
        self.assertEqual(report["validation"]["historical"],
                         dict(families={"a":3,"b":-1}, mean=1, observedRange=[-1,3]))
        self.assertEqual(report["validation"]["pilot"]["observedRange"], [-1,-1])
        self.assertEqual(report["heldout"]["historical"]["mean"], 0)
        self.assertEqual(timing(rows[::-1]), report)
        for row in rows:
            for arm, run in row["runs"].items():
                run.update(user=1 if arm == "pilot" else 2, metric_user=0.5)
        assembly = timing(rows, "user")
        objects = timing(rows, "metric_user")
        self.assertEqual(assembly["validation"]["pilot"]["mean"], -1)
        self.assertEqual(objects["validation"]["pilot"]["mean"], 0)

    def test_pass_trace(self):
        tag = " GISynthAArch64Combiner (gisynth-aarch64-combiner) ***:\n"
        body = "# Machine code for function f: IsSSA\n  RET\n# End machine code for function f.\n\n"
        log = "gisel-synth: matched: r\n"
        trace = "# *** IR Dump Before" + tag + body + log + "# *** IR Dump After" + tag + body
        self.assertEqual(check_trace(trace*2, log*2, False), 2)
        for bad in [trace[:-1], trace.replace("RET", "G_ADD", 1), trace+log, log, trace.replace(log,"")]:
            with self.assertRaises(ValueError):
                check_trace(bad, log, False)
        with self.assertRaises(ValueError):
            check_trace(trace, log, True)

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
