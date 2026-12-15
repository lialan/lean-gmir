from copy import deepcopy
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))


class EvaluationTiming(unittest.TestCase):
    def test_recheck(self):
        from eval_timing import measure
        job = dict(samples=[[]])
        arms = dict(direct=lambda: (11,["00"]), ipc=lambda: (17,["00"]))

        def run(saved=None):
            return measure("G_ABS", job, arms, random.Random(17), 5, saved)

        original = run()
        self.assertEqual(run(original), original)
        for field, value in [("job","other"), ("ipcBytes",1), ("summary",{}),
                             ("pairs",original["pairs"][:-1])]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                run(dict(original, **{field:value}))
        for field, value in [("order",["direct"]*2), ("outputs","other"),
                             ("nanoseconds",dict(direct=0,ipc=17)),
                             ("nanoseconds",dict(direct=True,ipc=17))]:
            altered = deepcopy(original)
            altered["pairs"][-1][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                run(altered)
        arms["ipc"] = lambda: (15,["poison"])
        with self.assertRaisesRegex(ValueError, "disagreement"):
            run(original)
