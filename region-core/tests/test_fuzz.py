"""Fixed regressions for changed operations, writes, control flow and result order."""
import unittest

from support import RegionError, flow, observe, verdict


class Soundness(unittest.TestCase):
    def compare(self, old, new, inputs, before, after):
        left, right = flow.graph(old, "old"), flow.graph(new, "new")
        self.assertEqual(observe(left, inputs), before)
        self.assertEqual(observe(right, inputs), after)
        done = verdict(left, right)
        if before == after:
            self.assertEqual((done.status, done.bad), ("complete", []))
        else:
            self.assertTrue(done.bad or done.gaps or done.status != "complete")

    def test_complete_means_equal(self):
        old = "P:\n  a = and $X, 255\n  b = and a, 15\n  ret b\n"
        new = "P:\n  b = and $X, 15\n  ret b\n"
        self.compare(old, new, {"$X": 0x123}, [3], [3])
        self.compare(old, new.replace("and", "xor"), {"$X": 0x123}, [3], [0x12c])

    def test_guard_preserves_inactive_lanes(self):
        text = "P:\n  $A := 7 if $M lanes 3\n  ret $A\n"
        given = {"$A": [1, 2, 3, 4], "$M": 1}
        self.compare(text, text.replace(" if $M", ""), given, [[7, 2, 3, 4]], [[7, 7, 3, 4]])
        self.compare(text, text.replace("lanes 3", "lanes 3 else zero"), given, [[7, 2, 3, 4]], [[7, 0, 3, 4]])

    def test_shared_successor_reads_its_phi(self):
        text = "P:\n  c:i1 = eq $N, 0\n  ? c J J\nJ:\n  v = phi P:$M\n  ret v\n"
        self.compare(text, text.replace("P:$M", "P:$N"), {"$M": 3, "$N": 0}, [3], [0])

    def test_observation_order(self):
        with self.assertRaisesRegex(RegionError, "observations use different places"):
            verdict(flow.graph("P:\n  ret $A, $B\n", "old"), flow.graph("P:\n  ret $B, $A\n", "new"))


if __name__ == "__main__":
    unittest.main()
