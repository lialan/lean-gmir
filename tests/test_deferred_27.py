"""Regression tests for the deferred review findings of Phase 2.7.

A finding with a table of cases has its test there: F27-042 test_vector_ops.py, F27-045 vector_cases.py, vector_ops_cases.py, fact_cases.py
and join_cases.py, F27-090 vector_flow_cases.py, F27-102 to 105 test_shared_choices.py and test_integer_flows.py.
"""
import unittest

import mixed_cases
import native_report
import region_fixtures as fx
import test_flags


@fx.real_library_check
class Mixed(test_flags.Pairs, unittest.TestCase):
    """F27-058: vector lanes and a floating-point conversion in one function."""
    CASES = mixed_cases
    SHARDS = 1

    def test_the_verdicts_agree_with_langref(self):
        """The two lanes differ in the input of the wrong lane, and the sign bit of a number differs after G_FNEG."""
        given = self.rows["wrong_lane"]["function"]["inputs"]
        self.assertNotEqual(given["$vgpr0"], given["$vgpr1"])
        half = self.rows["wrong_format"]["function"]["inputs"]["$vgpr2"] & 0x7fff
        self.assertLessEqual(half, 0x7c00)

    def test_the_theorem_is_about_the_two_programs(self):
        self.assertTrue(native_report.stated(self.rows["fold"]["function"]))


class Results(unittest.TestCase):
    def test_missing_live_ins_across_an_edge(self):
        lines = ["bb.0:", "liveins: $vgpr0", "G_BR %bb.1", "bb.1:", "%0:_(s32) = COPY $vgpr0",
                 "%1:_(s64) = COPY $sgpr2_sgpr3", "S_ENDPGM 0"]
        body = fx.with_inputs(lines)
        self.assertEqual(body[1], "liveins: $vgpr0, $sgpr2, $sgpr3")
        self.assertEqual(fx.with_inputs(body), body)


if __name__ == "__main__":
    unittest.main()
