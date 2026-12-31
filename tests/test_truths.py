"""Truth values with more than one bit, `samesign` and `unpredictable` in production (Phase 2.7, 27B08, 27B13 and 27B16).

GenericOpcode.md says that the target decides the content of a boolean register, so a condition or a carry input that is not 0 or
1 has no single meaning at the pin, and such a pair has no verdict.
"""
import unittest

import legal_mir
import legal_pairs
import region_fixtures as fx
import test_flags
import truth_cases


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = truth_cases
    SHARDS = 8


class Verifier(unittest.TestCase):
    """`legal_pairs.Verified` checks the files of each production test. Here are the inputs that this check must reject."""

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_check_finds_each_illegal_form(self):
        body = {"f": truth_cases.build()["select_masked"][0]}
        text = legal_pairs.text(body)
        self.assertIsNone(legal_mir.errors(fx.LLC, text))
        self.assertEqual(legal_pairs.faults(text), [])
        entry = "    liveins: $vgpr0, $vgpr1, $vgpr2\n"
        listed = "liveins:\n  - { reg: '$vgpr0' }\n  - { reg: '$vgpr1' }\n  - { reg: '$vgpr2' }\n"
        self.assertEqual((text.count(entry), text.count(listed)), (1, 1), text)
        for name, changed in dict(no_function_list=text.replace(listed, ""), short_function_list=text.replace("  - { reg: '$vgpr2' }\n", ""),
                                  two_entry_lists=text.replace(entry, entry * 2), no_entry_list=text.replace(entry, ""),
                                  legalized=text.replace("legalized:       false", "legalized:       true"),
                                  the_table=fx.module(body)).items():
            with self.subTest(name):
                self.assertNotEqual(changed, text)
                self.assertEqual(len(legal_pairs.faults(changed)) > 0, True)
        self.assertIn("undefined physical register", legal_mir.errors(fx.LLC, text.replace(entry, "")))


if __name__ == "__main__":
    unittest.main()
