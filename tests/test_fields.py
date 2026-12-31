"""`G_EXTRACT`, `G_INSERT` and the bit fields in the function theorem (Phase 2.7, 27B02 to 27B04).

`Production` runs the pairs of field_cases.py through `gmir diff` and strict replay. test_scalar_domains.py checks the values of
the single operations.
"""
import unittest

import field_cases
import legal_pairs
import test_flags
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check
# Each shard checks the complete library in the kernel two times, so more shards are not faster.
SHARDS = 5


@real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = field_cases
    SHARDS = SHARDS

    def test_an_illegal_constant_range_is_invalid_input(self):
        """27B03: the decoder rejects the region, and the function is UNSUPPORTED with the reason of the region. It is no claim."""
        for key in ("ubfx", "sbfx"):
            for name in ("size_zero", "offset_at_width", "past_the_end", "sum_wraps"):
                for pair in (f"{key}_{name}", f"{key}_{name}_back"):
                    self.unsupported(pair, self.rows[pair])

    def test_a_counterexample_can_need_internal_poison(self):
        """F27-045 under gmir-entry-v2. The poison comes from the addition."""
        for name in self.known(*field_cases.READS_MORE):
            row = self.rows[name]
            self.assertEqual((row["status"], row["function"]["inputs"].keys()), ("REFUTED", {"$vgpr0", "$vgpr1"}), name)
            self.assertEqual(row["function"]["inputs"]["$vgpr0"], 0x7fffffff, name)

if __name__ == "__main__":
    unittest.main()
