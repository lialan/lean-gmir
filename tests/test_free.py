"""Values that the source leaves free, known overlaps, and the remaining lengths and spaces of copies (Phase 2.8 D).

The production classes run the pairs of free_cases.py through `gmir diff` and strict replay.
"""
import re
import unittest
from unittest.mock import patch

import bulk_cases
import free_cases
import region_fixtures as fx
import test_loads
import test_stores
from flag_cases import PROVED, REFUTED
from test_memory import chosen, TablePairs

CASES = free_cases.build()


@fx.real_library_check
class Values(test_loads.LoadPairs, unittest.TestCase):
    """28B07, 28B08 and 28C04: high bits without a rule, constant memory, and poison values of the source."""
    IDS = tuple(free_cases.VALUES)

    @classmethod
    def setUpClass(cls):
        with patch.object(test_loads, "select", lambda *ids: chosen(free_cases, ids)):
            super().setUpClass()

    # Correct only because of a rule of the contract: a byte that space 4 can read is not writable through the spaces 0 and 1.
    CONSTANT = ("constant_forward", "constant_moved")

    def test_the_report_names_the_space_of_constant_memory(self):
        """The rule of the contract is about a pair that reads space 4 and writes space 1."""
        for name in self.known(*self.CONSTANT, "constant_other", "choice_masked"):
            row = self.rows[name]
            self.assertIn(row["status"], (PROVED, REFUTED), name)
            self.assertEqual(row["memory"]["spaces"], [1, 4] if name in self.CONSTANT else [1], name)

    def test_no_verdict_depends_on_a_poison_or_fresh_byte(self):
        for name in ("part_of_wide", "fresh_wide"):
            self.unsupported(name, self.rows[name])


@fx.real_library_check
class Copies(TablePairs, unittest.TestCase):
    """28D01, 28D02 and 28D04: the lengths 1 and 16, the other spaces, known overlaps and a source from a join."""
    TABLE, IDS = free_cases, tuple(free_cases.COPIES)

    def test_a_poison_lane_before_the_join_has_no_verdict(self):
        self.reasons(dict(join_copy_unsure="partly-undefined-copy", join_copy_unsure_other="partly-undefined-copy"))


class Table(unittest.TestCase):

    def test_each_pair_belongs_to_an_acceptance_id(self):
        self.assertEqual(set(chosen(free_cases, free_cases.ID)), set(CASES))
        for i in free_cases.ID:
            self.assertLessEqual({PROVED, REFUTED}, {x[2] for x in chosen(free_cases, (i,)).values()}, i)

    def test_each_operation_has_each_frozen_length(self):
        """The lengths 0, 1, 4, 8 and 16."""
        found = {}
        for old, new, want in (*CASES.values(), *bulk_cases.build().values()):
            if want in (PROVED, REFUTED):
                lengths = {m[1]: int(m[2]) for x in old for m in [re.search(r"(%\d+):_\(i(?:32|64)\) = G_CONSTANT i(?:32|64) (\d+)$", x)] if m}
                for m in (re.search(r"(G_MEM(?:CPY|MOVE|SET)) .*?(%\d+)\(i\d+\), 0 ::", x) for x in old):
                    if m and m[2] in lengths:
                        found.setdefault(m[1], {}).setdefault(lengths[m[2]], set()).add(want)
        for op in ("G_MEMCPY", "G_MEMMOVE", "G_MEMSET"):
            self.assertLessEqual({0, 1, 4, 8, 16}, found[op].keys(), op)
            for n in (1, 4, 8, 16):
                self.assertEqual(found[op][n], {PROVED, REFUTED}, (op, n))


class Verifier(test_stores.Verifier):
    """MachineVerifier of the pin accepts both sides of each pair."""
    TABLE = free_cases


if __name__ == "__main__":
    unittest.main()
