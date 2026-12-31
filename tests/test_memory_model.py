"""One pair of each kind of memory claim through the product (28D08 and 28D13)."""
import types
import unittest

import bulk_cases
import memory_cases
import region_fixtures as fx
import store_cases
import summary_cases
from flag_cases import PROVED, REFUTED
from test_memory import TablePairs

# Name: the table that has the pair.
PAIRS = {"forward_apart": memory_cases, "frame_forward": memory_cases, "branch_used": memory_cases, "adjacent_byte": memory_cases,
         "order_apart": store_cases, "copy_two": bulk_cases, "copy_first_byte": bulk_cases, "region_keeps": summary_cases}


def build():
    return {n: t.build()[n] for n, t in PAIRS.items()}


@fx.real_library_check
class Model(TablePairs, unittest.TestCase):
    TABLE, IDS = types.SimpleNamespace(build=build, ID={"28D13": tuple(PAIRS)}), ("28D13",)

    def test_the_table(self):
        self.assertEqual({x[2] for x in build().values()}, {PROVED, REFUTED})


if __name__ == "__main__":
    unittest.main()
