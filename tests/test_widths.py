"""Each mandatory access form of Phase 2.8 in each address space and with each width (width_cases.py).

The production classes run the pairs through `gmir diff` and strict replay.
"""
import unittest

import region_fixtures as fx
import test_stores
import width_cases
from test_memory import chosen, TablePairs

CASES = width_cases.build()


class Widths(TablePairs):
    TABLE, SHARDS, MODULE = width_cases, 4, staticmethod(width_cases.module)


@fx.real_library_check
class Scalar(Widths, unittest.TestCase):
    """load-scalar and load-vector-16."""
    IDS = ("loads.scalar",)


@fx.real_library_check
class AnyExtended(Widths, unittest.TestCase):
    """load-anyext, load-anyext-s16 and load-anyext-s64."""
    IDS = ("loads.any",)


@fx.real_library_check
class ZeroExtended(Widths, unittest.TestCase):
    """extload-s16, extload-s32 and extload-s64 with G_ZEXTLOAD."""
    IDS = ("loads.zero",)


@fx.real_library_check
class SignExtended(Widths, unittest.TestCase):
    """The same rows with G_SEXTLOAD."""
    IDS = ("loads.sign",)


@fx.real_library_check
class Stores(Widths, unittest.TestCase):
    """store-scalar, store-trunc, store-trunc-s16, store-trunc-s64 and store-vector-16."""
    IDS = ("stores",)

    def test_the_private_memory_of_a_kernel_ends_with_it(self):
        """The two sides differ only in the final private memory. For an ordinary function the same pair has a counterexample."""
        names = [n for n in self.rows if n + width_cases.FUNCTION in self.rows]
        self.assertEqual(len(names), 4)
        for name in names:
            with self.subTest(name):
                self.assertEqual(self.rows[name]["status"], "UNKNOWN")
                self.assertIn("the final private memory of a kernel or a shader is not an observation", self.rows[name]["reason"])


@fx.real_library_check
class Copies(Widths, unittest.TestCase):
    """bulk-copy."""
    IDS = ("copies",)


@fx.real_library_check
class Moves(Widths, unittest.TestCase):
    """bulk-move."""
    IDS = ("moves",)


@fx.real_library_check
class Fills(Widths, unittest.TestCase):
    """bulk-set."""
    IDS = ("fills",)


class Table(unittest.TestCase):
    def test_each_pair_is_in_one_class(self):
        parts = [set(chosen(width_cases, (i,))) for i in width_cases.ID]
        self.assertEqual(set().union(*parts), set(CASES))
        self.assertEqual(sum(map(len, parts)), len(CASES))
        classes = (Scalar, AnyExtended, ZeroExtended, SignExtended, Stores, Copies, Moves, Fills)
        self.assertEqual([i for c in classes for i in c.IDS], [*width_cases.ID])


class Verifier(test_stores.Verifier):
    """MachineVerifier of the pin accepts both sides of each pair."""
    TABLE = width_cases


if __name__ == "__main__":
    unittest.main()
