"""Each mandatory access form of Phase 2.8 in each address space and with each width (width_cases.py).

The production classes run the pairs through `gmir diff` and strict replay, and compare each verdict with byte_model.py, which uses
nothing of the pipeline.
"""
import re
import unittest
from unittest.mock import patch

# This import gives the path of the product modules.
import byte_model
from byte_model import ModelPairs, select
import region_fixtures as fx
import test_stores
import width_cases

CASES = width_cases.build()


LOAD = re.compile(r"(%\w+):_\(i(\d+)\) = G_(SEXT)?LOAD (.*\(load \(s(\d+)\).*)")
WIDER = re.compile(r"(%\w+):_\(i(\d+)\) = G_ANYEXT (%\w+)\(i(\d+)\)")
INREG = re.compile(r"(%\w+):_\((i\d+)\) = G_SEXT_INREG (%\w+), (\d+)")
interpret = byte_model.run


def simple(lines):
    """The function with one value for all high bits without a rule, in the instructions that byte_model.py knows."""
    out = []
    for x in lines:
        if (m := LOAD.fullmatch(x)) and int(m[2]) > int(m[5]):
            n = m[1] + "n"
            out.append(f"{n}:_(i{m[5]}) = G_LOAD {m[4]}")
            source, small, wide, name, signed = n, int(m[5]), int(m[2]), m[1], m[3]
        elif m := WIDER.fullmatch(x):
            source, small, wide, name, signed = m[3], int(m[4]), int(m[2]), m[1], None
        elif m := INREG.fullmatch(x):
            out.append(f"{m[1]}n:_(i{m[4]}) = G_TRUNC {m[3]}({m[2]})")
            source, small, wide, name, signed = m[1] + "n", int(m[4]), m[2][1:], m[1], True
        else:
            out.append(x)
            continue
        if signed:
            out.append(f"{name}:_(i{wide}) = G_SEXT {source}(i{small})")
        else:
            out.append(f"{name}:_(i{wide}) = G_ZEXT {source}(i{small})")
    return out


class Widths(ModelPairs):
    TABLE, SHARDS, MODULE = width_cases, 4, staticmethod(width_cases.module)

    def test_the_verdicts_agree_with_langref(self):
        """One value for the high bits on both sides. For a proof this is a legal choice of the old side for each choice of the new
        side. For a refutation the reader of each free value ignores the high bits, so each choice gives the same difference."""
        # Zero matches both a free extension and the stronger zero-extension target.
        with patch.object(byte_model, "run", lambda x, s: interpret(simple(x), s)):
            super().test_the_verdicts_agree_with_langref()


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
        parts = [set(select(width_cases, (i,))) for i in width_cases.ID]
        self.assertEqual(set().union(*parts), set(CASES))
        self.assertEqual(sum(map(len, parts)), len(CASES))
        classes = (Scalar, AnyExtended, ZeroExtended, SignExtended, Stores, Copies, Moves, Fills)
        self.assertEqual([i for c in classes for i in c.IDS], [*width_cases.ID])


class Verifier(test_stores.Verifier):
    """MachineVerifier of the pin accepts both sides of each pair."""
    TABLE = width_cases


if __name__ == "__main__":
    unittest.main()
