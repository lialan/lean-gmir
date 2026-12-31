"""Addresses and pointer conversions in the function theorem (28A01, 28A02, 28A05 to 28A08).

`Production` runs the pairs of pointer_cases.py through `gmir diff` and strict replay.
"""
import re
import unittest

import pointer_cases
import region_fixtures as fx
import store_cases
import test_flags
from flag_cases import OPEN
LAYOUT = ("e-m:e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-"
          "p9:192:256:256:32-i64:64-n32:64-S32-A5-G1-ni:7:8:9")


class Group:
    """The pairs whose name matches. Each group has its own class, so the groups can run side by side."""

    def __init__(self, pattern):
        self.pattern = pattern

    def build(self):
        return {k: v for k, v in pointer_cases.build().items() if re.fullmatch(self.pattern, k)}


@fx.real_library_check
class Production(test_flags.Pairs):
    MODULE = staticmethod(store_cases.module)
    # Each shard rechecks the complete library two times. Separate classes run at the same time instead.
    SHARDS = 1

    def test_an_open_pair_names_its_gap(self):
        """The reason is the missing rule, not a missing opcode."""
        for name, (_, _, expected) in self.cases.items():
            if expected == OPEN:
                with self.subTest(name):
                    self.unsupported(name, self.rows[name])

    def test_an_added_object_condition_is_the_reason(self):
        """The new side adds `inbounds`. A pair that has it on both sides has another reason."""
        for name in self.cases:
            if re.fullmatch("((nuw_)?inbounds_add|nusw_not_inbounds)_p.", name):
                with self.subTest(name):
                    self.assertEqual(self.rows[name]["reason"], "G_PTR_ADD: the new side adds inbounds, and the model has no object bounds")
            elif re.fullmatch("inbounds_other_(base|offset)_p.", name):
                with self.subTest(name):
                    self.assertEqual(self.rows[name]["reason"], "G_PTR_ADD: the new side has inbounds with another base or offset, "
                                     "and the model has no object bounds")


ARITHMETIC = "(?!round_trip|narrow_cast|wide_cast|cast_|sum_|each_|masks?_p).*_p{}(_.*)?"


@fx.real_library_check
class Global(Production, unittest.TestCase):
    CASES = Group(ARITHMETIC.format(1))


@fx.real_library_check
class Private(Production, unittest.TestCase):
    CASES = Group(ARITHMETIC.format(5))


@fx.real_library_check
class Integers(Production, unittest.TestCase):
    CASES = Group("(round_trip|narrow_cast|wide_cast|views|buffer)_.*")
    # The layout of the target, which lists the non-integral spaces.
    MODULE = staticmethod(lambda functions: store_cases.module(functions).replace(fx.LAYOUT, LAYOUT))


@fx.real_library_check
class Each(Production, unittest.TestCase):
    """The addition, its flags and the mask in each supported space."""
    CASES = Group("(sum_p|masks_p|each_).*")


@fx.real_library_check
class Spaces(Production, unittest.TestCase):
    CASES = Group("cast_.*")


class Reader(unittest.TestCase):
    def test_each_pair_is_in_one_group(self):
        names = [n for group in (Global, Private, Integers, Each, Spaces) for n in group.CASES.build()]
        self.assertEqual(sorted(names), sorted(pointer_cases.build()))

if __name__ == "__main__":
    unittest.main()
