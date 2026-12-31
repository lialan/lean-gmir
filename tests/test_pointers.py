"""Addresses and pointer conversions in the function theorem (28A01, 28A02, 28A05 to 28A08).

`Production` runs the pairs of pointer_cases.py through `gmir diff` and strict replay, and compares each
verdict with `run`, an interpreter of the MIR text that uses nothing of the pipeline.
"""
import re
import unittest

import pointer_cases
import region_fixtures as fx
import store_cases
import test_flags
from flag_cases import OPEN, PROVED, REFUTED

WIDE = "$vgpr0_vgpr1"
LAYOUT = ("e-m:e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-"
          "p9:192:256:256:32-i64:64-n32:64-S32-A5-G1-ni:7:8:9")


def width(ty):
    return int(ty[1:]) if ty[0] == "i" else {0: 64, 1: 64, 3: 32, 4: 64, 5: 32}[int(ty[1:])]


def run(lines, address):
    """The address bits that the function returns. None is poison. `address` is a pair if an offset is a second input."""
    regs = {}
    for line in lines:
        if line.startswith("$"):
            return regs[re.search(r"%\d+", line)[0]]
        name, ty, code = re.fullmatch(r"(%\d+):_\((\w+)\) = (.*)", line).groups()
        size, args = 1 << width(ty), [regs[x] for x in re.findall(r"%\d+", code)]
        op = re.search(r"COPY|G_[A-Z_]+", code)[0]
        if op == "COPY":
            regs[name] = (address if type(address) is int else address[code.split()[-1] in pointer_cases.OFFSET.values()]) % size
        elif op == "G_CONSTANT":
            regs[name] = int(code.split()[-1]) % size
        elif None in args:
            regs[name] = None
        elif op == "G_PTR_ADD":
            total = sum(args)
            # `nusw` reads the offset as a signed number.
            signed = args[0] + args[1] - size * (args[1] >= size // 2)
            bad = "nuw " in code and total >= size or "nusw " in code and not 0 <= signed < size
            regs[name] = None if bad else total % size
        elif op == "G_PTRMASK":
            regs[name] = args[0] & args[1]
        else:
            assert op in ("G_PTRTOINT", "G_INTTOPTR", "G_ADDRSPACE_CAST", "G_TRUNC", "G_ZEXT"), op
            regs[name] = args[0] % size
    raise AssertionError("no output")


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

    def test_the_verdicts_agree_with_langref(self):
        for name, (source, target, expected) in self.cases.items():
            if expected == OPEN:
                continue
            wide = WIDE in source[0]
            top = 1 << (64 if wide else 32)
            second = next((x for x in pointer_cases.OFFSET.values() if f"COPY {x}" in "\n".join(source)), None)

            def differs(x):
                a, b = run(source, x), run(target, x)
                return a is not None and a != b
            with self.subTest(name):
                if expected == PROVED:
                    # Carry through the last address into zero.
                    self.assertFalse(differs((top - 1, 1) if second else top - 1))
                if expected == REFUTED:
                    given = self.rows[name]["function"]["inputs"]
                    first = given[WIDE if wide else "$vgpr0"]
                    self.assertTrue(differs((first, given[second]) if second else first), given)

    def test_an_open_pair_names_its_gap(self):
        """The reason is the missing rule, not a missing opcode."""
        for name, (_, _, expected) in self.cases.items():
            if expected == OPEN:
                with self.subTest(name):
                    self.unsupported(name, self.rows[name])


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
