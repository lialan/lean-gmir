"""One proof and one refutation in production for each scalar opcode of the function model (Phase 2.7, 27B01, 27B16).

`Inventory` compares the pairs with the opcode list of test_scalar_forms.py. `Production` runs them through
`gmir diff` and strict replay. The definitions below use unbounded integers and lists of bits, and nothing of the
pipeline.
"""
import itertools
import json
import re
import unittest
from unittest import mock

import bit_cases
import division_cases
import field_cases
import fixed_cases
import flag_cases
import join_cases
import scalar_cases
import shift_cases
import test_fields
import test_flags
import test_multi_result
from region_graph import PAIRS, opcode_table
from test_fields import join, split
from test_fixed_point import Readings
from test_flags import signed
from test_scalar_forms import FAMILIES, OPEN, ABSENT

PREDICATES = dict(eq=int.__eq__, ne=int.__ne__, lt=int.__lt__, gt=int.__gt__, le=int.__le__, ge=int.__ge__)
CHOICE = {"G_IMPLICIT_DEF", "G_FREEZE", "G_ANYEXT"}
# test_multi_result.py has these two only on the new side of a proof (`wide_saddo` and `wide_ssubo`).
SIGNED_CARRY = {"G_SADDE", "G_SSUBE"}
# test_multi_result.py and join_cases.py have these only on the new side of a refutation (`signed_for_unsigned_mul` and
# `assert_sext_itself`).
NEW_SIDE = {"G_UMULO", "G_ASSERT_SEXT"}


def limits(w, sign):
    return (-(1 << w - 1), (1 << w - 1) - 1) if sign else (0, (1 << w) - 1)


def clamp(x, w, sign):
    low, high = limits(w, sign)
    return min(max(x, low), high)


def leading(bits):
    """The number of equal bits at the start of the list, for the value of its first bit."""
    return next((k for k, b in enumerate(bits) if b != bits[0]), len(bits))


def carryless(a, b, w):
    bits = [0] * (2 * w)
    for i, x in enumerate(split(a, w)):
        for j, y in enumerate(split(b, w)):
            bits[i + j] ^= x & y
    return bits


def zeros(bits):
    return next((k for k, b in enumerate(bits) if b), len(bits))


def integers(sign, f):
    """An operation on the operands as integers."""
    return lambda w, args, sizes: f(*(signed(x, v) if sign else x for x, v in zip(args, sizes)), w)


def funnel(w, high, low, amount, left):
    bits, n = split(low, w) + split(high, w), amount % w
    return join(bits[w - n:2 * w - n] if left else bits[n:n + w])


OPERATIONS = {
    "G_ABS": integers(True, lambda a, w: abs(a)),
    "G_ABDS": integers(True, lambda a, b, w: abs(a - b)), "G_ABDU": integers(False, lambda a, b, w: abs(a - b)),
    "G_SMIN": integers(True, lambda a, b, w: min(a, b)), "G_SMAX": integers(True, lambda a, b, w: max(a, b)),
    "G_UMIN": integers(False, lambda a, b, w: min(a, b)), "G_UMAX": integers(False, lambda a, b, w: max(a, b)),
    "G_SAVGFLOOR": integers(True, lambda a, b, w: (a + b) // 2), "G_UAVGFLOOR": integers(False, lambda a, b, w: (a + b) // 2),
    "G_SAVGCEIL": integers(True, lambda a, b, w: -(-(a + b) // 2)), "G_UAVGCEIL": integers(False, lambda a, b, w: -(-(a + b) // 2)),
    "G_SCMP": integers(True, lambda a, b, w: (a > b) - (a < b)), "G_UCMP": integers(False, lambda a, b, w: (a > b) - (a < b)),
    "G_SMULH": integers(True, lambda a, b, w: a * b // 2 ** w), "G_UMULH": integers(False, lambda a, b, w: a * b // 2 ** w),
    "G_SADDSAT": integers(True, lambda a, b, w: clamp(a + b, w, True)), "G_UADDSAT": integers(False, lambda a, b, w: clamp(a + b, w, False)),
    "G_SSUBSAT": integers(True, lambda a, b, w: clamp(a - b, w, True)), "G_USUBSAT": integers(False, lambda a, b, w: clamp(a - b, w, False)),
    # The amount is unsigned and below the width in all pairs here.
    "G_SSHLSAT": lambda w, args, sizes: clamp(signed(args[0], w) * 2 ** args[1], w, True),
    "G_USHLSAT": lambda w, args, sizes: clamp(args[0] * 2 ** args[1], w, False),
    "G_TRUNC_SSAT_S": integers(True, lambda a, w: clamp(a, w, True)), "G_TRUNC_SSAT_U": integers(True, lambda a, w: clamp(a, w, False)),
    "G_TRUNC_USAT_U": integers(False, lambda a, w: clamp(a, w, False)),
    "G_FSHL": lambda w, args, sizes: funnel(w, *args, True), "G_FSHR": lambda w, args, sizes: funnel(w, *args, False),
    "G_ROTL": lambda w, args, sizes: funnel(w, args[0], *args, True), "G_ROTR": lambda w, args, sizes: funnel(w, args[0], *args, False),
    "G_CTPOP": lambda w, args, sizes: sum(split(args[0], sizes[0])),
    "G_CTLZ": lambda w, args, sizes: zeros(split(args[0], sizes[0])[::-1]), "G_CTTZ": lambda w, args, sizes: zeros(split(args[0], sizes[0])),
    "G_CTLZ_ZERO_POISON": lambda w, args, sizes: zeros(split(args[0], sizes[0])[::-1]) if args[0] else None,
    "G_CTTZ_ZERO_POISON": lambda w, args, sizes: zeros(split(args[0], sizes[0])) if args[0] else None,
    # The copies of the sign bit after the sign bit.
    "G_CTLS": lambda w, args, sizes: leading(split(args[0], sizes[0])[::-1]) - 1,
    "G_BITREVERSE": lambda w, args, sizes: join(split(args[0], w)[::-1]),
    "G_BSWAP": lambda w, args, sizes: int.from_bytes(args[0].to_bytes(w // 8, "little"), "big"),
    "G_CLMUL": lambda w, args, sizes: join(carryless(*args, w)[:w]), "G_CLMULH": lambda w, args, sizes: join(carryless(*args, w)[w:]),
    "G_CLMULR": lambda w, args, sizes: join(carryless(*args, w)[w - 1:2 * w - 1])}


def operation(f):
    def value(w, args, sizes, code):
        r = None if None in args else f(w, args, sizes)
        return r if r is None else r % (1 << w)
    return value


def icmp(w, args, sizes, code):
    if None in args:
        return None
    kind = re.search(r"intpred\((\w+)\)", code)[1]
    sign = kind[0] == "s"
    return int(PREDICATES[kind if kind in ("eq", "ne") else kind[1:]](*(signed(x, sizes[0]) if sign else x for x in args)))


def inreg(w, args, sizes, code):
    if args[0] is None:
        return None
    n = int(code.rpartition(", ")[2])
    return signed(args[0] % (1 << n), n) % (1 << w)


test_fields.REFERENCES.update({name: operation(f) for name, f in OPERATIONS.items()}, G_ICMP=icmp, G_SEXT_INREG=inreg)


class Inventory(unittest.TestCase):
    def test_each_supported_opcode_has_a_proof_and_a_refutation(self):
        """The changed operation is in the old side of a PROVED pair and of a REFUTED pair."""
        found = {}
        for cases in (scalar_cases, field_cases, fixed_cases, flag_cases, shift_cases, division_cases):
            for source, target, expected in cases.build().values():
                self.assertNotEqual(source, target)
                # The last XOR is the common end of the two sides.
                for op in re.findall(r"G_[A-Z0-9_]+", " ".join(source)):
                    found.setdefault(expected, set()).add(op)
        # The pairs of the instructions with two results. They count for these instructions only.
        for name, (source, _) in test_multi_result.cases().items():
            expected = flag_cases.PROVED if name in test_multi_result.PROVED else flag_cases.REFUTED
            found[expected] |= PAIRS & set(re.findall(r"G_[A-Z0-9_]+", " ".join(source)))
        # test_bits.py runs these pairs. They count for the two instructions that no other case file has.
        for source, _, expected in bit_cases.build().values():
            found[expected] |= {"G_UNMERGE_VALUES", "G_BITCAST"} & set(re.findall(r"G_[A-Z0-9_]+", " ".join(source)))
        # test_joins.py runs these pairs. They count for the three assertions only.
        for source, _, expected in join_cases.build().values():
            found[expected] |= {"G_ASSERT_ZEXT", "G_ASSERT_SEXT", "G_ASSERT_ALIGN"} & set(re.findall(r"G_[A-Z0-9_]+", " ".join(source)))
        ops = {op for family in FAMILIES.values() for op in family} - ABSENT - OPEN.keys()
        self.assertLessEqual(PAIRS, ops)
        newer = {"G_" + op for op in scalar_cases.NEWER}
        self.assertEqual(ops - found[flag_cases.PROVED], CHOICE - {"G_ANYEXT"} | newer | SIGNED_CARRY)
        self.assertLessEqual(newer, found[flag_cases.VALID])
        self.assertEqual(ops - found[flag_cases.REFUTED], CHOICE | SIGNED_CARRY | NEW_SIDE)
        table = opcode_table()
        self.assertEqual(set(table["operations"]) - set(table["stable"]), newer)
        self.assertEqual({"G_" + re.sub(r"_(i\d+|shift)$", "", n) for n in scalar_cases.PAIRS if not n.startswith("ICMP_")}
                         - ops, set())


class Production(Readings, unittest.TestCase):
    CASES = scalar_cases
    SAMPLES = (*test_flags.SAMPLES, 7, 8, 127, 128, 0x7ffffffe, 0x80000001, 0xffffff80, 0xffffff7f)
    CHOSEN = ("anyext",)

    def test_a_choice_of_the_source_gives_each_result_of_the_target(self):
        """The high bits of G_ANYEXT are free, so one permitted value is sufficient. One fixed value is not."""
        def extend(high):
            return lambda w, args, sizes, code: None if args[0] is None else high % (1 << w - sizes[0]) << sizes[0] | args[0]
        for name in self.CHOSEN:
            source, target, expected = self.cases[name]
            self.assertEqual(expected, flag_cases.PROVED)
            always = True
            for x, y in itertools.product(self.SAMPLES, self.SAMPLES):
                given, good = test_flags.registers((x, y)), []
                for high in (0, (x or 0) >> 16):
                    with mock.patch.dict(test_fields.REFERENCES, G_ANYEXT=extend(high)):
                        good.append(test_flags.allowed(test_fields.run(source, given), test_fields.run(target, given)))
                self.assertTrue(any(good), (name, x, y))
                always = always and good[0]
            self.assertFalse(always, name)

    def test_the_reason_for_a_missing_proof(self):
        for name, (source, target, expected) in self.cases.items():
            if expected == flag_cases.VALID:
                with self.subTest(name):
                    self.assertIn("opcode-not-revision-stable", json.dumps(self.rows[name]))


if __name__ == "__main__":
    unittest.main()
