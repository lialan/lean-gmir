"""The matrix of 29D01: four operations, two formats, and 2, 3 and 4 lanes, each with a correct and a wrong pair.

`Matrix` tests that no combination and no class of values is missing. `Production` and `Replay` use `gmir diff` and strict
replay for every pair. `Lean` checks tests/RegionFloatMatrix.lean, which has the pairs with a choice.
"""
import unittest

import float_matrix_cases as cases
import float_pairs
from float_cases import FRACTION, INFINITY, WIDTH
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


class Matrix(unittest.TestCase):
    """The complete list of cases."""

    def test_each_combination_is_there(self):
        forms = {(op, ty, n, want) for op, ty, n, _, _, want in cases.MATRIX.values()}
        self.assertEqual(len(forms), 48)
        for op, ty, n, want in forms:
            self.assertIn(op, ("add", "mul", "compare_select", "convert"))
            self.assertIn(ty, ("f16", "f32"))
            self.assertIn(n, (2, 3, 4))
            self.assertIs(type(want), bool)
        self.assertEqual(len(cases.MATRIX), 48)
        self.assertEqual({**cases.BITS, **cases.CHOICES}, cases.CASES)
        for name, (op, ty, n, old, _, _) in cases.MATRIX.items():
            text = "\n".join(old)
            key = {"add": "G_FADD", "mul": "G_FMUL", "compare_select": "G_SELECT", "convert": "G_FPEXT" if ty == "f32" else "G_FPTRUNC"}
            self.assertIn(f"_(<{n} x {ty}>) = {key[op]} ", text, name)
            self.assertEqual("G_FCMP" in text, op == "compare_select", name)

    def test_each_class_of_values_in_each_lane(self):
        """Packing preserves every bit in its lane, including the signaling bit and zero sign."""
        for ty, classes in cases.VALUES.items():
            for n in cases.LANES:
                _, shape = cases.place(ty, n, 0)
                width = 32 if "i32" in shape or ty == "f32" else 16
                for name, x in classes.items():
                    with self.subTest(name, lanes=n, ty=ty):
                        word, = cases.packed(ty, n, [x] * n).values()
                        self.assertEqual(word, x * ((1 << (width * n)) - 1) // ((1 << width) - 1))

    def test_the_values_have_their_class(self):
        for ty, row in cases.VALUES.items():
            sign, quiet = 1 << WIDTH[ty] - 1, 1 << FRACTION[ty] - 1
            self.assertEqual({n for n, x in row.items() if x & ~sign > INFINITY[ty]}, {"quiet NaN", "signaling NaN"})
            self.assertEqual([bool(row[n] & quiet) for n in ("quiet NaN", "signaling NaN")], [True, False])
            self.assertEqual((row["negative zero"], row["smallest"], row["largest"]), (sign, 1, INFINITY[ty] - 1))


class Production(float_pairs.Pairs, unittest.TestCase):
    CASES = cases

    def test_machine_verifier(self):
        self.legal()


# Strict replay of each pair that `Production` decides. `Ledger` in tests/test_float_vectors.py tests that none is missing.
@real_library_check
class Replay0(float_pairs.Pairs, unittest.TestCase):
    CASES, PART = cases, (0, 2)

    def test_strict_replay(self):
        self.replayed(*self.PART)


@real_library_check
class Replay1(float_pairs.Pairs, unittest.TestCase):
    CASES, PART = cases, (1, 2)

    def test_strict_replay(self):
        self.replayed(*self.PART)


class Lean(float_pairs.Theorems, unittest.TestCase):
    FILE, SPACE, CASES = "tests/RegionFloatMatrix.lean", "RegionFloatMatrixTest", cases


if __name__ == "__main__":
    unittest.main()
