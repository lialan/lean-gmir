"""The matrix of 29D01: four operations, two formats, and 2, 3 and 4 lanes, each with a correct and a wrong pair.

`Matrix` tests that no combination and no class of values is missing. `Import` compares the executor of the product with
tests/float_text_model.py. `Production` and `Replay` use `gmir diff` and strict replay for the pairs without a choice. `Lean`
checks tests/RegionFloatMatrix.lean, which has the pairs with a choice (WAITS FOR 2.6 C2).
"""
import unittest

import float_matrix_cases as cases
import float_text_model
import float_pairs
from region_choice import refines
from explicit_semantics import behaviors
from region_float import Env
from test_float_vectors import entry, program, wrong_lanes
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


class Matrix(float_pairs.Model, unittest.TestCase):
    """The complete list of cases, and each expected result by the independent model."""
    CASES = cases

    @staticmethod
    def state(name, old):
        op, _, n, *_ = cases.MATRIX[name]
        ty = cases.source(name)
        given = cases.packed(ty, n, cases.witness(name))
        if op == "compare_select":
            given |= cases.packed(ty, n, [0] * n, 4)
        return (given,)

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
            e, f = float_text_model.FIELDS[ty]
            self.assertEqual({n for n, x in row.items() if float_text_model.special(ty, x) == "nan"}, {"quiet NaN", "signaling NaN"})
            self.assertEqual([row[n] >> f - 1 & 1 for n in ("quiet NaN", "signaling NaN")], [1, 0])
            self.assertEqual((row["negative zero"], row["smallest"]), (1 << e + f, 1))
            self.assertEqual(row["largest"], ((1 << e) - 1 << f) - 1)
            self.assertEqual(float_text_model.number(ty, row["normal"]), 1.0)

    def test_the_wrong_lane(self):
        """In a wrong pair with a choice, the last lane differs and the others agree. This is the input of the theorem."""
        for name, (old, new, want) in cases.CHOICES.items():
            if not want:
                op, _, n, *_ = cases.MATRIX[name]
                x = cases.packed(cases.source(name), n, cases.witness(name))
                self.assertEqual([k for k, _, _ in wrong_lanes(old, new, x)], [n - 1], name)


class Import(unittest.TestCase):
    def test_the_executor_agrees_with_the_model(self):
        for name, (old, new, _) in cases.CASES.items():
            sides = [program(x).at(Env()) for x in (old, new)]
            x, = Matrix.state(name, old)
            with self.subTest(name=name, x=x):
                found = refines(*(behaviors(p, entry(old, x), limit=2000000) for p in sides))
                self.assertEqual(found, float_text_model.refines(old, new, x))


class Production(float_pairs.Pairs, unittest.TestCase):
    CASES = cases

    def test_verdicts_0(self):
        self.share(0, 2)

    def test_verdicts_1(self):
        self.share(1, 2)

    def test_no_verdict_for_a_choice(self):
        self.undecided(cases.same("f16", 2))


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

    @staticmethod
    def programs(old, new):
        return program(old), program(new)


if __name__ == "__main__":
    unittest.main()
