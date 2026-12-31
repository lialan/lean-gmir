"""Shifts and their flags in the function theorem (I02): acceptance cases B09 to B14.

`Meaning` compares the Lean evaluator on the rendered text, the untrusted executor and the reference of
test_flags.py, which uses no shift of the host. `Production` runs the pairs of shift_cases.py through
`gmir diff` and strict replay.
"""
import itertools
import re
import unittest

import legal_pairs
import region_fixtures as fx
import region_program
import shift_cases
import test_flags
from region_core.canon import RegionError

# The definitions of tests/RegionShifts.lean.
DEFINITIONS = {"G_SHL+nuw": "shlNUW", "G_SHL+nsw": "shlNSW", "G_SHL+nuw+nsw": "shlBoth",
               "G_LSHR+exact": "lshrExact", "G_ASHR+exact": "ashrExact"}
KEYS = sorted({*DEFINITIONS, *test_flags.SHIFTS})
SOURCE = (fx.ROOT / "tests/RegionShifts.lean").read_text()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# (value, amount) widths: equal, narrower and wider amounts, and an amount type that has no value of `w` or more.
WIDTHS = ((1, 1), (1, 32), (7, 7), (8, 8), (8, 32), (16, 16), (16, 32), (32, 32), (32, 5), (32, 8), (32, 64), (64, 32),
          (64, 64), (96, 32), (96, 96), (128, 7), (128, 32))


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionShifts.lean, and its theorems use the standard axioms only."""
        self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", SOURCE.replace("#print axioms", "")))
        output = "\n".join(self.lean(SOURCE.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", SOURCE, re.M)
        self.assertGreater(len(named), 10)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)

    def test_the_rendered_text_is_the_definition(self):
        body = [SOURCE.replace("import GMIR\n", "", 1)]
        for op in test_flags.SHIFTS:
            flags = region_program.legal_flags(op)
            self.assertEqual({"+".join((op, *some)) for n in range(1, len(flags) + 1)
                              for some in itertools.combinations(flags, n)}, {k for k in DEFINITIONS if k.startswith(op)})
        for key, name in DEFINITIONS.items():
            for w, aw in WIDTHS:
                for amount in (("in", 5, aw), ("lit", aw, format((1 << aw) - 1, f"0{(aw + 3) // 4}x"))):
                    args = [("in", 3, w), amount]
                    given = " ".join(region_program.lean_atom(a) for a in args)
                    text = region_program.lean_expr(("op", key, w, args))
                    body.append(f"example : ({text} : Expr {w}) = RegionShifts.{name} {given} := rfl")
        self.lean("\n".join(body))
        for key in ("G_SHL+exact", "G_LSHR+nuw", "G_LSHR+nsw", "G_ASHR+nuw", "G_ASHR+disjoint"):
            with self.subTest(key), self.assertRaises(RegionError):
                region_program.lean_expr(("op", key, 32, [("in", 0, 32), ("in", 1, 32)]))

    def test_lean_the_executor_and_langref_agree(self):
        self.agree([(key, w, w, aw) for key in KEYS for w in (1, 2, 3, 4) for aw in (1, 2, 3)])

    def test_they_agree_at_the_limits_of_each_width(self):
        self.agree([(key, w, w, aw) for key in KEYS for w, aw in WIDTHS])


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = shift_cases
    SHARDS = 16

    def test_the_counterexamples_are_at_the_limit(self):
        """B09 and B11: the input of the theorem has a large amount, or it breaks the condition of the flag."""
        for op in ("shl", "lshr", "ashr"):
            for name in self.known(f"{op}_masked_amount_back", f"{op}_large_is_zero_back"):
                with self.subTest(name):
                    self.assertGreaterEqual(self.rows[name]["function"]["inputs"]["$vgpr1"], 32)
        for op in ("lshr", "ashr"):
            given = self.inputs(f"{op}_exact_add")
            self.assertLess(given["$vgpr1"], 32)
            self.assertTrue(given["$vgpr0"] % 2 ** given["$vgpr1"])

if __name__ == "__main__":
    unittest.main()
