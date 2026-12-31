"""Division and remainder in the function theorem (I04): acceptance cases B15 to B20.

`Meaning` checks the theorems of tests/RegionDivisions.lean. `Production` runs the pairs of
division_cases.py through `gmir diff` and strict replay.
"""
import re
import unittest

import division_cases
import legal_pairs
import region_fixtures as fx
import test_flags

SOURCE = (fx.ROOT / "tests/RegionDivisions.lean").read_text()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionDivisions.lean, and its theorems use the standard axioms only."""
        self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", SOURCE.replace("#print axioms", "")))
        output = "\n".join(self.lean(SOURCE.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", SOURCE, re.M)
        self.assertGreater(len(named), 20)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)


@fx.real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = division_cases
    SHARDS = 14

    def test_the_verdicts_agree_with_langref(self):
        for name, (source, target, expected) in self.cases.items():
            if expected == test_flags.flag_cases.OPEN:
                continue
            with self.subTest(name):
                entry = test_flags.registers((None, None))
                if expected == "REFUTED":
                    entry.update(self.rows[name]["function"]["inputs"])
                else:
                    # A negative dividend and positive divisor with a nonzero remainder.
                    entry.update(test_flags.registers((2**32 - 7, 3)))
                self.assertEqual(test_flags.allowed(test_flags.run(source, entry), test_flags.run(target, entry)),
                                 expected != "REFUTED")

    def inputs(self, name):
        given = super().inputs(name)
        return [test_flags.signed(given[x], 32) if x in given else None for x in ("$vgpr0", "$vgpr1")]

    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    def test_the_counterexamples_are_at_the_limit(self):
        """B16 and B20: the input of the theorem traps in the target, or it shows the rounding."""
        for op in division_cases.OPS:
            x, y = self.inputs(f"{op.lower()}_unused_register")
            with self.subTest(op):
                self.assertTrue(y in (None, 0) or op[0] == "S" and y == -1 and x in (None, division_cases.MIN))
        for name in ("sdiv_unused_minus_one", "srem_unused_minus_one", "srem_minus_one_back"):
            # Poison may also trigger the trap. Check the signed overflow independently.
            self.assertIn(self.inputs(name)[0], (None, division_cases.MIN))
            old, new, _ = self.cases[name]
            overflow = test_flags.registers((1 << 31, 0))
            self.assertNotEqual(test_flags.run(old, overflow), test_flags.TRAP)
            self.assertEqual(test_flags.run(new, overflow), test_flags.TRAP)
        for name, divisor in (("sdiv_4_is_no_shift", 4), ("srem_4_is_no_mask", 4), ("srem_3_is_no_modulo", 3)):
            x, _ = self.inputs(name)
            with self.subTest(name):
                self.assertTrue(x < 0 and x % divisor)
        x, y = self.inputs("sdiv_exact_add")
        self.assertTrue(abs(x) % abs(y))

if __name__ == "__main__":
    unittest.main()
