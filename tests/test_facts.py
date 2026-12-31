"""Contextual facts in the function theorem (A01): acceptance cases 27A01 to 27A10.

Run one class alone, for example `python3 -B -S -m unittest test_facts.Meaning`: only `Production` runs `gmir`.

`Expectations` compares the expectations of fact_cases.py with the MIR interpreter of test_control.py. The
reference interpreter checks each model independently. `Meaning` makes Lean check tests/RegionFacts.lean. `Production` runs the
pairs through `gmir diff` and strict replay.
"""
import re
import unittest

import fact_cases
import legal_mir
import region_fixtures as fx
import test_flags
from flag_cases import PROVED, REFUTED
from test_control import AXIOMS, run
from test_flags import TRAP, allowed, registers


def lower(lines):
    """G_SEXT_INREG as two shifts, from its definition in GenericOpcode.rst."""
    out = []
    for line in lines:
        m = re.fullmatch(r"(%\d+):_\(i32\) = G_SEXT_INREG (%\d+), (\d+)", line)
        if m:
            k = 32 - int(m[3])
            out += [f"%9000:_(i32) = G_CONSTANT i32 {k}", f"%9001:_(i32) = G_SHL {m[2]}, %9000(i32)",
                    f"{m[1]}:_(i32) = G_ASHR %9001, %9000(i32)"]
        else:
            assert "G_SEXT_INREG" not in line, line
            out.append(line)
    return out


class Expectations(unittest.TestCase):
    def test_byte_increment_guard_excludes_wrap(self):
        source, target, _ = fact_cases.build()["nuw_below_255"]
        for lines in (source, target):
            self.assertEqual(run(lines, registers((254, 7)))[1], (("$vgpr0", 32, 255),))
            self.assertEqual(run(lines, registers((255, 7)))[1], (("$vgpr0", 32, 7),))

    def test_proved_pairs_preserve_a_defined_observation(self):
        # Two distinct nonzero operands, with a legal shift count.
        given = registers((42, 7))
        for name, (source, target, expected) in fact_cases.build().items():
            if expected == PROVED:
                with self.subTest(name):
                    result = run(lower(source), given)
                    self.assertNotEqual(result, TRAP)
                    self.assertIsInstance(result[1][0][2], int)
                    self.assertEqual(run(lower(target), given), result)

    def test_the_named_witnesses(self):
        """The inputs that the assignment names."""
        cases = fact_cases.build()
        for name, point in dict(zext_and_127=(128, 0), free_and_255=(256, 0), zext_then_sext=(128, 0), free_sext=(128, 0),
                                extend_slt_0=(128, 0), wrap_245_255=(245, 0), nuw_other_edge=(255, 0), three=(5, 0),
                                early_division=(0, 1), shift_up_to_32=(1, 32), power_or_zero_back=(5, 0),
                                two_facts_edge_only=(16, 0), two_facts_mask_only=(15, 0)).items():
            source, target, expected = cases[name]
            with self.subTest(name):
                self.assertEqual(expected, REFUTED)
                self.assertFalse(allowed(*(run(lower(x), registers(point)) for x in (source, target))))
        # 27A07: the target has the undefined behavior and the source returns 7.
        source, target, _ = cases["early_division"]
        self.assertEqual(run(source, registers((0, 1))), ("S_ENDPGM 0", (("$vgpr0", 32, 7),)))
        self.assertEqual(run(target, registers((0, 1))), TRAP)


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionFacts.lean, and its theorems use the standard axioms only."""
        source = (fx.ROOT / "tests/RegionFacts.lean").read_text()
        output = "\n".join(self.lean(source.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", source, re.M)
        self.assertEqual(len(named), 21)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)


@fx.real_library_check
class Production(test_flags.Pairs, unittest.TestCase):
    CASES = fact_cases
    MODULE = staticmethod(legal_mir.module)
    # Each shard is two processes, and each process rechecks the library in the kernel once.
    SHARDS = 4
    UNDECIDED = (*test_flags.Pairs.UNDECIDED, "REGIONS_REFUTED")

    def test_the_verdicts_agree_with_langref(self):
        """The input of each refutation is a counterexample in the interpreter too."""
        for name, (source, target, expected) in self.cases.items():
            if expected == REFUTED:
                with self.subTest(name):
                    given = registers((None, None)) | self.rows[name]["function"]["inputs"]
                    self.assertFalse(allowed(run(lower(source), given), run(lower(target), given)), given)

if __name__ == "__main__":
    unittest.main()
