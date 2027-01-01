"""The behavioral contract against stated tables.

The Lean file proves that its table decides the contract. The entries here come from the LLVM value lattice
(llvm/docs/UndefinedBehavior.md at the model pin, lines 21-22 and 432-435): "immediate UB > poison > undef > freeze(poison)
> concrete value", and a value may only move from left to right.
"""
import os
import re
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# The order of `entries` in tests/RegionBehavior.lean: (one event first?, kind). For each source behavior, the target behaviors that
# may replace it, in the same order. A concrete value and a divergence are fixed. Poison may become a value. Immediate UB may
# become each behavior, and it does not undo an event.
ALLOWED = {
    (0, "false"): "10000000",
    (0, "true"): "01000000",
    (0, "poison"): "11100000",
    (0, "ub"): "11111111",
    (0, "diverge"): "00001000",
    (1, "false"): "00000100",
    (1, "ub"): "00000111",
    (1, "diverge"): "00000001"}
# Sets with several results: (source, target, allowed?). Each row excludes a simple mistake in the quantifiers.
SETS = dict(
    # A target does not need an answer to each source behavior.
    source_first=([0, 1, 4], [0, 1], "1"),
    # Each target behavior must be allowed, not only one of them.
    one_target=([0, 1], [0, 1, 4], "0"),
    # A target that diverges counts, not only one that returns.
    returns_only=([0, 1], [0, 1, 4], "0"),
    # Different source behaviors can allow the target behaviors.
    source_choice_first=([0, 1], [0, 1], "1"),
    # The target may have fewer behaviors than the source.
    exchanged=([0, 1, 4], [0, 1], "1"))


def index(entries):
    """The number of a set in the tables of the Lean files. They start with the set that has only the first entry."""
    return sum(1 << i for i in entries) - 1


class Behavior(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "2"))
        run = subprocess.run(["lake", "env", "lean", "tests/RegionBehavior.lean"], cwd=ROOT, env=env,
                             capture_output=True, text=True)
        if run.returncode:
            raise AssertionError(f"lean exited with {run.returncode}\n{run.stdout}\n{run.stderr}")
        cls.output = run.stdout

    def test_the_table_has_the_stated_entries(self):
        rows = re.findall(r"^table ([01]+)$", self.output, re.M)
        self.assertEqual([len(r) for r in rows], [255] * 255)
        for i, (entry, allowed) in enumerate(ALLOWED.items()):
            self.assertEqual("".join(rows[index([i])][index([k])] for k in range(8)), allowed, entry)
        # The number of accepted pairs of sets, so a change of another entry is visible.
        self.assertEqual(sum(r.count("1") for r in rows), 37555)

    def test_wrong_set_relations_give_another_table(self):
        rows = re.findall(r"^table ([01]+)$", self.output, re.M)
        for name, (source, target, allowed) in SETS.items():
            with self.subTest(name):
                self.assertEqual(rows[index(source)][index(target)], allowed)

    def test_axioms(self):
        found = re.findall(r"^'([\w.]+)' depends on axioms: \[(.*?)\]$", self.output, re.M | re.S)
        self.assertGreaterEqual(len(found), 13)
        for name, axioms in found:
            self.assertLessEqual({a.strip() for a in axioms.split(",")}, AXIOMS, name)
        self.assertNotIn("sorry", self.output)


# The order of `entries` in tests/RegionSets.lean: the two outputs, None is poison. For each source result, the target results that
# may replace it: a poison output may become a value, output by output.
JOINT = {
    (0, 0): "1000000",
    (0, 1): "0100000",
    (1, 0): "0010000",
    (1, 1): "0001000",
    (None, None): "1111111",
    (None, 0): "1010010",
    (1, None): "0011001"}


class JointOutputs(unittest.TestCase):
    """Sets of two-output results under `SetRefines ObsRefines`, the relation of `Program.Refines`."""

    @classmethod
    def setUpClass(cls):
        env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "2"))
        run = subprocess.run(["lake", "env", "lean", "tests/RegionSets.lean"], cwd=ROOT, env=env,
                             capture_output=True, text=True)
        if run.returncode:
            raise AssertionError(f"lean exited with {run.returncode}\n{run.stdout}\n{run.stderr}")
        if "sorryAx" in run.stdout:
            raise AssertionError("RegionSets.lean depends on sorryAx")
        cls.rows = re.findall(r"^joint ([01]+)$", run.stdout, re.M)

    def test_the_table_has_the_stated_entries(self):
        self.assertEqual([len(r) for r in self.rows], [127] * 127)
        for i, (entry, allowed) in enumerate(JOINT.items()):
            self.assertEqual("".join(self.rows[index([i])][index([k])] for k in range(7)), allowed, entry)
        self.assertEqual(sum(r.count("1") for r in self.rows), 9489)

    def test_wrong_relations_give_another_table(self):
        # {(0, 0), (1, 1)} and {(0, 1), (1, 0)} have the same values of each output alone, but not the same results.
        equal, crossed, each = index([0, 3]), index([1, 2]), index([0, 1, 2, 3])
        self.assertEqual((self.rows[equal][crossed], self.rows[crossed][equal], self.rows[equal][equal]), ("0", "0", "1"))
        # A source with more results allows the smaller set, and not the other way.
        self.assertEqual((self.rows[each][equal], self.rows[equal][each]), ("1", "0"))


if __name__ == "__main__":
    unittest.main()
