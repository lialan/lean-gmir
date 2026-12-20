"""The behavioral contract against a reference that does not use its definition.

The Lean file proves that its table decides the contract. The reference here
comes from the LLVM value lattice (llvm/docs/UndefinedBehavior.md at the model
pin, lines 21-22 and 432-435): "immediate UB > poison > undef > freeze(poison)
> concrete value", and a value may only move from left to right. The reference
applies single replacement steps to a source set until nothing changes. A
target refines the source if it is not empty and each entry was reached.
"""
import os
import re
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# The order of `entries` in tests/RegionBehavior.lean: (one event first?, kind).
ENTRIES = [(0, "false"), (0, "true"), (0, "poison"), (0, "ub"), (0, "diverge"),
           (1, "false"), (1, "ub"), (1, "diverge")]


def replacements(entry):
    """The behaviors that may replace one behavior in one step."""
    event, kind = entry
    if kind == "poison":                # poison > undef > concrete value
        return [(event, "false"), (event, "true")]
    if kind == "ub":                    # immediate UB > poison, and any continuation
        steps = [(event, "poison"), (event, "diverge")]
        # UB does not undo an event, but the program may show more events before it.
        return steps + ([(1, "ub")] if event == 0 else [])
    return []                           # a concrete value and a divergence are fixed


def reachable(source):
    seen, todo = set(source), list(source)
    while todo:
        for x in replacements(todo.pop()):
            if x not in seen:
                seen.add(x)
                todo.append(x)
    return seen


def subset(n):
    return {x for i, x in enumerate(ENTRIES) if n >> i & 1}


class Behavior(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "2"))
        run = subprocess.run(["lake", "env", "lean", "tests/RegionBehavior.lean"], cwd=ROOT, env=env,
                             capture_output=True, text=True)
        if run.returncode:
            raise AssertionError(f"lean exited with {run.returncode}\n{run.stdout}\n{run.stderr}")
        cls.output = run.stdout

    def test_table_matches_the_reference(self):
        rows = re.findall(r"^table ([01]+)$", self.output, re.M)
        self.assertEqual([len(r) for r in rows], [255] * 255)
        accepted = 0
        for s, row in enumerate(rows, 1):
            allowed = reachable(subset(s))
            for t, bit in enumerate(row, 1):
                expected = subset(t) <= allowed
                accepted += expected
                self.assertEqual(bit == "1", expected, (sorted(subset(s)), sorted(subset(t))))
        # Both verdicts occur, so a constant table cannot pass.
        self.assertTrue(0 < accepted < 255 * 255, accepted)

    def test_axioms(self):
        found = re.findall(r"^'([\w.]+)' depends on axioms: \[(.*?)\]$", self.output, re.M | re.S)
        self.assertGreaterEqual(len(found), 13)
        for name, axioms in found:
            self.assertLessEqual({a.strip() for a in axioms.split(",")}, AXIOMS, name)
        self.assertNotIn("sorry", self.output)


if __name__ == "__main__":
    unittest.main()
