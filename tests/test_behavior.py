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

    def test_wrong_set_relations_give_another_table(self):
        """The table of sets with several results excludes the simple mistakes in the quantifiers."""
        rows = re.findall(r"^table ([01]+)$", self.output, re.M)
        sets = [subset(n) for n in range(1, 256)]
        one = {x: reachable({x}) for x in ENTRIES}
        returns = {x for x in ENTRIES if x[1] in ("false", "true", "poison")}
        wrong = dict(
            # Each source behavior has an answer in the target, in place of the other order.
            source_first=lambda s, t: all(one[x] & t for x in s),
            # Some target behavior is allowed.
            one_target=lambda s, t: any(one[x] & t for x in s),
            # Only the target returns count.
            returns_only=lambda s, t: all(any(y in one[x] for x in s) for y in t & returns),
            # One source behavior must allow all target behaviors.
            source_choice_first=lambda s, t: any(t <= one[x] for x in s),
            exchanged=lambda s, t: s <= set().union(*(one[x] for x in t)))
        several = [k for k, s in enumerate(sets) if len(s) > 1]
        for name, relation in wrong.items():
            with self.subTest(name):
                self.assertTrue(any((rows[a][b] == "1") != relation(sets[a], sets[b]) for a in several for b in several))

    def test_axioms(self):
        found = re.findall(r"^'([\w.]+)' depends on axioms: \[(.*?)\]$", self.output, re.M | re.S)
        self.assertGreaterEqual(len(found), 13)
        for name, axioms in found:
            self.assertLessEqual({a.strip() for a in axioms.split(",")}, AXIOMS, name)
        self.assertNotIn("sorry", self.output)


# The order of `entries` in tests/RegionSets.lean: the two outputs, None is poison.
JOINT = [(0, 0), (0, 1), (1, 0), (1, 1), (None, None), (None, 0), (1, None)]


class JointOutputs(unittest.TestCase):
    """Sets of two-output results under `SetRefines ObsRefines`, the relation of `Program.Refines`."""

    @classmethod
    def setUpClass(cls):
        env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "2"))
        run = subprocess.run(["lake", "env", "lean", "tests/RegionSets.lean"], cwd=ROOT, env=env,
                             capture_output=True, text=True)
        if run.returncode:
            raise AssertionError(f"lean exited with {run.returncode}\n{run.stdout}\n{run.stderr}")
        cls.rows = re.findall(r"^joint ([01]+)$", run.stdout, re.M)
        cls.sets = [{x for i, x in enumerate(JOINT) if n >> i & 1} for n in range(1, 128)]

    @staticmethod
    def concrete(result):
        """The defined results that one result permits, and the result itself."""
        grid = [(a, b) for a in (0, 1) for b in (0, 1)]
        return {result} | {g for g in grid if all(x in (None, y) for x, y in zip(result, g))}

    def test_table_matches_the_reference(self):
        """A target result is allowed if poison outputs of one source result turn into it, output by output."""
        self.assertEqual([len(r) for r in self.rows], [127] * 127)
        steps = {x: {y for y in JOINT if all(a in (None, b) for a, b in zip(x, y))} for x in JOINT}
        for s, row in zip(self.sets, self.rows):
            permitted = set().union(*(steps[x] for x in s))
            self.assertEqual([b == "1" for b in row], [t <= permitted for t in self.sets], s)

    def test_wrong_relations_give_another_table(self):
        def marginals(s, t):
            """Each output alone, so the correlation is lost."""
            def column(x, k):
                return {y[k] for x_ in x for y in self.concrete(x_)}
            return all(column(t, k) <= column(s, k) for k in (0, 1))
        steps = {x: {y for y in JOINT if all(a in (None, b) for a, b in zip(x, y))} for x in JOINT}
        wrong = dict(marginals=marginals, source_first=lambda s, t: all(steps[x] & t for x in s),
                     source_choice_first=lambda s, t: any(t <= steps[x] for x in s),
                     exchanged=lambda s, t: s <= set().union(*(steps[x] for x in t)))
        # Sets with two or more results that are all defined: poison plays no part in these.
        plain = [k for k, s in enumerate(self.sets) if len(s) > 1 and not any(None in x for x in s)]
        self.assertEqual(len(plain), 11)
        for name, relation in wrong.items():
            with self.subTest(name):
                self.assertTrue(any((self.rows[a][b] == "1") != relation(self.sets[a], self.sets[b])
                                    for a in plain for b in plain))
        pair, crossed = ({(0, 0), (1, 1)}, {(0, 1), (1, 0)})
        a, b = self.sets.index(pair), self.sets.index(crossed)
        self.assertTrue(marginals(pair, crossed))
        self.assertEqual((self.rows[a][b], self.rows[b][a], self.rows[a][a]), ("0", "0", "1"))


if __name__ == "__main__":
    unittest.main()
