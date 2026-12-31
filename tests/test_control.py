"""Control flow, observations and poison in the function theorem (B01): acceptance cases B21 to B28.

`Meaning` makes Lean check tests/RegionControl.lean. `Production` runs the pairs of control_cases.py
through `gmir diff` and strict replay. The expected verdicts are in the table, and the kernel checks each answer.
"""
import json
from pathlib import Path
import re
import tempfile
import unittest

import control_cases
import region_fixtures as fx
import test_flags
from flag_cases import OPEN, PROVED, REFUTED
from test_regions import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

SOURCE = (fx.ROOT / "tests/RegionControl.lean").read_text()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionControl.lean, and its theorems use the standard axioms only."""
        self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", SOURCE.replace("#print axioms", "")))
        output = "\n".join(self.lean(SOURCE.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", SOURCE, re.M)
        self.assertEqual(len(named), 24)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)


@real_library_check
class NativeBranches(unittest.TestCase):
    def check_pair(self, source, target, out, code):
        result = gmir("diff", source, target, "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
        self.assertEqual(result.returncode, code, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["engine"], "llvm-cpp")
        replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
        self.assertEqual(replay.returncode, 0, replay.stderr)
        self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
        return report["runs"][0]

    def test_llvm_inverted_branches(self):
        fixture = fx.ROOT / "tests/gmir/fixtures/23.1.4/branches"
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out"
            result = self.check_pair(fixture / "before.mir", fixture / "after.mir", out, 0)
            rows = result["functions"]
            self.assertEqual(set(rows), {"two_jump", "two_inverted"})
            self.assertEqual(len(result["unchangedFunctions"]), 6)
            for row in rows.values():
                self.assertEqual(row["basis"], "two-function-theorems")
                self.assertEqual(row["composition"], "block-lockstep")
            # The compared bits disagree locally. The destinations agree only after inversion.
            jump = rows["two_jump"]
            self.assertEqual(jump["regions"][0]["status"], "REGION_REFUTED")
            binding = out / f"binding-{jump['index']}.json"
            doc = json.loads(binding.read_text())
            self.assertTrue(doc["blocks"][0].pop("flip"))
            binding.write_text(json.dumps(doc))
            bad = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn(binding.name, bad.stderr)

    def test_loop_accumulator_overflow(self):
        cases = {}
        control_cases.loops(cases)
        old, new, _ = cases["loop_sum_nuw"]
        with tempfile.TemporaryDirectory() as tmp:
            source, target, out = (Path(tmp) / n for n in ("old.mir", "new.mir", "out"))
            for path, body in ((source, old), (target, new)):
                # Exchange the trip count and the summand in the second loop.
                swapped = [line.replace("$vgpr0", "$tmp").replace("$vgpr1", "$vgpr0").replace("$tmp", "$vgpr1")
                           if "COPY $vgpr" in line else line
                           for line in body]
                path.write_text(fx.module({"sum": body, "swapped": swapped}))
            rows = self.check_pair(source, target, out, 4)["functions"]
            self.assertEqual(set(rows), {"sum", "swapped"})
            for name, row in rows.items():
                with self.subTest(name):
                    self.assertEqual(row["forwardStatus"], PROVED)
                    back = row["reverse"]
                    self.assertEqual((back["scope"], back["status"]), ("Function", REFUTED))
                    self.assertEqual(back["ends"], {"old": "returns", "new": "returns"})
                    # The function without the flag gives a number, and the other one gives poison.
                    _, ((defined, poison),) = back["witness"]
                    self.assertIsNotNone(defined)
                    self.assertIsNone(poison)

    def test_parallel_phis(self):
        cases = {}
        control_cases.merges(cases)
        control_cases.loops(cases)
        names = ("phi_order", "phi_correlated", "loop_phi_order", "loop_parallel_phis")
        with tempfile.TemporaryDirectory() as tmp:
            source, target, out = (Path(tmp) / n for n in ("old.mir", "new.mir", "out"))
            for i, file in enumerate((source, target)):
                bodies = {n: cases[n][i] for n in names}
                lines = list(bodies["phi_order"])
                if i:
                    lines[-3], lines[-2] = lines[-2], lines[-3]
                bodies["reordered_copies"] = lines
                file.write_text(fx.module(bodies))
            rows = self.check_pair(source, target, out, 4)["functions"]
            self.assertEqual(set(rows), set(bodies))
            for name, row in rows.items():
                with self.subTest(name):
                    expected = PROVED if name == "reordered_copies" else cases[name][2]
                    self.assertEqual(row["scope"], "Function")
                    self.assertEqual((row["forwardStatus"], row["reverse"]["status"]), (expected, expected))
            first, second = rows["phi_correlated"]["witness"][1]
            self.assertEqual(first[0], first[1])
            self.assertNotEqual(second[0], second[1])
            binding = out / f"binding-{rows['reordered_copies']['index']}.json"
            doc = json.loads(binding.read_text())
            observed = doc["blocks"][-1]["observations"]
            self.assertEqual(observed, [[32, 1048576], [32, 1048577]])
            observed.pop()
            binding.write_text(json.dumps(doc))
            bad = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn(binding.name, bad.stderr)

    def test_diamonds(self):
        cases = {}
        control_cases.branches(cases)
        # A dead quotient still traps on the path that executes it.
        left = "%a:_(i32) = G_ADD %x, %one\n"
        right = "%b:_(i32) = COPY %y(i32)\n"
        extra = "%dead:_(i32) = G_UDIV %x, %y\n"
        control_cases.both(cases, "extra_div", control_cases.diamond(left, right),
                           control_cases.diamond(extra + left, right), REFUTED, PROVED)
        names = ("invert_nsw", "invert_add_nsw", "invert_remainder", "invert_remainder_wrong",
                 "extra_div", "invert_ult", "invert_xor", "invert_two_branches", "invert_two_branches_wrong",
                 "invert_successors_only", "invert_signedness")
        with tempfile.TemporaryDirectory() as tmp:
            source, target, out = (Path(tmp) / n for n in ("old.mir", "new.mir", "out"))
            for i, file in enumerate((source, target)):
                file.write_text(fx.module({n: cases[n][i] for n in names}))
            rows = self.check_pair(source, target, out, 4)["functions"]
            self.assertEqual(set(rows), set(names))
            for name, row in rows.items():
                with self.subTest(name):
                    self.assertEqual(row["scope"], "Function")
                    self.assertEqual(row["forwardStatus"], cases[name][2])
                    self.assertEqual(row["reverse"]["status"], cases[name + "_back"][2])
            self.assertEqual(rows["extra_div"]["ends"], {"old": "returns", "new": "undefined"})
            self.assertEqual(rows["extra_div"]["witness"][0][1], 0)
            binding = out / f"binding-{rows['invert_remainder']['index']}.json"
            doc = json.loads(binding.read_text())
            step = doc["blocks"][0]
            self.assertTrue(step["flip"])
            self.assertEqual(len(step["reverseDag"]["outputs"]), len(step["outputs"]) + 1)
            step["reverseDag"]["outputs"].pop()
            binding.write_text(json.dumps(doc))
            bad = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn(binding.name, bad.stderr)


@real_library_check
class LocalPairs(test_flags.Pairs):
    """Keep semantic expectations separate from cases with only a checked local refutation."""

    def test_verdicts_and_strict_replay(self):
        self.cases = self.cases.copy()
        for name in self.LOCAL:
            source, target, _ = self.cases[name]
            self.cases[name] = source, target, OPEN
        super().test_verdicts_and_strict_replay()


@real_library_check
class Production(LocalPairs, unittest.TestCase):
    CASES = control_cases
    SHARDS = 16
    LOCAL = ()
    UNDECIDED = (*test_flags.Pairs.UNDECIDED, "REGIONS_REFUTED")

    def test_poison_and_undefined_behavior_are_distinct(self):
        """A dead poison value is no counterexample. A branch on poison and a division by poison are."""
        self.assertEqual(self.function("dead_poison_back")["status"], "PROVED")
        for name in self.known("branch_equal_arms_nsw_back", "dead_division_by_poison_back"):
            with self.subTest(name):
                self.assertEqual(self.rows[name]["function"]["ends"], dict(old="returns", new="undefined"))
        # An observed poison value is a counterexample, and it is no undefined behavior.
        self.assertEqual([new for _, new in self.rows["observe_poison_back"]["witness"][1]], [None])


if __name__ == "__main__":
    print(json.dumps(sorted(control_cases.build()), indent=1))
