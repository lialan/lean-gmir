"""Arithmetic flags in the function theorem (I01): acceptance cases B01 to B08.

`value` below is written from LangRef in unbounded integers. `Production` runs the
pairs of flag_cases.py through `gmir diff` and strict replay.
"""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import flag_cases
import legal_mir
import legal_pairs
import native_report
from slots import each, slot
from test_region_compose import AXIOMS
from test_region_report import environment, replay
from test_regions import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


def signed(x, w):
    return x - (1 << w) if x >> (w - 1) else x


class Comparison:
    """Compare the rendered Lean text, the executor and `value` on given operands."""

    def lean(self, body):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Flags.lean"
            path.write_text("import GMIR\nopen GMIR\nset_option maxRecDepth 4096\n" + body)
            run = subprocess.run(["lake", "env", "lean", str(path)], cwd=fx.ROOT, capture_output=True, text=True,
                                 env={"LEAN_NUM_THREADS": "4", **os.environ})
        self.assertEqual(run.returncode, 0, run.stdout[:3000] + run.stderr[:1000])
        return run.stdout.splitlines()


SHARDS = 10
# Each shard rechecks the library in the kernel. More of these checks at the same time only wait for each other.
LIBRARY_CHECKS = 8


@real_library_check
class Pairs(native_report.Gaps):
    """Run the pairs of `CASES` through `gmir diff` and strict replay, and compare them with `run`."""
    CASES = None
    # Gives the text of one side for {name: lines}. A narrow input is a full copy and a G_TRUNC.
    MODULE = staticmethod(lambda functions: fx.module({n: legal_mir.wide(x) for n, x in functions.items()}))
    # The functions that LLVM rejects. The test of the class that has one says why it is there.
    ILLEGAL = ()
    # The text of LLVM for each of them.
    REFUSED = "Bad machine code"
    SHARDS = SHARDS
    # The results of a correct pair that the tool does not prove.
    UNDECIDED = ("PROVED", "REGIONS_PROVED", *native_report.OPEN)

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.cases, shards = cls.CASES.build(), min(cls.SHARDS, LIBRARY_CHECKS)

        def shard(k):
            # LLVM rejects a file with an illegal function. test_the_tool_refuses_an_illegal_pair has these pairs.
            part = dict([x for x in cls.cases.items() if x[0] not in cls.ILLEGAL][k::shards])
            here = cls.root / str(k)
            here.mkdir()
            run = cls.compare(here, *(cls.MODULE({n: c[side] for n, c in part.items()}) for side in (0, 1)))
            native_report.completed(run)
            return native_report.functions(here / "out"), native_report.accepted(here / "out", replay(here / "out"))
        # Each shard rechecks the Lean library with a time limit. On a busy machine only four run at the same time.
        # A gate can limit the number of shards at the same time.
        busy = os.getloadavg()[0] > (os.cpu_count() or 1)
        width = min(shards, int(os.environ.get("GMIR_TEST_JOBS") or (4 if busy else 16)),
                    int(os.environ.get("GMIR_TEST_SHARD_JOBS", shards)))
        parts = [p for k in range(0, shards, width) for p in each(shard, range(k, min(k + width, shards)))]
        cls.enterClassContext(slot())  # The tests of this class are one more job.
        cls.rows = {n: r for rows, _ in parts for n, r in rows.items()}
        cls.replays = {x["name"]: x for _, found in parts for x in found}
        open_pairs = cls.without_gaps({n: c[2] for n, c in cls.cases.items()})
        cls.cases = {n: (*c[:2], flag_cases.OPEN, *c[3:]) if n in open_pairs else c for n, c in cls.cases.items()}

    @staticmethod
    def compare(here, before, after):
        for which, text in (("before", before), ("after", after)):
            (here / (which + ".mir")).write_text(text)
        return gmir("diff", here / "before.mir", here / "after.mir", "--forward", "--output", here / "out",
                    env=environment({}))

    def test_verdicts_and_strict_replay(self):
        self.assertEqual(set(self.rows), set(self.cases) - set(self.ILLEGAL))
        for name in self.rows:
            _, _, expected = self.cases[name]
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                self.assertNotIn("internal: ", str(row), name)
                self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", row["status"]))
                function = row.get("function") or {}
                if expected == "UNKNOWN":
                    self.assertEqual(row["status"], "UNKNOWN")
                    self.assertNotIn(function.get("status"), ("PROVED", "REFUTED"))
                    self.assertFalse(again.get("function"))
                elif expected == flag_cases.OPEN:
                    self.assertNotIn(row["status"], ("PROVED", "REFUTED"))
                    self.assertNotIn(function.get("status"), ("PROVED", "REFUTED"))
                    self.assertFalse(again.get("function"))
                elif expected == flag_cases.VALID:
                    self.assertIn(row["status"], (*self.UNDECIDED, native_report.UNCHANGED))
                    self.assertNotEqual(function.get("status"), "REFUTED")
                else:
                    self.assertEqual((row["status"], row["scope"]), (expected, "Function"), row)
                    self.assertEqual((function["status"], again["function"]["status"]), (expected, expected))
                    self.assertEqual(function["axioms"], AXIOMS)

    def test_the_tool_refuses_an_illegal_pair(self):
        """No report and no verdict, because LLVM does not accept the file."""
        for name in self.ILLEGAL:
            with self.subTest(name), tempfile.TemporaryDirectory() as tmp:
                here = Path(tmp)
                run = self.compare(here, *(self.MODULE({name: self.cases[name][k]}) for k in (0, 1)))
                self.assertEqual((run.returncode, run.stdout), (2, ""), run.stderr)
                self.assertIn(self.REFUSED, run.stderr)
                self.assertFalse((here / "out/report.json").exists())

    def test_machine_verifier_accepts_each_input(self):
        """The two files of each shard are MIR that LLVM accepts."""
        if not fx.LLC:
            self.skipTest("needs llc")
        # The name of a shard is a number. Another test of the class can write illegal inputs to its own directory.
        texts = {str(p.relative_to(self.root)): p.read_text() for p in sorted(self.root.glob("[0-9]*/*.mir"))}
        if self.ILLEGAL:
            self.assertLessEqual(set(self.ILLEGAL), set(self.cases))
            for name in self.ILLEGAL:
                with self.subTest(name):
                    self.assertTrue(any(legal_mir.errors(fx.LLC, self.MODULE({name: self.cases[name][k]})) for k in (0, 1)))
            texts = {str(k): self.MODULE({n: c[k] for n, c in self.cases.items() if n not in self.ILLEGAL}) for k in (0, 1)}
        self.assertTrue(texts)
        for name, said in zip(texts, each(lambda x: legal_mir.errors(fx.LLC, x), texts.values()), strict=True):
            with self.subTest(name):
                self.assertIsNone(said)


class Production(legal_pairs.Verified, Pairs, unittest.TestCase):
    CASES = flag_cases

if __name__ == "__main__":
    unittest.main()
