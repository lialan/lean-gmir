"""Many distinct regions, and one region that others read.

Regions with one statement share one claim in one run of the driver, also in different functions. `statementKey` names the
statement of a region, and `claim` names the file that the kernel checked for it.
"""
import json
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_region_compose import diamonds
from test_region_report import compared
from test_regions import gmir

COUNT = 32


def independent(constants):
    """One fragment for each constant. Fragment k reads only the inputs %x and %y and writes output k.
    Old: ((x & 255) & c) + 0. New: x & c. Then a shared XOR with %y. No fragment reads another."""
    old, new, outs = [], [], []
    for k, c in enumerate(constants):
        old += [f"%a{k} = G_AND %x, #255", f"%b{k} = G_AND %a{k}, #{c}", f"%c{k} = G_ADD %b{k}, #0",
                f"%r{k} = G_XOR %c{k}, %y"]
        new += [f"%b{k} = G_AND %x, #{c}", f"%r{k} = G_XOR %b{k}, %y"]
        outs.append(f"%r{k}")
    return [fx.block("\n".join(s), " ".join(outs)) for s in (old, new)]


def fan(mask=15, new_mask=None, consumers=(1, 3, 29), others=(9, 11)):
    """One upstream fragment U, three consumers of its output and two fragments that do not read it.

    U: old ((x & 255) & mask) + 0, new x & new_mask. An unchanged XOR %m = U ^ %y separates U from its
    consumers: when a consumer reads U directly, the pipeline puts the first AND of each consumer into the
    region of U and the function theorem fails (see the report). Consumer i: old ((m & 255) & c_i) + 0,
    new m & c_i, then an unchanged XOR with %y. The other fragments do the same with %y and %x."""
    new_mask = mask if new_mask is None else new_mask
    old = ["%ua = G_AND %x, #255", f"%ub = G_AND %ua, #{mask}", "%u = G_ADD %ub, #0", "%m = G_XOR %u, %y"]
    new = [f"%u = G_AND %x, #{new_mask}", "%m = G_XOR %u, %y"]
    outs = []
    for i, c in enumerate(consumers):
        old += [f"%p{i} = G_AND %m, #255", f"%q{i} = G_AND %p{i}, #{c}", f"%s{i} = G_ADD %q{i}, #0",
                f"%r{i} = G_XOR %s{i}, %y"]
        new += [f"%s{i} = G_AND %m, #{c}", f"%r{i} = G_XOR %s{i}, %y"]
        outs.append(f"%r{i}")
    for j, d in enumerate(others):
        old += [f"%e{j} = G_AND %y, #255", f"%f{j} = G_AND %e{j}, #{d}", f"%g{j} = G_ADD %f{j}, #0",
                f"%h{j} = G_XOR %g{j}, %x"]
        new += [f"%g{j} = G_AND %y, #{d}", f"%h{j} = G_XOR %g{j}, %x"]
        outs.append(f"%h{j}")
    return [fx.block("\n".join(s), " ".join(outs)) for s in (old, new)]


@fx.real_library_check
class NativeIncremental(unittest.TestCase):
    def test_one_cut_with_two_returns(self):
        def chain(count, mask):
            # The first result is independent of the cut. Only the second
            # can reveal a bad mask, even across several context chunks.
            rest = ["%v0 = G_XOR %c, %y", *(f"%v{i+1} = G_XOR %v{i}, %y" for i in range(count))]
            return [fx.block("\n".join([code, *rest]), f"%y %v{count}")
                    for code in (fx.MASK.format(x="%x"), f"%c = G_AND %x, #{mask}")]

        pairs = {"medium": chain(80, 15), "huge": chain(530, 15), "wrong": chain(80, 14)}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            left, right, out = root / "left.mir", root / "right.mir", root / "evidence"
            for side, path in enumerate((left, right)):
                path.write_text(fx.module({name: pair[side] for name, pair in pairs.items()}))
            run = gmir("diff", left, right, "--no-cache", "--strict-ci", "--output", out,
                       timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stderr)
            report = json.loads(run.stdout)
            self.assertEqual(report["engine"], "llvm-cpp")
            rows = report["runs"][0]["functions"]
            for name in pairs:
                row = rows[name]
                status = "REFUTED" if name == "wrong" else "PROVED"
                self.assertEqual(row["forwardStatus"], status)
                self.assertEqual(row["reverse"]["status"], status)
                self.assertEqual(row["scope"], "Function")
                binding = json.loads((out / f"binding-{row['index']}.json").read_bytes())
                self.assertEqual(binding["slice"]["suffix"] > 512, name == "huge")
                for program in binding["programs"]:
                    self.assertEqual(len(program["observations"]), 2)
                if name == "huge":
                    claim = (out / row["claim"]).read_text()
                    self.assertIn("theorem closeProgram", claim)
                    self.assertEqual(claim.count('.ret "fallthrough" [(32,1048576),(32,1048577)]'), 4)
            self.assertEqual(rows["wrong"]["witness"], [[1, 0], [[0, 0], [1, 0]]])
            self.assertEqual(rows["wrong"]["reverse"]["witness"], [[1, 0], [[0, 0], [0, 1]]])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            checked = json.loads(replay.stdout)
            self.assertEqual(checked["status"], "ACCEPTED")
            self.assertEqual(checked["summary"], report["summary"])

    def test_all_outputs(self):
        pair = independent([2 * i + 1 for i in range(COUNT)])
        changed = [s.replace("G_CONSTANT i32 63", "G_CONSTANT i32 62") for s in pair[1]]
        self.assertNotEqual(changed, pair[1])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            left, right, out = root / "left.mir", root / "right.mir", root / "evidence"
            left.write_text(fx.module({"many": pair[0], "last": pair[0]}))
            right.write_text(fx.module({"many": pair[1], "last": changed}))
            run = gmir("diff", left, right, "--no-cache", "--strict-ci", "--output", out,
                       timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stderr)
            report = json.loads(run.stdout)
            self.assertEqual(report["engine"], "llvm-cpp")
            rows = report["runs"][0]["functions"]
            for name, status in (("many", "PROVED"), ("last", "REFUTED")):
                row = rows[name]
                self.assertEqual(row["forwardStatus"], status)
                self.assertEqual(row["reverse"]["status"], status)
                self.assertEqual(row["scope"], "Function")
                self.assertEqual(row["uniqueGoals"], COUNT)
                binding = json.loads((out / f"binding-{row['index']}.json").read_bytes())
                self.assertEqual(len(binding["slice"]["segments"]), COUNT)
                for program in binding["programs"]:
                    self.assertEqual(len(program["observations"]), COUNT)
                expected = ["REGION_PROVED"] * COUNT
                if name == "last":
                    expected[-1] = "REGION_REFUTED"
                self.assertEqual([r["status"] for r in row["regions"]], expected)
            self.assertEqual(rows["many"]["basis"], "two-function-theorems")
            self.assertEqual(rows["last"]["witness"], [[1, 0], [[1, 1]] * 31 + [[1, 0]]])
            self.assertEqual(rows["last"]["reverse"]["witness"], [[1, 0], [[1, 1]] * 31 + [[0, 1]]])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            checked = json.loads(replay.stdout)
            self.assertEqual(checked["status"], "ACCEPTED")
            self.assertEqual(checked["summary"], report["summary"])


@fx.real_library_check
class Shared(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        constants = [2 * k + 1 for k in range(COUNT)]
        edited = [99 if k == 16 else c for k, c in enumerate(constants)]
        cls.out, cls.rows, _ = compared(cls.root, dict(
            many=independent(constants), edited=independent(edited), fan=fan(), narrow=fan(mask=7), wide=fan(new_mask=31),
            equal=[diamonds(4, new) for new in (False, True)]))

    def claims(self, name):
        """statementKey -> claim. Each region has its own statement."""
        regions = self.rows[name]["regions"]
        found = {r["statementKey"]: r["claim"] for r in regions}
        self.assertEqual((len(found), self.rows[name]["uniqueGoals"]), (len(regions),) * 2)
        return found

    def test_one_of_32_independent_distinct_regions_changes(self):
        """One fragment gets a new constant on both sides: 99 & 255 == 99, so its statement is still true."""
        before, after = self.claims("many"), self.claims("edited")
        # The claim files belong to one function, so only the statements can be equal.
        self.assertEqual((len(before), len(after), len(before.keys() & after.keys())), (COUNT, COUNT, COUNT - 1))
        for name in ("many", "edited"):
            self.assertEqual((self.rows[name]["status"], self.rows[name]["scope"]), ("PROVED", "Function"))
            self.assertEqual({r["status"] for r in self.rows[name]["regions"]}, {"REGION_PROVED"})

    def test_an_upstream_change_with_three_consumers(self):
        """U feeds three consumers through an unchanged XOR. Two other fragments do not read U.

        A local statement has no assumption about its inputs, so a change of U changes no other statement.
        """
        base = self.claims("fan")
        self.assertEqual(len(base), 6)
        for name, status, local in (("narrow", "PROVED", "REGION_PROVED"), ("wide", "REFUTED", "REGION_REFUTED")):
            with self.subTest(name):
                row, found = self.rows[name], self.claims(name)
                self.assertEqual((row["status"], row["scope"]), (status, "Function"))
                self.assertEqual(len(base.items() & found.items()), 5)
                changed, = found.keys() - base.keys()
                states = {r["statementKey"]: r["status"] for r in row["regions"]}
                self.assertEqual(states.pop(changed), local)
                self.assertEqual(set(states.values()), {"REGION_PROVED"})

    def test_equal_regions_share_one_claim(self):
        """Strict replay checks the shared claim again. It does not use the result of the first run."""
        row = self.rows["equal"]
        self.assertEqual((row["status"], row["uniqueGoals"], len(row["regions"])), ("PROVED", 1, 4))
        claim, = {r["claim"] for r in row["regions"]}
        copy = native_report.forged(self.out, self.root / "forged", claim, lambda text: "theorem verified : True := trivial\n")
        self.assertEqual(native_report.rejected(gmir("replay", "--evidence", copy, "--strict")), ("LEAN_REPLAY_REJECTED", "claim rejected"))


if __name__ == "__main__":
    unittest.main()
