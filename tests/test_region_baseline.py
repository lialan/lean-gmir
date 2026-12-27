"""Local statements that the region path must not change, and real inputs."""
import json
import os
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import mir
from test_regions import gmir

LOCAL = """inputs %x:_(i32)

%a:_(i32) = G_AND %x, i32 255
%b:_(i32) = G_AND %a, i32 15
%c:_(i32) = G_ADD %b, i32 0
ret %c

=>

%b:_(i32) = G_AND %x, i32 {}
ret %b
"""


class OldPaths(unittest.TestCase):
    def verify(self, text, command="verify"):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "rewrite.mir"
            path.write_text(text)
            args = [command, path] + (["--output", Path(tmp) / "out"] if command == "verify" else [])
            run = gmir(*args)
            return run, json.loads(run.stdout) if run.stdout.startswith("{") else None

    def test_local_rewrite(self):
        for mask, status in ((15, "PROVED"), (14, "REFUTED")):
            run, _ = self.verify(LOCAL.format(mask))
            self.assertIn(status, run.stdout + run.stderr)
            self.assertIn("ACCEPTED", run.stdout)

    def test_proof_limits(self):
        steps = "%n0:_(i32) = G_ADD %x, i32 1\n" + "".join(f"%n{k}:_(i32) = G_ADD %n{k-1}, i32 1\n" for k in range(1, 65))
        long = f"inputs %x:_(i32)\n\n{steps}ret %n64\n\n=>\n\nret %x\n"
        with self.assertRaisesRegex(mir.Unsupported, "too many instructions"):
            mir.read_rewrite(long)
        text = LOCAL.format(15)
        with self.assertRaisesRegex(mir.Invalid, "rewrite too large"):
            mir.read_rewrite(text + "\n" * (65537 - len(text)))


class RealInputs(unittest.TestCase):
    """Two functions that the census rule selects from the LLVM tests."""

    def test_census_choice(self):
        rows = json.loads((fx.FROZEN / "census.json").read_text())["supported"]
        rows.sort(key=lambda r: (r["file"], r["function"]))
        first = rows[0]
        second = next(r for r in rows if r["opcodes"] != first["opcodes"])
        self.assertEqual([r["function"] for r in (first, second)], ["test_and_both_constants", "test_and_mask_lo_lhs"])
        head = (fx.FROZEN / "combine-binop/input.mir").read_text()
        for r in (first, second):
            self.assertRegex(head, rf"(?m)^name: +{r['function']}$")

    @fx.real_library_check
    @unittest.skipIf(os.environ.get("GMIR_MIR_ENGINE") == "paired", "native observations")
    def test_second_return_refuted(self):
        # Keep the low result and perturb only the high word in an actual
        # AMDGPU combine. Keep the complete original embedded LLVM module.
        base = fx.FROZEN / "combine-binop"
        name = "test_and_mask_hi_with_merge_unmerge"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for file in ("before.mir", "after.mir"):
                header, *parts = (base / file).read_text().split("\n---\n")
                text = header + "\n---\n" + next(p for p in parts if name in p)
                if file == "after.mir":
                    writes = "    $sgpr0 = COPY %10(i32)\n    $sgpr1 = COPY %1(i32)"
                    self.assertEqual(text.count(writes), 1)
                    text = text.replace(writes, """    %111:_(i32) = G_CONSTANT i32 1
    %112:_(i32) = G_XOR %1, %111
    $sgpr0 = COPY %10(i32)
    $sgpr1 = COPY %112(i32)""")
                (root / file).write_text(text)
            out = root / "proof"
            trial = gmir("diff", root / "before.mir", root / "after.mir", "--forward",
                         "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(trial.returncode, 4, trial.stdout + trial.stderr)
            row = json.loads(trial.stdout)["runs"][0]["functions"][name]
            self.assertEqual((row["status"], row["theorem"]), ("REFUTED", "programVerified"))
            low, high = row["witness"][1]
            self.assertEqual(low[0], low[1])
            self.assertNotEqual(high[0], high[1])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["summary"]["refuted"], 1)

    @fx.real_library_check
    def test_real_changes(self):
        base = fx.FROZEN / "combine-binop"
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out"
            run = gmir("diff", base / "before.mir", base / "after.mir", "--forward", "--output", out)
            self.assertEqual(run.returncode, 0, run.stderr)
            report = json.loads((out / "report.json").read_text())
            native = os.environ.get("GMIR_MIR_ENGINE") != "paired"
            if native:
                self.assertEqual(report["engine"], "llvm-cpp")
                rows = report["runs"][0]["functions"]
                self.assertEqual(len(rows) + len(report["runs"][0]["unchangedFunctions"]), 17)
            else:
                rows = report["functions"]
            for name in ("test_and_both_constants", "test_and_mask_lo_lhs"):
                with self.subTest(name=name):
                    if native:
                        self.assertEqual(rows[name]["status"], "PROVED")
                        self.assertEqual(rows[name]["theorem"], "programVerified")
                    self.assertIn(rows[name]["status"], ("PROVED", "REGIONS_PROVED"), rows[name])
                    self.assertTrue(rows[name]["regions"])
                    self.assertEqual({r["status"] for r in rows[name]["regions"]}, {"REGION_PROVED"})
            for name, row in rows.items():
                self.assertNotIn("REFUTED", row["status"], name)
            run = gmir("replay", "--evidence", out, "--strict")
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
