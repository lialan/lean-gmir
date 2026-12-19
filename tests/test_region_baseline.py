"""Rows of the old paths that the region path must not change, and real inputs."""
import json
from pathlib import Path
import re
import tempfile
import unittest

import region_fixtures as fx
import gisel
import mir
from target import subtargets
from test_regions import cases, gmir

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

    def old(self, pair):
        texts = [fx.module(dict(f=x)) for x in pair] if not isinstance(pair[0], str) else pair
        with tempfile.TemporaryDirectory() as tmp:
            sides = []
            for k, text in enumerate(texts):
                path = Path(tmp) / f"{k}.mir"
                path.write_text(text)
                raw, info = gisel.snapshot(path)
                info["subtargets"] = subtargets(raw)
                sides.append((gisel.functions(raw, "dump", forward=True), info))
            (left, a), (right, b) = sides
            name, = left
            row = gisel.compare_pass(name, left[name], right[name], a, b, Path(tmp), None, False)
            if row["status"] == "PENDING":
                # The old command reads the queued rewrite next.
                try:
                    mir.read_rewrite(row["obligation"])
                except mir.Unsupported as exc:
                    return "UNSUPPORTED", str(exc)
            return row["status"], row.get("reason")

    def test_whole_functions(self):
        pairs = cases()
        self.assertEqual(self.old(pairs["chain_n10"])[0], "PENDING")
        self.assertEqual(self.old(pairs["chain_n100"]), ("UNSUPPORTED", "too many instructions"))
        loop = pairs["count_mask"]
        self.assertEqual(self.old(loop), ("UNSUPPORTED", "unknown CFG destination"))
        returned = [[re.sub(r"^S_ENDPGM 0,", "SI_RETURN", s) for s in side] for side in loop]
        self.assertEqual(self.old(returned), ("UNSUPPORTED", "cyclic CFG"))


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

    def test_real_changes(self):
        base = fx.FROZEN / "combine-binop"
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out"
            run = gmir("diff", base / "before.mir", base / "after.mir", "--forward", "--output", out)
            self.assertEqual(run.returncode, 0, run.stderr)
            rows = json.loads((out / "report.json").read_text())["functions"]
            for name in ("test_and_both_constants", "test_and_mask_lo_lhs"):
                with self.subTest(name=name):
                    self.assertIn(rows[name]["status"], ("PROVED", "REGIONS_PROVED"), rows[name])
                    self.assertTrue(rows[name]["regions"])
                    self.assertEqual({r["status"] for r in rows[name]["regions"]}, {"REGION_PROVED"})
            for name, row in rows.items():
                self.assertNotIn("REFUTED", row["status"], name)
            run = gmir("replay", "--evidence", out, "--strict")
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
