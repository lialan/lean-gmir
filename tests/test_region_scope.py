"""A local certificate cannot stand in for a missing function theorem."""
import json
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import region_scope
from test_regions import gmir
from test_region_repairs import case_of


def isolated_pair():
    before = fx.module(dict(f=[
        "%x:_(i32) = COPY $vgpr0",
        "%y:_(i32) = COPY $vgpr1",
        "%u:_(i32) = G_FREM %y, %y",
        "%z:_(i32) = G_CONSTANT i32 0",
        "%r:_(i32) = G_ADD %x, %z",
        "$vgpr0 = COPY %r(i32)",
        "$vgpr1 = COPY %u(i32)",
        "S_ENDPGM 0",
    ]))
    return before, before.replace("G_ADD %x, %z", "G_OR %x, %z")


class Scope(unittest.TestCase):
    def test_shared_input_and_independent_output(self):
        pair = [s.replace("G_FREM %y, %y", "G_FREM %x, %x") for s in isolated_pair()]
        result = region_scope.analyze(pair, "f")
        report = result.describe(case_of(pair))
        for side in ("old", "new"):
            self.assertEqual(report[side]["changed"], ["bb.0/4"])
            self.assertEqual(report[side]["gaps"], [dict(at="bb.0/2", opcode="G_FREM", kind="UNRELATED",
                                                        reasons=["unmodeled-opcode"])])
        statement = result.rewrite()
        self.assertIn("G_CONSTANT i32 0", statement)
        self.assertNotIn("G_FREM", statement)

    def test_dependency_in_either_direction(self):
        producer = [s.replace("%x, %z", "%u, %z") for s in isolated_pair()]
        consumer = [s.replace("    %u:_(i32) = G_FREM %y, %y\n", "").replace(
            "$vgpr0 = COPY", "%u:_(i32) = G_FREM %y, %r\n    $vgpr0 = COPY") for s in isolated_pair()]
        for pair in (producer, consumer):
            scope = region_scope.analyze(pair, "f")
            for labels, rows in zip(scope.labels, scope.sides):
                self.assertEqual([labels[k] for k in rows if rows[k]["opcode"] == "G_FREM"], ["DEPENDENCY"])
            self.assertIsNone(scope.rewrite())

    def test_change_and_effects_stay_in_scope(self):
        a, b = isolated_pair()
        scope = region_scope.analyze((a, b.replace("G_FREM", "G_FPOW")), "f")
        self.assertEqual(scope.labels[1]["bb.0/2"], "IN_DIFF")
        self.assertIsNone(scope.rewrite())
        for op in ("G_LOAD %y :: (volatile load (i32))", "G_SDIV %y, %y", "G_UNKNOWN %y"):
            pair = [s.replace("G_FREM %y, %y", op) for s in (a, b)]
            self.assertEqual(region_scope.analyze(pair, "f").labels[0]["bb.0/2"], "DEPENDENCY")

    def test_unused_operand_and_output_boundary(self):
        a, b = isolated_pair()
        b = b.replace("G_OR %x, %z", "COPY %x(i32)")
        scope = region_scope.analyze((a, b), "f")
        self.assertEqual(scope.labels[1]["bb.0/3"], "DEPENDENCY")
        self.assertIn("COPY %x(i32)", scope.rewrite())
        self.assertIsNone(region_scope.analyze((a, b.replace("%z:_", "%r:_")), "f").rewrite())

    def test_no_isolation_across_cfg_or_changed_output(self):
        a, b = isolated_pair()
        for pair in ((a, b.replace("%r", "%different")),
                     [s.replace("    %z:", "  bb.1:\n    %z:") for s in (a, b)],
                     [s.replace("G_ADD %x", "G_LOAD %x") for s in (a, b)]):
            self.assertIsNone(region_scope.analyze(pair, "f").rewrite())
        self.assertIsNone(region_scope.analyze((a, a), "f"))

    @fx.real_library_check
    def test_isolated_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            before, after = isolated_pair()
            paths = [root / "old.mir", root / "new.mir"]
            for path, text in zip(paths, (before, after)):
                path.write_text(text)
            out = root / "evidence"
            result = gmir("diff", *paths, "--forward", "--no-cache", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertTrue((out / "report.json").exists(), (result.stdout, result.stderr))
            report = json.loads((out / "report.json").read_text())
            row = report["functions"]["f"]
            self.assertEqual(row["status"], "UNSUPPORTED")
            self.assertEqual(report["summary"]["proven"], 0)
            self.assertEqual(row["diffScope"]["local"]["status"], "PROVED")
            replay = gmir("replay", "--strict", "--evidence", out / report["isolatedEvidence"], timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, (replay.stdout, replay.stderr))
            self.assertEqual(json.loads(replay.stdout)["summary"]["conclusions"], {"rewrite_refinement": 1})
