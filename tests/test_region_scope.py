"""A local certificate cannot stand in for a missing function theorem."""
import json
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
from test_regions import gmir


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
