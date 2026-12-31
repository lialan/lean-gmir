"""Phase 2.10.1. Derivation, cache isolation and strict replay of comparison profiles."""
import json
import os
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
from region_core import profiles
from region_core.canon import RegionError
from test_regions import RETURN, gmir

LLC = os.environ.get("GMIR_TEST_PROFILE_LLC", fx.LLC)


def setUpModule():
    fx.real_library_checks()
    if os.getenv("GMIR_LONG") or os.getenv("GITHUB_ACTIONS"):
        header = Path(LLC).resolve().parents[1] / "include/llvm/Support/VCSRevision.h"
        if not os.environ.get("GMIR_TEST_PROFILE_LLC") or "37a1706d0eac1774701a0a44d9fb4fa542f56fde" not in header.read_text():
            raise AssertionError("GMIR_TEST_PROFILE_LLC must be the pinned LLVM build")


def read(path):
    return json.loads(path.read_bytes())


def pair():
    return [fx.module(dict(f=[*fx.block("%r = " + op, "%r"), RETURN]))
            for op in ("G_SUB %x, %y", "G_SUB %y, %x")]


class Profiles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def compare(self, name, *args, **kw):
        out = self.root / name
        run = gmir(*args, "--output", out, **kw)
        self.assertEqual(run.returncode, 0, run.stderr)
        report = read(out / "report.json")
        rows = report["runs"][0] if "runs" in report else report
        row, = rows["functions"].values()
        return out, row, report

    def test_invalid_stages(self):
        before, after = pair()
        left, right = self.root / "before.mir", self.root / "after.mir"
        left.write_text(before)
        for name, field, new in (("missing", "isSSA:           true\n", ""),
                                 ("conflicting", "regBankSelected: false", "regBankSelected: true"),
                                 ("unsupported", "selected:        false", "selected:        true")):
            right.write_text(after.replace(field, new))
            _, row, _ = self.compare(name, "diff", left, right, "--forward", "--semantic-profile", "gmir-v1")
            self.assertEqual(row["status"], "NO_COMPARABLE_GMIR")
            self.assertIn(name, row["reason"])
        for name, changed in (
            ("failed", after.replace("failedISel:      false", "failedISel:      true")),
            ("nonssa", after.replace("isSSA:           true", "isSSA:           false")),
            ("selected", after.replace("legalized:       false", "legalized:       true")
                              .replace("regBankSelected: false", "regBankSelected: true")
                              .replace("selected:        false", "selected:        true")),
        ):
            right.write_text(changed)
            _, row, report = self.compare(name, "diff", left, right, "--forward", "--semantic-profile", "gmir-v1")
            self.assertEqual(row["status"], "UNSUPPORTED")
            self.assertTrue(row["reason"])
            self.assertEqual(report["summary"]["discovered"], 1)
            self.assertEqual(report["summary"]["unsupported"], 1)
            self.assertEqual(report["summary"]["attempted"], 0)
        with self.assertRaisesRegex(RegionError, "expected two representations"):
            profiles.resolve([], False, "machine")
