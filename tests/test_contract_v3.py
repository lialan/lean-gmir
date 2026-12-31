"""Phase 2.11 C. The product proves the two GMIR functions of FIXTURE in each direction, and strict replay accepts it."""
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_region_report import replay
from test_regions import gmir
from test_smin3 import FIXTURE


class Contracts(unittest.TestCase):

    @fx.real_library_check
    def test_each_direction(self):
        with tempfile.TemporaryDirectory() as tmp:
            for old, new in (("before", "after"), ("after", "before")):
                with self.subTest(old=old):
                    out = Path(tmp) / old
                    run = gmir("diff", FIXTURE / (old + ".mir"), FIXTURE / (new + ".mir"), "--forward", "--output", out)
                    native_report.completed(run)
                    rows = {r["name"]: r["function"]["status"] for r in native_report.accepted(out, replay(out))}
                    self.assertEqual(rows, dict(min16="PROVED", min32="PROVED"))
