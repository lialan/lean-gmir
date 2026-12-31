"""gfx1250 opcode batch B. Shared trust boundary for the original target instructions."""
from pathlib import Path
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import native_report
from test_region_report import replay
from test_regions import gmir
from test_smin3 import FIXTURE, TARGET
from gfx1250.capture import verify


@fx.real_library_check
class Production(unittest.TestCase):
    def test_replay_rechecks_revision(self):
        with tempfile.TemporaryDirectory() as tmp:
            sides = {}
            for side in ("before", "after"):
                data = subprocess.check_output([fx.LLC, *TARGET, "-global-isel=1",
                                                f"-stop-{side}=amdgpu-regbank-combiner", "input.ll", "-o", "-"],
                                               cwd=FIXTURE)
                verify(fx.LLC, TARGET, data)
                sides[side] = data.decode()
            source = fx.offline(Path(tmp) / "pair", dict(base=sides), name="amdgpu-regbank-combiner")
            out = Path(tmp) / "out"
            run = gmir("offline", source, "--output", out, "--no-cache")
            self.assertEqual(run.returncode, 0, run.stderr)
            rows = {r["name"]: r for r in native_report.accepted(out, replay(out))}
            self.assertEqual(rows["min32"]["claim"]["status"], "PROVED", rows["min32"]["reason"])
            copy = native_report.forged(out, Path(tmp) / "copy", "capture.json",
                                        lambda doc: doc["captureCompiler"].update(sourceCommit="0" * 40))
            native_report.rejected(gmir("replay", "--strict", "--evidence", copy))
