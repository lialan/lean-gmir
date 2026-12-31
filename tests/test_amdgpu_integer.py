"""gfx1250 opcode batch B. Shared trust boundary for the original target instructions."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import proof
import region_capture
import region_replay
from test_region_replay import edit, reseal
from test_regions import gmir
from test_smin3 import FIXTURE, TARGET
from tests.gfx1250.capture import verify


@fx.real_library_check
class Production(unittest.TestCase):
    def test_replay_rechecks_revision(self):
        with tempfile.TemporaryDirectory() as tmp:
            compiler = region_capture.compiler_identity(fx.LLC)
            sides = {}
            for side in ("before", "after"):
                data = subprocess.check_output([fx.LLC, *TARGET, "-global-isel=1",
                                                f"-stop-{side}=amdgpu-regbank-combiner", "input.ll", "-o", "-"],
                                               cwd=FIXTURE)
                verify(fx.LLC, TARGET, data)
                sides[side] = data.decode()
            source = fx.offline(Path(tmp) / "pair", dict(base=sides), compiler=compiler, name="amdgpu-regbank-combiner")
            out = Path(tmp) / "out"
            run = gmir("offline", source, "--output", out, "--no-cache")
            self.assertEqual(run.returncode, 0, run.stderr)
            path, = out.glob("evidence/*-min32")
            again, = region_replay.strict(path)["manifests"]
            self.assertEqual((again["status"], again["function"]["status"]), ("ACCEPTED", "PROVED"))
            self.assertEqual(json.loads((path / "profile.new.json").read_bytes())["captureCompiler"], compiler)
            edit(path, "capture.json", lambda doc: doc["captureCompiler"].update(vcsRevision="0" * 40))
            reseal(path)
            with self.assertRaisesRegex(proof.Rejected, "unsupported target compiler revision"):
                region_replay.strict(path)
