"""Phase 2.11 C. Bind the two original GMIR functions to their semantic models."""
import json
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
import proof
import region_replay
from region_core import schema
from test_amdgpu_gmir import NAME
from test_region_replay import edit, rebuild
from test_regions import gmir
from test_smin3 import FIXTURE


class Contracts(unittest.TestCase):

    @fx.real_library_check
    def test_required_models(self):
        """C09, C12. A consistent set of rewritten hashes does not supply semantics."""
        with tempfile.TemporaryDirectory() as tmp:
            for side, a, b in (("target", "before", "after"), ("source", "after", "before")):
                out = Path(tmp) / side
                run = gmir("diff", FIXTURE / (a + ".mir"), FIXTURE / (b + ".mir"), "--forward", "--output", out)
                native_report.completed(run)
                path, = out.glob("evidence/*-min32")
                row, = region_replay.strict(path)["manifests"]
                self.assertEqual(row["function"]["status"], "PROVED")
                model, = row[side]["semanticExtensions"]
                self.assertEqual(model["id"], NAME)

                def omit(doc):
                    doc[side]["semanticExtensions"] = []
                    doc["semanticExtensions"] = []
                    doc["targetCompatibility"]["statements"] = "target-independent"

                edit(path, "contract.json", omit)
                schema.check(json.loads((path / "contract.json").read_bytes()), "ComparisonContract/v3")
                rebuild(path)
                reason = "contract." + side + ".semanticExtensions.*missing semantic dependency"
                with self.assertRaisesRegex(proof.Rejected, reason):
                    region_replay.strict(path)

                local, = out.glob("evidence/*-min16")
                edit(local, "regions.json", lambda d: d["regions"][0][side]["semanticExtensions"].clear())
                rebuild(local)
                with self.assertRaisesRegex(proof.Rejected, "regions.*" + side + ".semanticExtensions"):
                    region_replay.strict(local)
