"""The outputs of two real passes and the demonstration pairs, with their verdicts and strict replay."""
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import float_targets
import float_verdicts
import legal_mir
from native_report import Limit, at_limit
from test_float_inventory import compiler, need


# Known limits (docs/supported.md): pairs of the demonstrations that must have the verdict of the inventory and have none.
LIMITS = {"fuse_witness": Limit("PROVED", "UNKNOWN", "no proof, and no counterexample because the flag contract of G_FADD permits a fusion "
                                "with a constant product"),
          "fuse_load_f32_f16": Limit("PROVED", "UNSUPPORTED", "unsupported G_FPEXT")}


@fx.real_library_check
class Production(unittest.TestCase):
    def test_passes_and_demonstrations(self):
        frozen = json.loads((fx.ROOT / "tests/data/float-targets.json").read_bytes())
        # 29D11.other_target stays in the inventory. Only AMDGPU is a regression target.
        for tag in ("arm", "arm-wrong"):
            self.assertEqual(set(frozen["expected"][tag]), {"arm"})
            for side in ("before", "after"):
                self.assertRegex(frozen["files"][f"{tag}.{side}.mir"], r"^[0-9a-f]{64}$")
        # The inventory checks a rebuilt compiler against the complete frozen captures.
        self.assertEqual(compiler(), need(os.environ.get("GMIR_TEST_FLOAT_LLC"), "GMIR_TEST_FLOAT_LLC"))
        llc = need(os.environ.get("GMIR_LLC"), "GMIR_LLC")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pairs = [*float_targets.targets(root), *float_targets.demonstrations()]
            self.assertCountEqual([x[0] for x in pairs], ["trip", "trip-wrong", "mad", "mad-wrong", "scalar", "joined"])
            for seed in ("trip.mir", "mad.mir"):
                self.assertEqual(float_targets.sha(root / seed), frozen["files"][seed])
                self.assertIsNone(legal_mir.errors(llc, (root / seed).read_text()))
            for tag, before, after, expected in pairs:
                with self.subTest(tag):
                    self.assertEqual(expected, frozen["expected"][tag])
                    for side, text in (("before", before), ("after", after)):
                        self.assertIsNone(legal_mir.errors(llc, text))
                        self.assertEqual(hashlib.sha256(text.encode()).hexdigest(), frozen["files"][f"{tag}.{side}.mir"])
                    rows, manifests = float_verdicts.run_legal(root / tag, (before, after))
                    self.assertEqual(rows.keys(), expected.keys())
                    self.assertEqual(len(manifests), len(expected))
                    replay = {m["name"]: m for m in manifests}
                    for name, verdict in expected.items():
                        row, again = rows[name], replay[name]
                        if name in LIMITS:
                            self.assertEqual((LIMITS[name].wanted, row["direction"]), (verdict, "new_refines_old"))
                            at_limit(self, row, LIMITS[name], again)
                            continue
                        self.assertEqual((row["scope"], row["direction"]), ("Function", "new_refines_old"))
                        self.assertEqual((row["status"], row["function"]["status"]), (verdict, verdict))
                        self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                         ("ACCEPTED", verdict, verdict))
                        self.assertTrue(row["function"]["theorem"])
                        self.assertEqual(row["function"]["axioms"], float_verdicts.AXIOMS)
                        self.assertEqual(row["function"]["theorem"], again["function"]["theorem"])
                        self.assertEqual(row["function"].get("inputs"), again["function"].get("inputs"))
                        self.assertEqual(row.get("assumptions"), again["function"].get("assumptions"))
