"""The static part of the hand-over package (region-core/scripts/handover.py).

The script names theorems and source lines. A change of a proof can move or
remove them, and then the script stops before it makes an evidence bundle.
These tests run each part that reads the sources. They do not run the pipeline.
"""
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "region-core/scripts"))

import handover  # noqa: E402

BEHAVIOR = "region-core/lean/RegionCore/Behavior.lean"
SLOTS = "tests/RegionMutableSlots.lean"


def source(path, line):
    return (ROOT / path).read_text().splitlines()[int(line) - 1]


def body(path, name):
    """The text of one theorem, up to the next blank line."""
    text = (ROOT / path).read_text()
    return re.search(rf"^theorem {re.escape(name)} .*?(?=^$)", text, re.M | re.S)[0]


class Handover(unittest.TestCase):
    def test_adapters_name_the_theorems_that_the_proofs_use(self):
        gmir, slots, shared, pointers = handover.adapters()
        self.assertEqual(shared, "RegionCore.returns_of_lockstep")
        # GMIR: the contract theorem, which gets its return clause from the shared theorem.
        self.assertIn("applies `RegionCore.behaviorRefines_of_lockstep`", gmir)
        line = source("GMIR/Simulation.lean", re.search(r"\(`GMIR/Simulation\.lean:(\d+)`\) applies", gmir)[1])
        self.assertIn("refine behaviorRefines_of_lockstep", line)
        self.assertIn(line, body("GMIR/Simulation.lean", "Program.refines_of_blocks"))
        for name in ("returns_of_lockstep", "diverges_of_lockstep"):
            line = source(BEHAVIOR, re.search(rf"`RegionCore\.{name}` \(`{BEHAVIOR}:(\d+)`\)", gmir)[1])
            self.assertIn(f"refine {name}", line)
            self.assertIn(line, body(BEHAVIOR, "behaviorRefines_of_lockstep"))
        # The slot machine: the shared theorem directly, and the return clause only.
        line = source(SLOTS, re.search(rf"`slot_lockstep` \(`{SLOTS}:(\d+)`\)", slots)[1])
        self.assertIn("refine returns_of_lockstep", line)
        self.assertIn("FunctionRefines countMask.machine", body(SLOTS, "count_mask_slots"))
        self.assertIn("It is not the complete contract", slots)
        self.assertIn(BEHAVIOR, pointers)
        for path in pointers:
            self.assertTrue((ROOT / path).is_file(), path)

    def test_each_entry_point_is_at_its_line(self):
        text, missing = handover.entry_points()
        self.assertEqual(missing, [])
        found = re.findall(r"^\| `([\w.]+)` \| `([^`:]+):(\d+)` \| `(.*?)` \|", text, re.M)
        self.assertEqual(len(found), len(handover.RC_ENTRY) + len(handover.GMIR_ENTRY))
        for name, path, line, first in found:
            self.assertEqual(source(path, line).strip(), first)
            self.assertIn(name.rsplit(".", 1)[1], first)
        self.assertIn("RegionCore.BehaviorRefines", [name for name, *_ in found])

    def test_static_documents_are_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            out, missing = Path(tmp), []
            shared, _ = handover.write_static(out, "0" * 40, missing)
            self.assertEqual(missing, [])
            self.assertEqual((out / "lean/RegionCore/Behavior.lean").read_bytes(), (ROOT / BEHAVIOR).read_bytes())
            row = dict(claim=dict(status="PROVED", conclusion=handover.DEFAULT), evidence="run/evidence/x",
                       replay=dict(result="ACCEPTED", function=dict(status="PROVED")), matches=True)
            handover.readme(out, "0" * 40, shared, {"proved-default": row})
            self.assertIn("RegionCore.BehaviorRefines", (out / "README.md").read_text())
            names = {str(p.relative_to(out)) for p in out.rglob("*") if p.is_file()}
            self.assertLessEqual({"README.md", "B01-B08.md", "adapters/gmir.md", "adapters/slot-machine.md",
                                  "lean/ENTRY_POINTS.md", "lean/RegionCore.lean"}, names)
            for p in (out / "schema").glob("*.json"):
                json.loads(p.read_text())

    def test_a_missing_anchor_stops_the_script(self):
        with self.assertRaisesRegex(handover.Failed, "anchor not found"):
            handover.line_of("GMIR/Simulation.lean", r"refine no_such_theorem")


if __name__ == "__main__":
    unittest.main()
