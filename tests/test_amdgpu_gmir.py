"""Phase 2.11 B. Requirements of original GMIR, before any checked target lowering."""
import tempfile
from pathlib import Path
import unittest

import region_fixtures as fx
import families
import family
from region_core import profiles
from test_families import python
from test_regions import gmir
from test_smin3 import FIXTURE

NAME = "amdgpu-gmir-v1"
OP = "G_AMDGPU_SMIN3"


class Registry(unittest.TestCase):

    def test_closed(self):
        """B05, B12. No external model, environment setting or profile request adds a declaration."""
        with self.assertRaisesRegex(family.Invalid, "unknown extension"):
            families.extension("unreviewed")
        self.assertEqual(profiles.REQUESTS, ("auto", "gmir-v1", "gmir-to-machine", "machine"))
        rejected = gmir("diff", FIXTURE / "before.mir", FIXTURE / "after.mir", "--semantic-profile", NAME)
        self.assertEqual(rejected.returncode, 2)
        self.assertIn("invalid choice", rejected.stderr)
        with tempfile.TemporaryDirectory() as tmp:
            outside = Path(tmp) / "unreviewed.py"
            outside.write_text("raise SystemExit('external semantics loaded')\n")
            run = python(fx.ROOT, "import families; print(*families.TABLES['extensions'])",
                         GMIR_EXTENSIONS=str(outside), GMIR_SEMANTIC_PROFILE="unreviewed")
            self.assertEqual((run.returncode, run.stdout.strip()), (0, NAME), run.stderr)
