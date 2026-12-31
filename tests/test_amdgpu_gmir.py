"""Phase 2.11 B. Requirements of original GMIR, before any checked target lowering."""
import unittest

from test_regions import gmir
from test_smin3 import FIXTURE

NAME = "amdgpu-gmir-v1"
OP = "G_AMDGPU_SMIN3"


class Registry(unittest.TestCase):

    def test_closed(self):
        """B05, B12. A request cannot name an extension of the semantics."""
        rejected = gmir("diff", FIXTURE / "before.mir", FIXTURE / "after.mir", "--semantic-profile", NAME)
        self.assertEqual(rejected.returncode, 2)
        self.assertIn("unsupported semantic profile", rejected.stderr)
