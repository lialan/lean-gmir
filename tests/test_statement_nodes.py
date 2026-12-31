"""Deterministic statement numbering and the proof references that use it."""
import unittest

import region_fixtures  # noqa: F401 (sets the module path)
import proof
from worker import call


class Statements(unittest.TestCase):
    def test_registry_order(self):
        for i, dag in enumerate(call("capabilities", [])["checked"]):
            self.assertEqual(proof.direct([], dag), {"registry": i})
