from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from clients import dependencies, paths


class Clients(unittest.TestCase):
    def test_transitive_imports(self):
        graph = {
            "cli": dependencies("from girs import known, joint as j"),
            "girs.known": dependencies("from . import check, joint"),
            "girs.joint": dependencies("def verify():\n    from .check import prove"),
            "girs.check": dependencies("from . import known\nimport z3.z3 as api"),
            "other": dependencies("import girs.known as k"),
            "cycle": dependencies("import cycle"),
            "unrelated": dependencies("from z3_extra import z3"),
        }
        routes = paths(graph)
        self.assertEqual(routes["cli"], ["cli", "girs.joint", "girs.check", "z3"])
        self.assertEqual(routes["other"], ["other", "girs.known", "girs.check", "z3"])
        self.assertNotIn("cycle", routes)
        self.assertNotIn("unrelated", routes)

    def test_solver_submodules(self):
        for stmt in ("from z3 import Solver", "import sys, z3", "from z3.z3 import X"):
            self.assertEqual(paths({"client": dependencies(stmt)}), {"client":["client","z3"]})
