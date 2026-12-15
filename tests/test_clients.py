from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from clients import ROLES, dependencies, dispositions, paths, references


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

    def test_lazy_uses(self):
        source = """from . import oracle as z3
x = z3.BoolVal(False)
class Encoder:
    def run(self):
        # z3 is loaded twice on the next line.
        return z3.And(x, z3.Not(x))
message = 'z3.Not'
"""
        self.assertEqual(references(source), [[2,"<module>"], [6,"Encoder.run"], [6,"Encoder.run"]])
        graph = {"girs.fp": dependencies(source), "girs.oracle": dependencies("import z3")}
        self.assertEqual(paths(graph)["girs.fp"], ["girs.fp","girs.oracle","z3"])

    def test_dispositions(self):
        sources = {n + ".py" for names, *_ in ROLES.values() for n in names.split()}
        data = dict(sources=sources, direct=["oracle.py"], lazy=["fp.py"])
        rows = dispositions(data)
        self.assertEqual(len(rows), 18)
        for role, row in rows.items():
            self.assertTrue(row["unresolved"])
            if role != "projections":
                self.assertTrue((Path(__file__).resolve().parents[1] / row["regression"]).is_file())
        for key in ("direct", "lazy"):
            with self.assertRaisesRegex(ValueError, "unclassified"):
                dispositions({**data, key:["unmapped.py"]})
        with self.assertRaisesRegex(ValueError, "missing client"):
            dispositions(dict(data, sources=sources - {"synth.py"}))

    def test_solver_submodules(self):
        for stmt in ("from z3 import Solver", "import sys, z3", "from z3.z3 import X"):
            self.assertEqual(paths({"client": dependencies(stmt)}), {"client":["client","z3"]})
