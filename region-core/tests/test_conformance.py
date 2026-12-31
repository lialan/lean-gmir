"""B01 to B08, E12 to E16 and SA01 to SA07 on saved graphs."""
import json
import subprocess
import sys
import unittest

from support import CORE
import cases


class Files(unittest.TestCase):
    def test_saved_form(self):
        for name, doc in cases.documents():
            with self.subTest(name=name):
                self.assertEqual(json.loads((cases.ROOT / name).read_text()), doc, "run conformance/cases.py")


class Alignment(unittest.TestCase):
    def isolated(self, code):
        return subprocess.run([sys.executable, "-S", "-I", "-c", code, str(CORE / "python")], capture_output=True,
                              text=True, check=True).stdout.strip()

    def test_e23_imports(self):
        for name, others in (("alignment", ("discovery", "planner")), ("discovery", ("alignment", "planner")),
                             ("graph.model", ("alignment", "discovery", "planner", "closure"))):
            code = (f"import sys; sys.path.insert(0, sys.argv[1]); import region_core.{name}; "
                    f"print([m for m in sys.modules if m.startswith({tuple('region_core.' + o for o in others)!r}) or "
                    "'integration' in str(getattr(sys.modules[m], '__file__', ''))])")
            self.assertEqual(self.isolated(code), "[]")

if __name__ == "__main__":
    unittest.main()
