"""Boundary tests for PR extraction and diagnostic replay."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import mir


class Boundaries(unittest.TestCase):
    def test_undefined_mask_and_index(self):
        for op, returns in [("G_EXTRACT_VECTOR_ELT %v, %i", "i8"),
                            ("G_INSERT_VECTOR_ELT %v, %x, %i", "<2 x i8>"),
                            ("G_SHUFFLE_VECTOR %v, %v, shufflemask(1, undef)", "<2 x i8>")]:
            line = f"%r:_({returns}) = {op}\nret %r\n"
            text = "inputs %v:_(<2 x i8>), %i:_(i32), %x:_(i8)\n" + line + "=>\n" + line
            dag = mir.read_rewrite(text)[1]
            from catalog import bits
            from tests.test_worker import evaluate
            result = evaluate(dag, [[bits(w, n) for n in (x, 0, 0)] for w, x in ((8, 1), (8, 2), (32, 2), (8, 5))])
            expected = ["02", "poison"] if "undef" in op else ["poison"] * (2 if "<2" in returns else 1)
            self.assertEqual(result["outputs"], [[x, x] for x in expected])
            if "undef" in op:
                with self.assertRaises(ValueError):
                    mir.read_rewrite(text.replace("undef", "4"))
