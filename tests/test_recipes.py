from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import literal
from recipes import OPS, statements, verify


class Recipes(unittest.TestCase):
    def test_closed(self):
        a, b = literal(8,-1), literal(8,1)
        recipes = [(("G_ZEXT",16,[a]),None),
                   (("G_ADD",8,[a,b]),8),
                   (("G_ASHR",8,[a,("G_ADD",8,[b,b])]),None)]
        recipes.extend(((op,8,[a,b]),None) for op in sorted(OPS - {"G_ZEXT"}))
        proofs = verify(recipes)
        self.assertEqual([p["dag"]["outputs"][0][0][2] for p in proofs[:3]], ["00ff","00","ff"])

    def test_invalid(self):
        a, b = literal(8,-1), literal(8,1)
        for expr, w in [(("G_SHL",8,[b,a]),None), (("G_ZEXT",16,[a]),8),
                        (("G_ADD",8,[["in",0,8],b]),None),
                        (("G_MUL",8,[literal(16,0),b]),None),
                        (("G_FDIV",8,[a,b]),None),
                        (("G_ADD",16,[literal(16,255),literal(16,1)]),8)]:
            with self.assertRaises(ValueError):
                list(statements([(expr,w)]))
