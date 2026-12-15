from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from catalog import literal
from recipe_emit import emit, ir, prove_all, symbolic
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

    def test_symbolic(self):
        self.assertEqual(OPS, set(ir.RECIPE_OPS) | {"G_ZEXT"})
        a, b = ("var",0), ("var",1)
        widths = {8:8, 16:16, 128:128}
        jobs = []
        for op in sorted(OPS):
            expr = (op,16,a) if op == "G_ZEXT" else (op,8,a,b)
            jobs.append(symbolic(expr,[8,8],[0,1],widths,len(jobs)))
        expr = ("G_ASHR",16,a,("G_ADD",128,b,b))
        jobs.append(symbolic(expr,[16,128],[0,1],widths,len(jobs),amount=8))
        shared = ("G_ADD",16,expr,expr)
        jobs.append(symbolic(shared,[16,128],[0,1],widths,len(jobs)))
        prove_all(jobs)

    def test_emission(self):
        a, b = ("var",0), ("var",1)
        args = [8,16], [0,1], {8:8, 16:16}, 0
        for wrong in ("(C0 + C1)", "(C1 - C0)"):
            with patch.object(emit, "_cpp_const", return_value=wrong):
                with self.assertRaisesRegex(ValueError, "APInt expression"):
                    symbolic(("G_SUB",8,a,b),[8,8],[0,1],{8:8},0)
        expr = ("G_SHL",8,a,b)
        for wrong in ([], ["C1.ult(16)"], ["C0.shl(C1).ult(8)", "C1.ult(8)"]):
            with patch.object(emit, "_cpp_recipe_checks", return_value=wrong):
                with self.assertRaisesRegex(ValueError, "shift checks"):
                    symbolic(expr,*args,amount=8)
        with self.assertRaisesRegex(ValueError, "unbound constant"):
            symbolic(expr,[8,16],[0],{8:8,16:16},0)
