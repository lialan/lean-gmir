"""Search must never consult concrete trial inputs, even through old helper calls."""
import ast
from pathlib import Path
import unittest


def forbidden(text, names):
    tree = ast.parse(text)
    used = {n.name for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.alias))}
    used.update(n.id for n in ast.walk(tree) if isinstance(n, ast.Name))
    used.update(n.attr for n in ast.walk(tree) if isinstance(n, ast.Attribute))
    used.update(n.module for n in ast.walk(tree) if isinstance(n, ast.ImportFrom))
    return used & (names | {"random", "getrandbits", "randrange"})


class Removed(unittest.TestCase):
    def test_injected_calls_are_detected(self):
        self.assertEqual(forbidden("from region_choice import sampled as f\nf()", {"sampled"}), {"sampled"})
        self.assertEqual(forbidden("class Extremes: pass", {"Extremes"}), {"Extremes"})
        self.assertEqual(forbidden("module.entry_states()", {"entry_states"}), {"entry_states"})
        self.assertEqual(forbidden("from random import Random as R\nR()", set()), {"random"})

    def test_no_trial_entry_points(self):
        retired = {
            "region_choice": {"sampled", "entry_states", "find_refutation", "refutation"},
            "region_plan": {"draw", "special", "random", "VECTORS"},
            "region_float_search": {"find_refutation", "special", "fusion_entries", "corner", "square", "Extremes", "exceptional"},
            "region_cycle": {"run", "stalled", "find", "witness", "SPAN", "ROWS", "scaled", "wide_product"},
            "region_memory_search": {"few", "entries", "shifted", "grant", "SAMPLES", "CLOSE", "NEAR"},
            "float_choice": {"TRIES", "SIGNS", "PICKS", "score", "distance", "profile"},
        }
        for module in ("region_facts", "region_compose", "region_rank", "region_invariants", "region_memory_facts",
                       "region_load_search", "region_free_search", "region_flow_search", "region_alias_search",
                       "region_bulk_search", "region_weave_search", "region_summary", "region_unread"):
            retired[module] = set()
        for module in ("region_float_search", "region_memory_search", "region_free_search"):
            retired[module].add("evaluate")
        for module, names in retired.items():
            path = Path(__file__).resolve().parents[1] / "integration" / (module + ".py")
            with self.subTest(module=module):
                text = path.read_text()
                self.assertFalse(forbidden(text, names))
                if module == "region_memory_search":
                    tree = ast.parse(text)
                    self.assertFalse(any(isinstance(n, ast.FunctionDef) and n.name == "kind" or
                                         isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "kind"
                                         for n in ast.walk(tree)))


class Kernel(unittest.TestCase):
    def test_sat_requires_the_function_range(self):
        import region_cycle
        import test_fixed_point
        from test_symbolic import BUDGET, pair as project_pair

        suite = test_fixed_point.Production
        name = "smulfix_1_back"
        graphs, request = project_pair([suite.MODULE({name: body}) for body in suite.CASES.build()[name][:2]], name)
        import region_program
        from test_worker import explicit
        from unittest.mock import patch

        def checked(graphs, inputs, ends, contract):
            with explicit(inputs):
                return region_program.check_refutation(graphs, inputs, ends, contract)

        with patch.object(region_cycle, "check_refutation", checked):
            result = region_cycle.refute_integer(graphs, request, budget=BUDGET)
        self.assertEqual(result["status"], "candidate", result)
        self.assertIn("ChoiceProgram.RefutedInRange", result["facts"]["theorem"])
