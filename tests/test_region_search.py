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

