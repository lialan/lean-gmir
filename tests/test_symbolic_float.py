"""Kernel checks for floating-point constraint generation."""
import unittest
from unittest.mock import patch

import region_fixtures as fx
import region_program as rp
import region_float_search
from region_core import contract
from region_replay import project, semantic_profile
import symbolic_float


class FloatSearch(unittest.TestCase):
    def test_search_review_regressions(self):
        from symbolic_float_cases import additional, check

        cases = list(additional())
        self.assertEqual(len(set(cases)), 30)
        for task in cases:
            with self.subTest(test=task[0], case=task[1]):
                result = check(task)
                self.assertEqual(result["new_verdict"], "REFUTED", result)
                self.assertTrue(result["theorem"])

    def test_shared_result(self):
        from test_region_float import CASES
        _, left, right, *_ = CASES["split"]
        for expected, bodies in (("candidate", (left, right)), ("none", (right, left))):
            rows = [project(fx.module({"f": body}), "f", side)
                    for side, body in zip(("old", "new"), bodies)]
            graphs = [row[2] for row in rows]
            rules = contract.build(*graphs, [r[1] for r in rows], semantic_profile(*graphs))
            pair = dict(old=graphs[0].doc, new=graphs[1].doc)
            result = symbolic_float.refute(pair, rules, budget=50000)
            self.assertEqual(result["status"], expected, result)
            if expected == "candidate":
                self.assertIn("FPProgram.Refuted", result["facts"]["theorem"])
                self.assertLessEqual(set(result["facts"]["axioms"]), set(rp.AXIOMS))

    @fx.real_library_check
    def test_search_hook(self):
        from symbolic_bits import Limit, Unsupported
        from symbolic_float_cases import pair
        from test_region_arith import CASES
        graphs, rules = pair("test_region_arith", "sum_is_difference", CASES["sum_is_difference"])
        programs = rp.programs(graphs)
        args = programs["old"], programs["new"], [(x["location"], rp.width(x["type"]))
                                                  for x in rules["entry"]["inputs"]]
        given, ends = region_float_search.refute_constants(*args, rp.admissible(rules))
        facts = rp.check_refutation(graphs, given, ends, rules)
        self.assertIn("FPProgram.Refuted", facts["theorem"])
        for failure in (Limit, Unsupported):
            with patch.object(symbolic_float, "solve", side_effect=failure("injected")):
                self.assertIsNone(region_float_search.refute_constants(*args))
        with patch.object(rp, "check_refutation", side_effect=rp.Rejected("injected")):
            result = symbolic_float.refute(graphs, rules, budget=50000)
            self.assertEqual(result, dict(status="unsupported", reason="checker rejection: injected"))


class Networks(unittest.TestCase):
    def test_kernel(self):
        from concurrent.futures import ThreadPoolExecutor
        import os
        from pathlib import Path
        import re
        import subprocess
        import tempfile
        import symbolic_float_encoding as networks

        with tempfile.TemporaryDirectory(dir=fx.ROOT / ".lake/build") as directory:
            root = Path(directory)
            env = dict(os.environ, LEAN_PATH=str(root))

            def check(item):
                name, text = item
                path = root / (name + ".lean")
                path.write_text(text)
                run = subprocess.run(["lake", "env", "lean", "-R", root, "-o", path.with_suffix(".olean"), path],
                                     cwd=fx.ROOT, env=env, text=True, capture_output=True, timeout=300)
                self.assertEqual(run.returncode, 0, name + run.stdout + run.stderr)
                if name != "Fused":
                    report = re.search(r"'network\d*' depends on axioms: \[([^\]]*)\]", run.stdout)
                    self.assertIsNotNone(report, name + run.stdout)
                    self.assertLessEqual(set(report[1].split(", ")), set(rp.AXIOMS))

            base, *parts, join = networks.fused_modules()
            parts.append(("BFloatFused", networks.source(*networks.bfloat_fused())))
            parts.append(("WholeMemory", "import GMIR.MemoryRefute\n" + networks.source(*networks.whole_memory())))
            check(base)
            for op in ("add", "sub", "mul", "div", "root"):
                parts.append((op, networks.source(*networks.arithmetic(op))))
            for name, c, body in (*networks.conversions(), *networks.sites(), *networks.choices()):
                parts.append((name, networks.source(c, body)))
            with ThreadPoolExecutor(max_workers=5) as pool:
                list(pool.map(check, parts))
            check(join)
