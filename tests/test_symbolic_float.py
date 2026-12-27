"""Kernel checks for floating-point constraint generation."""
import unittest
from unittest.mock import patch

import region_fixtures as fx
import region_program as rp
import region_float_search
import symbolic_float


class FloatSearch(unittest.TestCase):
    def test_overflow_cancellation(self):
        """Format-level satisfiability with direct operands, independent of MIR lowering."""
        from types import SimpleNamespace
        from float_format import FORMATS
        from symbolic_bits import Circuit
        from symbolic_float_arith import arithmetic, inf
        from symbolic_ops import Value

        for f in FORMATS.values():
            with self.subTest(format=f.name):
                c = Circuit()
                x, y, z = (c.word(f.width) for _ in range(3))
                entry = {(f.width, k): Value(word) for k, word in enumerate((x, y, z))}
                fused = ("wide", "fma", f.name, f.width, 3, 0, 1, 2)
                mul = ("arith", "mul", f.name, f.width, 3, 0, 1)
                left = SimpleNamespace(blocks=[([fused], None)])
                right = SimpleNamespace(blocks=[([mul], None)])
                prefer = symbolic_float.overflow_cancellation(c, left, right, entry)
                self.assertTrue(prefer)
                bad_mul, product = arithmetic(c, f, "mul", x, y)
                bad_fma, result = arithmetic(c, f, "fma", x, y, z)
                # Require the preference itself, so an unrestricted retry cannot hide a miss.
                goal = c.all([*prefer, -bad_mul, inf(c, f, product), -bad_fma, -inf(c, f, result)])
                self.assertIsNotNone(c.solve(goal, 50000))

    def test_truncated_overflow_preference(self):
        """Require the preferred branch of the actual function separation query."""
        from float_minmax_cases import texts
        from symbolic_bits import Circuit
        from test_region_fused import CASES
        from test_symbolic import pair

        solve = Circuit.solve

        def preferred(c, goal, budget, *, prefer=()):
            self.assertTrue(prefer)
            return solve(c, c.all([goal, *prefer]), budget)

        for name in ("fuse_f16", "split_f16", "fuse_bf16", "split_bf16"):
            with self.subTest(name), patch.object(Circuit, "solve", preferred):
                graphs, contract = pair(texts({name: CASES[name]}), name)
                self.assertEqual([x["type"] for x in contract["entry"]["inputs"]], ["i32"] * 3)
                for graph in graphs.values():
                    self.assertEqual(sum(i["opKey"] == "G_TRUNC" for i in graph["instrs"]), 3)
                result = symbolic_float.propose(rp.programs(graphs), contract, 50000)
                self.assertEqual(result["status"], "candidate", result)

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
        from test_symbolic import pair as project_pair
        _, left, right, *_ = CASES["split"]
        for expected, bodies in (("candidate", (left, right)), ("none", (right, left))):
            pair, rules = project_pair([fx.module({"f": body}) for body in bodies])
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
        import os
        from pathlib import Path
        import re
        import subprocess
        import tempfile
        from slots import each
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
            for order, big in (("LE", False), ("BE", True)):
                body = networks.source(*networks.whole_memory(big=big))
                parts.append(("WholeMemory" + order, "import GMIR.MemoryRefute\n" + body))
            check(base)
            for op in ("add", "sub", "mul", "div", "root"):
                parts.append((op, networks.source(*networks.arithmetic(op))))
            for name, c, body in (*networks.conversions(), *networks.sites(), *networks.choices()):
                parts.append((name, networks.source(c, body)))
            each(check, parts)
            check(join)
