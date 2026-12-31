"""Single-direction constraints and kernel verification on the original programs."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import native_report
import region_fixtures as fx
import region_memory
import region_pointer
import region_program
from region_core import contract
from region_replay import project, semantic_profile
import symbolic
import symbolic_encoding

BUDGET = 50000


def pair(texts, name="f", conclusion=contract.REFINES):
    sides = ("old", "new")
    projections = [project(text, name, side, other=lambda: other)
                   for text, other, side in zip(texts, texts[::-1], sides)]
    profiles = [p for _, p, _ in projections]
    old, new = [g for _, _, g in projections]
    rules = contract.build(old, new, profiles, semantic_profile(old, new), conclusion=conclusion,
                           memory=region_memory.contract(old.doc, new.doc, profiles),
                           placement=region_pointer.placement(old, new))
    return dict(old=old.doc, new=new.doc), rules


class Functions(unittest.TestCase):
    def test_hash_order(self):
        # Vary the Python hash order only. The SAT options and the MIR stay fixed.
        script = """from test_symbolic import BUDGET, FIXTURE, pair, symbolic
import json
texts = [(FIXTURE / f"{s}.mir").read_text() for s in ("before", "after")]
result = symbolic.refute(*pair(texts, "ushlsat_and_2"), budget=BUDGET)
result["facts"].pop("leanMs", None)
print(json.dumps(result, sort_keys=True))
"""
        def run(order):
            env = dict(os.environ, PYTHONPATH="tests", PYTHONHASHSEED=order)
            output = subprocess.check_output([sys.executable, "-B", "-S", "-c", script],
                                             env=env, cwd=fx.ROOT, text=True, timeout=300)
            return json.loads(output)

        first = run("1")
        self.assertEqual(first["status"], "candidate", first)
        self.assertEqual(first, run("77"))

    def test_large_source_product_does_not_start_lean(self):
        import region_cycle
        import test_scalar_pairs

        suite = test_scalar_pairs.Production
        name = "implicit_def"
        texts = [suite.MODULE({name: body}) for body in suite.CASES.build()[name][:2]]
        args = pair(texts, name)
        with patch.object(region_program, "check_refutation") as sat, patch.object(region_cycle, "check_refutation") as bdd:
            result = region_cycle.refute_integer(*args, budget=BUDGET)
            self.assertEqual(result["status"], "limit", result)
            self.assertIn("source choice enumeration limit", result["reason"])
            sat.assert_not_called()
            bdd.assert_not_called()

    def test_fixed_point_choice(self):
        import test_fixed_point

        suite = test_fixed_point.Production
        name = "smulfix_1"
        texts = [suite.MODULE({name: body}) for body in suite.CASES.build()[name][:2]]
        result = symbolic.refute(*pair(texts, name), budget=BUDGET)
        self.assertEqual(result["status"], "candidate", result)
        self.assertIn("ChoiceProgram.RefutedInRange", result["facts"]["theorem"])


def scalar(code):
    return code + """
$vgpr1 = COPY %r(i32)
S_ENDPGM 0, implicit $vgpr1"""


class Variants(unittest.TestCase):
    @fx.real_library_check
    def test_inactive_wide_anyext(self):
        from region_replay import strict
        from test_regions import gmir

        # The frozen byte is shared, so the sum is even. Extending poison adds no choices.
        old = scalar("""%one:_(i8) = G_CONSTANT i8 1
%nine:_(i8) = G_CONSTANT i8 9
%q:_(i8) = G_SHL %one, %nine
%u:_(i8) = G_FREEZE %q
%s:_(i8) = G_ADD %u, %u
%base:_(i16) = G_CONSTANT i16 1
%amount:_(i16) = G_CONSTANT i16 40
%p:_(i16) = G_SHL %base, %amount
%g:_(i32) = G_ANYEXT %p(i16)
%r:_(i32) = G_ZEXT %s(i8)""")
        new = scalar("%r:_(i32) = G_CONSTANT i32 1")
        with tempfile.TemporaryDirectory() as tmp:
            paths = [Path(tmp) / name for name in ("old.mir", "new.mir")]
            for path, body in zip(paths, (old, new), strict=True):
                path.write_text(fx.module({"f": body}))
            out = Path(tmp) / "out"
            run = gmir("diff", *paths, "--forward", "--output", out)
            native_report.completed(run)
            row = native_report.functions(out)["f"]
            self.assertEqual((row["status"], row["scope"]), ("REFUTED", "Function"), row)
            self.assertEqual(row["function"]["inputs"], {})
            replay = strict(out)
            self.assertEqual(replay["status"], "ACCEPTED")
            self.assertEqual(replay["manifests"][0]["function"]["status"], "REFUTED")


class Encoding(unittest.TestCase):
    def test_kernel(self):
        source = symbolic_encoding.source()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Networks.lean"
            path.write_text(source)
            run = subprocess.run(["lake", "env", "lean", str(path)], cwd=fx.ROOT,
                                 text=True, capture_output=True, timeout=300)
        self.assertEqual(run.returncode, 0, run.stderr + run.stdout)
        reports = re.findall(r"'network(\w+)' depends on axioms: \[([^\]]*)\]", run.stdout)
        self.assertEqual({i for i, _ in reports}, set(re.findall(r"#print axioms network(\w+)", source)))
        for _, names in reports:
            self.assertLessEqual(set(names.split(", ")), set(region_program.AXIOMS))
