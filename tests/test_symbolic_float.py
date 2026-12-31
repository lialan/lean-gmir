"""Kernel checks for floating-point constraint generation."""
import unittest

import region_fixtures as fx
import region_program as rp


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
