"""The fixed-point operations in the program models (Phase 2.7, 27B05 to 27B07).

`Production` and
`Rounding` run the pairs of `fixed_cases.build` and rounding_cases.py through `gmir diff` and strict replay. `Standalone`
checks the range that a rewrite without a function needs.
"""
import hashlib
import json
from pathlib import Path
import re
import tempfile
import unittest

import region_fixtures as fx
import fixed_cases
import legal_pairs
import rounding_cases
import test_flags
from test_fields import SHARDS
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check
from test_regions import gmir
CHOICES = fixed_cases.choices()
NAMES = [f"G_{sign}{op}FIX{sat}" for sat in ("", "SAT") for op in ("MUL", "DIV") for sign in "SU"]


class Choices(unittest.TestCase):
    def test_there_is_a_wrong_and_a_correct_pair_for_each_operation(self):
        for name in NAMES:
            found = {expected for source, target, expected in CHOICES.values()
                     if any(re.search(name + " %", x) for x in source)}
            self.assertEqual(found, {True, False}, name)


@real_library_check
class Production(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = fixed_cases
    SHARDS = SHARDS


class Standalone(unittest.TestCase):
    """A standalone rewrite of a quotient without saturation. No function shows that the quotient fits, so its form must."""

    @staticmethod
    def files():
        """name: a text that a complete lowering theorem covers, but some quotient does not fit."""
        def example(name):
            return (fx.ROOT / "examples" / (name + ".mir")).read_text()
        out = {"scale_15": example("sdivfix16").replace("DIVFIXSAT", "DIVFIX").replace("G_TRUNC_SSAT_S", "G_TRUNC")}
        for name in ("sdivfix", "sdivfix-zero"):
            text = example(name)
            out[name] = "".join(s for s in text.splitlines(True) if "G_AND %x" not in s).replace("%v", "%x")
        # One bit more than the largest mask, one bit more in the dividend, and the reduced divisor -1.
        out["mask"] = example("sdivfix").replace("8388607", "16777215")
        out["sext"] = example("sdivfix-sext").replace("%x, 16", "%x, 24")
        out["constant"] = example("sdivfix-constant").replace("i32 768", "i32 -256").replace("i32 3", "i32 -1")
        return out

    @real_library_check
    def test_an_old_certificate_without_a_range_is_rejected(self):
        """The commands refuse the text, and replay refuses a certificate with the theorem that has the range as its premise."""
        text = self.files()["scale_15"]
        with tempfile.TemporaryDirectory() as tmp:
            path, cert = Path(tmp) / "a.mir", Path(tmp) / "a.gmir"
            path.write_text(text)
            for command in ("prove", "verify", "export-lean"):
                run = gmir(command, path)
                self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
                self.assertIn("unspecified-result", run.stdout)
            good = gmir("prove", fx.ROOT / "examples/sdivfix16.mir", "--certificate", cert)
            self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
            self.assertEqual(gmir("replay", cert).returncode, 0)
            package = json.loads(cert.read_bytes())
            package |= dict(rewrite=text, rewriteHash=hashlib.sha256(text.encode()).hexdigest())
            cert.write_text(json.dumps(package, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")
            run = gmir("replay", cert, "--rewrite", path)
            self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
            self.assertIn("unspecified-result", run.stdout)


@real_library_check
class Rounding(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    """27B05 to 27B07 for inexact results. Each verdict is about the complete set of permitted results."""
    CASES = rounding_cases
    SHARDS = 6


if __name__ == "__main__":
    unittest.main()
