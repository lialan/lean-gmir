"""Install and upgrade the pinned consumer using only the local Git objects."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class Setup(unittest.TestCase):
    def test_upgrade_and_repeat(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            scripts = work / "integration"
            scripts.mkdir()
            shutil.copy(ROOT / "integration/setup.sh", scripts)
            patches = sorted((ROOT / "integration").glob("*.patch"))
            boundary = patches.index(ROOT / "integration/15-oracle.patch")
            for patch in patches[:boundary]:
                shutil.copy(patch, scripts)

            def setup(*args, ok=True):
                result = subprocess.run(["bash", "integration/setup.sh", *args], cwd=work,
                                        capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode == 0, ok, result.stderr)

            setup(ROOT / ".consumer")
            setup("--check")
            for patch in patches[boundary:]:
                shutil.copy(patch, scripts)
            setup("--check", ok=False)
            tool = work / ".consumer/tools/gisel-rule-synth"
            source = tool / "gi-rule-synth.py"
            original = source.read_bytes()
            source.write_bytes(original + b"# local edit\n")
            oracle = tool / "girs/oracle.py"
            before = oracle.read_bytes()
            setup(ok=False)
            self.assertEqual(source.read_bytes(), original + b"# local edit\n")
            self.assertEqual(oracle.read_bytes(), before)
            source.write_bytes(original)
            setup()
            self.assertNotEqual(oracle.read_bytes(), before)
            setup("--check")
            setup()
            setup("--check")
