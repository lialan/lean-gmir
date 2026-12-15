from copy import deepcopy
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from ordinary_check import TOOL, check, pinned, render


class OrdinaryCheck(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db = pinned(TOOL / "rules.json")
        cls.profiles = {t: pinned(TOOL / f"targets/{t}.json") for t in ("AMDGPU", "AArch64")}

    def test_profiles(self):
        with self.assertRaisesRegex(ValueError, "missing target"):
            render(self.db, {"AMDGPU": self.profiles["AMDGPU"]})
        for key in ("order", "revisions"):
            profiles = deepcopy(self.profiles)
            baseline = profiles["AMDGPU"]["baseline"]
            if key == "order":
                baseline[key].append(baseline[key][0])
            else:
                baseline[key][baseline["order"][0]] = "stale"
            with self.assertRaisesRegex(ValueError, "order|content"):
                render(self.db, profiles)

    @patch("ordinary_check.report")
    def test_changed_generation(self, replay):
        with patch("ordinary_check.render", return_value=("forged", "")):
            with self.assertRaisesRegex(ValueError, "ordinary emission"):
                check()
        replay.assert_called_once_with(check=True)
        replay.side_effect = ValueError("missing schedule")
        with patch("ordinary_check.render") as generate:
            with self.assertRaisesRegex(ValueError, "missing schedule"):
                check()
            generate.assert_not_called()

    @patch("ordinary_check.report")
    def test_refresh_publication(self, replay):
        with TemporaryDirectory() as tmp, patch("coverage_report.OUT", Path(tmp)):
            path = Path(tmp) / "inventory.json"
            path.write_bytes(b"previous")
            replay.side_effect = ValueError("missing schedule")
            with self.assertRaisesRegex(ValueError, "missing schedule"):
                check(refresh=True)
            replay.assert_called_once_with(check=False)
            replay.side_effect = None
            replay.return_value = {"manifests": ["fresh"]}
            with patch("ordinary_check.render", return_value=("forged", "")):
                with self.assertRaisesRegex(ValueError, "ordinary emission"):
                    check(refresh=True)
            with patch("ordinary_check.check_catalog", side_effect=ValueError("bad recipe")):
                with self.assertRaisesRegex(ValueError, "bad recipe"):
                    check(refresh=True)
            self.assertEqual(path.read_bytes(), b"previous")
            with patch.object(Path, "replace", side_effect=OSError("interrupted")):
                with self.assertRaisesRegex(OSError, "interrupted"):
                    check(refresh=True)
            self.assertEqual(path.read_bytes(), b"previous")
            self.assertEqual(list(Path(tmp).iterdir()), [path])
            check(refresh=True)
            self.assertEqual(path.read_bytes(), b'{"manifests":["fresh"]}')

    def test_refresh_rejects_custom_paths(self):
        p = subprocess.run([sys.executable, "-S", TOOL / "gi-rule-synth.py",
                            "refresh-known", "--lean", "--db", "other"],
                           capture_output=True, text=True, timeout=10)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("without other options", p.stderr)

    def test_read_only(self):
        for option in (["--td", "other"], ["--profiles", "other"], ["--all-candidates"]):
            p = subprocess.run([sys.executable, "-S", TOOL / "gi-rule-synth.py",
                                "emit", "--lean-check", *option],
                               capture_output=True, text=True, timeout=10)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("without other options", p.stderr)
