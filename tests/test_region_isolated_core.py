"""The Lean package `RegionCore` builds and passes its audit alone, in an empty directory."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "region-core/scripts/isolated_core_build.py"


def isolated(tmp, *extra):
    out = Path(tmp) / "record.json"
    run = subprocess.run([sys.executable, "-S", str(SCRIPT), "--work", str(Path(tmp) / "work"),
                          "--out", str(out), *extra], cwd=ROOT, capture_output=True, text=True)
    record = json.loads(out.read_text()) if out.exists() else None
    return run, record


class IsolatedCore(unittest.TestCase):
    @real_library_check
    def test_builds_and_passes_audit_alone(self):
        with tempfile.TemporaryDirectory() as tmp:
            run, record = isolated(tmp)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertEqual(record["verdict"], "pass")
            self.assertEqual(record["externalDependencies"], [])
            paths = [f["path"] for f in record["files"]]
            self.assertIn("RegionCore.lean", paths)
            self.assertFalse([p for p in paths if p.split("/")[0] in ("GMIR", "AMDGCN", "integration")
                              or p.startswith("Main")], paths)
            self.assertEqual((record["build"]["exit"], record["leanchecker"]["exit"]), (0, 0))
            tests = {t["file"] for t in record["tests"]}
            self.assertTrue({"tests/RegionLoop.lean", "tests/RegionRelation.lean",
                             "tests/RegionDiscoveryGiven.lean", "tests/RegionGaps.lean"} <= tests, tests)
            for t in record["tests"]:
                self.assertTrue(t["ok"] and t["results"] == t["printAxioms"] > 0, t["file"])

    def test_injected_gmir_import_fails_the_scan(self):
        self.assertTrue((ROOT / "GMIR/Program.lean").exists())
        with tempfile.TemporaryDirectory() as tmp:
            run, record = isolated(tmp, "--inject-import", "GMIR.Program")
            self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
            self.assertEqual((record["verdict"], record["failedStep"]), ("fail", "import-scan"))
            self.assertEqual(record["importScan"]["outside"],
                             [{"file": "RegionCore/Coverage.lean", "module": "GMIR.Program"}])
            self.assertIsNone(record["build"])


if __name__ == "__main__":
    unittest.main()
