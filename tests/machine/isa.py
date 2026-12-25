"""Read-only check of the pinned external proof libraries. Run from the project root."""
import os
from pathlib import Path
import subprocess
import unittest

PINS = {
    "lean-rj-isa": "df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5",
    "lean-rj-arith": "30ccaa4bfec9b91752ea7ec1a473c90ba8d68914",
}


class Isa(unittest.TestCase):
    def test_gfx1250(self):
        root = Path(os.environ.get("GMIR_TEST_RJ_ROOT") or os.environ["RJ_ROOT"])
        paths = [Path(".lake/build/lib/lean").resolve()]
        for name, pin in PINS.items():
            repo = root / name
            head = subprocess.check_output(["git", "-C", repo, "show", "-s", "--format=%H"], text=True)
            self.assertEqual(head.strip(), pin)
            self.assertEqual((repo / "lean-toolchain").read_bytes(), Path("lean-toolchain").read_bytes())
            self.assertFalse(subprocess.check_output(["git", "--no-optional-locks", "-C", repo, "status", "--porcelain"]))
            paths.append(repo / ".lake/build/lib/lean")
            print(name, pin)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
        subprocess.run(["lean", "tests/machine/IsaBridge.lean"], env=env, check=True)
        subprocess.run(["lean", "tests/machine/IntrinsicBridge.lean"], env=env, check=True)
        subprocess.run(["lean", "tests/machine/ScanBridge.lean"], env=env, check=True)
        subprocess.run(["lean", "tests/machine/Med3Bridge.lean"], env=env, check=True)
        subprocess.run(["lean", "tests/dround/Bridge.lean"], env=env, check=True)
        subprocess.run(["lean", "tests/machine/Med3Bridge.lean"], env=env, check=True)
        subprocess.run(["lean", "tests/machine/UByteBridge.lean"], env=env, check=True)
