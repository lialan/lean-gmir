"""Row S15: the main flow runs on `gmir-core`, the executable without a hardware library."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

import region_fixtures as fx
from worker import ROOT
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

CORE = ROOT / ".lake/build/bin/gmir-core"
def env():
    # Read at the call, so that the isolation of the library cache applies.
    return {**os.environ, "GMIR_WORKER": "gmir-core"}


def core(*args):
    return subprocess.run([str(CORE), *map(str, args)], capture_output=True, text=True, env=env())


class CoreExecutable(unittest.TestCase):
    def test_no_hardware_import(self):
        """`MainCore` reaches no module of a hardware library."""
        seen, todo = set(), ["MainCore"]
        while todo:
            module = todo.pop()
            if module in seen or not module.split(".")[0] in ("MainCore", "GMIR", "RegionCore"):
                continue
            seen.add(module)
            path = ROOT / (module.replace(".", "/") + ".lean")
            if not path.exists():
                path = ROOT / "region-core/lean" / (module.replace(".", "/") + ".lean")
            todo += re.findall(r"^import (\S+)", path.read_text(), re.M)
            self.assertNotIn("AMDGCN", [m.split(".")[0] for m in todo], module)
        self.assertIn("GMIR.Worker", seen)
        self.assertEqual((ROOT / "Main.lean").read_text().count("import AMDGCN"), 1)

    def test_capabilities_have_no_intrinsic(self):
        code = ("import sys; sys.path.insert(0, 'integration'); import worker; "
                "print(worker.BIN.name, worker.exchange([('capabilities', [])])[0]['gfx1100IEEE'])")
        run = subprocess.run([sys.executable, "-S", "-c", code], cwd=ROOT, capture_output=True, text=True, env=env())
        self.assertEqual(run.stdout.strip(), "gmir-core []", run.stderr)

    @real_library_check
    def test_main_flow_and_strict_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = fx.offline(root / "in", dict(base=fx.saved("count-mask")), head="1" * 40)
            for flags in ((), ("--total",)):
                with self.subTest(flags=flags):
                    out = root / ("out" + "".join(flags))
                    run = core("offline", source, *flags, "--output", out)
                    self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                    rows = [r for r in json.loads((out / "report.json").read_bytes())["functions"].values()
                            if r.get("function")]
                    self.assertTrue(rows)
                    for row in rows:
                        self.assertEqual((row["status"], row["scope"], row["function"]["status"]),
                                         ("PROVED", "Function", "PROVED"), row["function"])
                    for evidence in out.glob("evidence/*"):
                        replay = core("replay", "--evidence", evidence, "--strict")
                        self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
                        self.assertIn("ACCEPTED", replay.stdout)


if __name__ == "__main__":
    unittest.main()
