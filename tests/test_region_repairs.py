"""Regressions for capture, interface wiring, deferred instances and batch size."""
from pathlib import Path
import json
import tempfile
import unittest

import native_report
import region_fixtures as fx
import region_capture as cap
import regions
from region_core import evidence
from region_core.canon import sha256
from test_regions import gmir
from worker import BIN
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


def case_of(texts, name="f", **limits):
    capture = cap.document(
        pairing=regions.pairing(name, source="fixture"), source="supplied", pair=dict(status="not-run", checks={}),
        snapshots={k: dict(sha256=sha256(t.encode())) for k, t in zip(("base.before", "base.after"), texts)})
    return regions.Case(texts, name, capture, "base.after_refines_base.before",
                        evidence.budget(limits=limits), regions.Clock())


class Evidence(unittest.TestCase):
    def save(self, case, directory):
        for text in case.texts:
            cap.store(directory, text.encode())
        if case.goals():
            # The first cut can have smaller obligations. Run the real rounds
            # before checking the limit of the released cut.
            batch = regions.Batch(directory, "diff", cache=False)
            batch.cases.append((case, lambda row: None, None))
            batch.finish()
            return next((directory / "evidence").glob("*"))
        case.settle({})
        case.write(directory / "result", directory)
        return directory / "result"

    @real_library_check
    @unittest.skipUnless(BIN.is_file(), "requires a built GMIR worker and Lean")
    def test_mixed_strict_cli(self):
        # A real checked certificate is required in the first directory.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pair = fx.pairs()["two_sequential"]
            paths = [root / f"{i}.mir" for i in range(2)]
            for path, body in zip(paths, pair):
                path.write_text(fx.module(dict(f=body)))
            out = root / "out"
            cmd = gmir("diff", *paths, "--forward", "--output", out)
            native_report.completed(cmd)
            unknown = case_of([p.read_text() for p in paths], bytes=1)
            unstable = case_of([fx.module(dict(f=fx.block("%r = " + op, "%r"))) for op in
                                ("G_ABDU %x, %x", "G_SUB %x, %x")])
            for i, case in enumerate((unknown, unstable)):
                for text in case.texts:
                    cap.store(out, text.encode())
                fx.prove_local(case, out)
                case.write(out / "evidence" / f"extra-{i}", out)
            rejected = gmir("replay", "--evidence", out, "--strict")
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("incomplete index", rejected.stderr)
            # Build a complete index for this deliberately mixed run.
            run_index = json.loads((out / "run.json").read_text())
            for i, case in enumerate((unknown, unstable)):
                path = f"evidence/extra-{i}"
                from region_core.canon import digest
                manifest = json.loads((out / path / "manifest.json").read_text())
                row = case.report()
                run_index["manifests"].append(dict(path=path, sha256=digest(manifest),
                    input="fixture", function="f", occurrence=0, **{"pass": None},
                    **{k: row.get(k) for k in ("comparison", "direction", "status", "reason",
                                              "semanticKey", "basis", "conclusion")}))
            (out / "run.json").write_text(json.dumps(run_index))
            run = gmir("replay", "--evidence", out, "--strict")
            self.assertEqual(run.returncode, 0, run.stderr)
            checks = json.loads(run.stdout)["manifests"]
            self.assertEqual(sum(r["proved"] for r in checks), 2)
            self.assertEqual({s["status"] for r in checks for s in r["skipped"]}, {"UNKNOWN", "UNSUPPORTED"})
