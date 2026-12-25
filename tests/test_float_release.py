"""29D11 pass outputs, the five demonstrations and 29D13 measurements."""
import hashlib
import json
import lzma
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

import region_fixtures as fx
import float_verdicts
import legal_mir
from test_float_inventory import DOCS, compiler, need


@fx.real_library_check
class Production(unittest.TestCase):
    def test_passes_and_demonstrations(self):
        from docs.phase29 import capture

        frozen = json.loads((DOCS / "targets.json").read_bytes())
        # 29D11.other_target stays in the inventory. Only AMDGPU is a regression target.
        for tag in ("arm", "arm-wrong"):
            self.assertEqual(set(frozen["expected"][tag]), {"arm"})
            for side in ("before", "after"):
                self.assertRegex(frozen["files"][f"{tag}.{side}.mir"], r"^[0-9a-f]{64}$")
        # The inventory checks a rebuilt compiler against the complete frozen captures.
        self.assertEqual(compiler(), need(os.environ.get("GMIR_TEST_FLOAT_LLC"), "GMIR_TEST_FLOAT_LLC"))
        llc = need(os.environ.get("GMIR_LLC"), "GMIR_LLC")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pairs = [*capture.targets(root, amd_only=True), *capture.demonstrations()]
            self.assertCountEqual([x[0] for x in pairs], ["trip", "trip-wrong", "mad", "mad-wrong", "scalar", "joined"])
            for seed in ("trip.mir", "mad.mir"):
                self.assertEqual(capture.sha(root / seed), frozen["files"][seed])
                self.assertIsNone(legal_mir.errors(llc, (root / seed).read_text()))
            for tag, before, after, expected in pairs:
                with self.subTest(tag):
                    self.assertEqual(expected, frozen["expected"][tag])
                    for side, text in (("before", before), ("after", after)):
                        self.assertIsNone(legal_mir.errors(llc, text))
                        self.assertEqual(hashlib.sha256(text.encode()).hexdigest(), frozen["files"][f"{tag}.{side}.mir"])
                    rows, manifests = float_verdicts.run_legal(root / tag, (before, after), "release_" + tag)
                    self.assertEqual(rows.keys(), expected.keys())
                    self.assertEqual(len(manifests), len(expected))
                    replay = {Path(m["evidence"]).name.split("-", 1)[1]: m for m in manifests}
                    for name, verdict in expected.items():
                        row, again = rows[name], replay[name]
                        self.assertEqual((row["scope"], row["direction"]), ("Function", "new_refines_old"))
                        self.assertEqual((row["status"], row["function"]["status"]), (verdict, verdict))
                        self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                         ("ACCEPTED", verdict, verdict))
                        self.assertTrue(row["function"]["theorem"])
                        self.assertEqual(row["function"]["axioms"], float_verdicts.AXIOMS)
                        self.assertEqual(row["function"]["theorem"], again["function"]["theorem"])
                        self.assertEqual(row["function"].get("inputs"), again["function"].get("inputs"))
                        self.assertEqual(row.get("assumptions"), again["function"].get("assumptions"))

    def test_workload_and_cost(self):
        from docs.phase29 import capture, performance, results
        from docs.phase26 import measure, report

        fixture = DOCS / "workload.json.xz"
        self.assertEqual(capture.sha(fixture), "f0961c20b02f53db031b1186d0c63e2820f9a8264eb56dc77e21ec040f3c57d2")
        frozen = json.loads(lzma.decompress(fixture.read_bytes()))
        self.assertEqual(len(frozen["pairs"]), 81)
        self.assertEqual(sum(len(x["functions"]) for x in frozen["pairs"].values()), 771)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            claims = os.environ.get("GMIR_PHASE29_EVIDENCE")
            out = Path(claims).parent / "measurements" if claims else root / "out"
            out.mkdir()
            old, corpus = root / "prior", root / "inputs"
            old.mkdir()
            (old / "runs.json").write_text(json.dumps(frozen["runs"]))
            for name, pair in frozen["pairs"].items():
                (old / name).mkdir()
                (corpus / name).mkdir(parents=True)
                for side in ("before", "after"):
                    (corpus / name / f"{side}.mir").write_text(pair.pop(side))
                (old / name / "report.json").write_text(json.dumps(pair))
            small = root / "small"
            small.mkdir()
            (small / "runs.json").write_text(json.dumps(dict(runs={"small-0": frozen["small"]})))
            _, before, after, _ = next(capture.demonstrations())
            for side, text in (("before", before), ("after", after)):
                (small / f"small.{side}.mir").write_text(frozen[side])
                (root / f"scalar.{side}.mir").write_text(text)
            performance.measure(root, small, out / "perf")
            new = out / "corpus"
            measure.corpus(SimpleNamespace(checkout=fx.ROOT, out=new, corpus=corpus, only=None, jobs=4, replay=True))
            for name in frozen["pairs"]:
                if not (new / name / "report.json").is_file():
                    print(name, (new / f"{name}.log").read_text(errors="replace")[-2000:], flush=True)
            failed = report.corpus(SimpleNamespace(old=old, new=new, inputs=corpus, check=True, csv=out / "changes.csv"))
            totals = {k: results.denominators(corpus, report.load(p)[1]) for k, p in (("before", old), ("after", new))}
            (out / "denominators.json").write_text(json.dumps(totals, indent=2))
            self.assertFalse(failed)
