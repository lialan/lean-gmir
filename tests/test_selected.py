"""Phase 2.10.5. Real LLVM instruction selection, function claims and strict replay."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx
import proof
import region_replay
from families import _selected
from region_core import evidence
from region_core.canon import canonical, digest
from test_machine_add import INPUT, ARGS
from test_regions import gmir
from test_region_replay import edit


def read(path):
    return json.loads(path.read_bytes())


def capture(stop):
    return subprocess.check_output([fx.LLC, *ARGS, "-stop-after=" + stop, INPUT, "-o", "-"], text=True)


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.generic = capture("legalizer")
        cls.selected = capture("instruction-select")

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_machine_theorems(self):
        subprocess.run(["lake", "env", "lean", "tests/machine/Add.lean"], cwd=fx.ROOT, check=True)

    def test_capture_routes(self):
        import gisel
        import region_capture

        before = self.root / "banked.mir"
        before.write_text(subprocess.check_output([fx.LLC, *ARGS, "-stop-before=instruction-select",
                                                   INPUT, "-o", "-"], text=True))
        command = "llc -mcpu=gfx1250 -run-pass=instruction-select %s"
        saved = fx.offline(self.root / "saved", dict(base=dict(before=self.generic, after=self.selected)))
        for args in (("pass", before, "--llc", fx.LLC, "--run", command), ("offline", saved)):
            out = self.root / args[0]
            run = gmir(*args, "--output", out)
            native_report.completed(run)
            manifest, = region_replay.strict(out)["manifests"]
            self.assertEqual(manifest["function"]["status"], "PROVED")
            self.assertEqual(manifest["semanticProfile"], "gmir-to-machine-v1")
        self.check_pass_properties(self.root / "pass")
        log = subprocess.run([fx.LLC, *ARGS, "-print-after=instruction-select", INPUT, "-o", os.devnull],
                             text=True, capture_output=True, check=True).stderr
        frame, = region_capture.frames(log)
        self.assertTrue(frame["complete"])
        self.assertEqual((frame["position"], frame["function"]), ("After", "sum"))
        dump = frame["text"]
        self.assertEqual(gisel.dump_functions(dump)["sum"][1], gisel.SELECTED_STAGE)
        self.assertTrue(region_capture.same_function(self.selected, dump, "sum"))
        wrong = dump.replace("V_ADD_U32_e64 %0:vgpr_32", "V_ADD_U32_e64 %0:sgpr_32")
        self.assertFalse(region_capture.same_function(self.selected, wrong, "sum"))
        after = self.root / "selected.mir"
        after.write_text(self.selected.replace("amdgcn-amd-amdhsa", "amdgcn-amd-amdpal"))
        run = gmir("diff", before, after, "--diff-only", "--output", self.root / "diff")
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("incompatible targets", run.stderr + run.stdout)

        for path in (before, after):
            path.write_text(path.read_text().replace("--- |", "---  |"))
        run = gmir("diff", before, after, "--diff-only", "--output", self.root / "spaced")
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("incompatible targets", run.stderr + run.stdout)

    def check_pass_properties(self, out):
        import region_capture

        path, = (out / "evidence").iterdir()
        capture = read(path / "capture.json")
        yaml = region_capture.fetch(path, capture["snapshots"]["base.after"]["sha256"])
        log = region_capture.fetch(path, capture["pairing"]["log"])
        pair, = region_capture.instances(region_capture.frames(log))
        after = pair["after"]
        self.assertTrue(region_capture.same_function(yaml, after, "sum"))
        self.assertEqual(capture["source"], "paired-replay")

        def reject(changed, status, original=after):
            self.assertNotEqual(changed, original)
            sha = region_capture.store(out, log.replace(original, changed).encode())

            def update(doc):
                doc["pairing"]["log"] = sha
                doc["pairCheck"]["status"] = status

            edit(path, "capture.json", update)
            reseal(path)
            manifest = digest(read(path / "manifest.json"))
            edit(out, "run.json", lambda d: d["manifests"][0].update(sha256=manifest))
            with self.assertRaisesRegex(proof.Rejected, r"capture\.pairCheck"):
                region_replay.strict(out)

        before = pair["before"]
        unbanked, count = re.subn(r", (?:Legalized|RegBankSelected)\b", "", before)
        self.assertEqual(count, 2)
        reject(unbanked, "pass", before)

        for prop, key in (("FailsVerification", "failsVerification"), ("NoVRegs", "noVRegs")):
            with self.subTest(prop=prop):
                alternate = re.sub(rf"^{key}: +false$", f"{key}: False", yaml, flags=re.M)
                self.assertNotEqual(alternate, yaml)
                self.assertTrue(region_capture.same_function(alternate, after, "sum"))
                invalid = re.sub(rf"^{key}: +false$", f"{key}: true", yaml, flags=re.M)
                self.assertFalse(region_capture.same_function(invalid, after, "sum"))
                hidden = invalid.replace(f"{key}: true", f"# comment\r{key}: true")
                self.assertFalse(region_capture.same_function(hidden, after, "sum"))
                with self.assertRaisesRegex(ValueError, "unsupported stage"):
                    _selected.project(invalid, "sum", "new", None)
                changed, count = re.subn(r"^# Machine code for function sum: .+$", lambda m: m[0] + ", " + prop,
                                         after, flags=re.M)
                self.assertEqual(count, 1)
                self.assertFalse(region_capture.same_function(yaml, changed, "sum"))
                indented = re.sub(r"^# (?:Machine|End machine) code for function ", r" \g<0>", after, flags=re.M)
                self.assertNotEqual(indented, after)
                self.assertFalse(region_capture.same_function(yaml, indented + changed, "sum"))
                reject(indented + changed, "pass")
                reject(changed, "pass")
                reject(changed, "not-run")
                reject(changed.replace(", " + prop, ",  " + prop), "pass")
                reject(changed.replace(", " + prop, "\x0b, " + prop), "pass")


def reseal(path):
    old = read(path / "manifest.json")
    files = {k: read(path / k) for k in old["protocols"]}
    sealed = evidence.manifest(files, [], [], search_deps=old["searchDeps"], checker_deps=old["checkerDeps"],
                               used_budget=old["budget"], trust=old["trust"], identity=old["identity"])
    (path / "manifest.json").write_bytes(canonical(sealed) + b"\n")
