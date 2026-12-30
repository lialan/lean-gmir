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
from region_core import evidence, schema
from region_core.canon import canonical, digest
from test_machine_add import INPUT, ARGS, RETURN
from test_regions import gmir
from test_region_replay import edit, version_two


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

    def compare(self, name, before, after, profile, expected):
        paths = [self.root / f"{name}-{side}.mir" for side in ("old", "new")]
        for path, text in zip(paths, (before, after)):
            path.write_text(text)
            run = subprocess.run([fx.LLC, "-mcpu=gfx1250", "-run-pass=none", "-verify-machineinstrs",
                                  "-o", os.devnull, path], capture_output=True, text=True)
            native_report.completed(run)
        out = self.root / name
        run = gmir("diff", *paths, "--semantic-profile", profile, "--output", out)
        native_report.completed(run)
        report = read(out / "report.json")
        row, = report["functions"].values()
        self.assertTrue(report["forwardOnly"])
        self.assertNotIn("reverse", row)
        self.assertEqual(row["status"], expected, row.get("reason"))
        if expected in ("UNSUPPORTED", "UNKNOWN"):
            with self.assertRaisesRegex(proof.Rejected, "no region evidence below"):
                region_replay.strict(out)
            self.assertEqual(row["requestedProfile"], profile)
            self.assertTrue(row["reason"])
            return row
        self.assertEqual(row["scope"], "Function")
        self.assertEqual(report["summary"]["attempted"], 1)
        replay, = region_replay.strict(out)["manifests"]
        self.assertEqual(replay["function"], row["function"])
        path, = (out / "evidence").iterdir()
        contract = schema.check(read(path / "contract.json"), "ComparisonContract/v3")
        self.assertEqual(row["contractHash"], digest(contract))
        self.assertEqual(contract["targetCompatibility"]["statements"], "target-specific")
        self.assertEqual(contract["semanticExtensions"], [])
        for key in ("source", "target"):
            self.assertEqual(contract[key]["semanticExtensions"], [])
        for key in ("availableExtensions", "semanticExtensions", "targetCompatibility"):
            self.assertEqual((row[key], replay[key]), (contract[key], contract[key]))
        self.assertEqual(row["machines"]["new"]["waveSize"], 32)
        self.assertIn("arbitrary defined bits", row["assumptions"][0])
        for key in ("source", "target", "direction", "contractHash", "entry", "admissible", "observations"):
            self.assertEqual(replay[key], row[key])
        return path, row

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

    @native_report.retired(native_report.DOCUMENTS)
    def test_false_verification_flags(self):
        for key in ("failsVerification", "noVRegs"):
            with self.subTest(key=key):
                after, count = re.subn(rf"^{key}: +false$", f"{key}: False", self.selected, flags=re.M)
                self.assertEqual(count, 1)
                self.compare(key, self.generic, after, "gmir-to-machine", "PROVED")

    @native_report.retired(native_report.DOCUMENTS)
    def test_inactive(self):
        after = self.selected.replace(RETURN, "$vgpr2 = V_WRITELANE_B32 0, 7, $vgpr2\n    " + RETURN)
        _, row = self.compare("inactive", self.generic, after, "gmir-to-machine", "REFUTED")
        inputs = row["function"]["inputs"]
        self.assertEqual((inputs["register"], inputs["lane"]), (2, 7))
        self.assertFalse(inputs["$exec"] & (1 << 7))
        self.assertNotEqual(inputs["$vgpr2"], 0)
        self.assertEqual(row["entry"]["inputs"][-1]["origin"], "incomingFrame")
        self.assertIn("incoming frame", row["assumptions"][1])

    @native_report.retired(native_report.DOCUMENTS)
    def test_lowering(self):
        path, row = self.compare("lower", self.generic, self.selected, "gmir-to-machine", "PROVED")
        self.assertEqual(row["semanticProfile"], "gmir-to-machine-v1")
        self.assertEqual(row["source"]["representation"]["kind"], "gmir")
        self.assertEqual(row["target"]["representation"]["kind"], "selected-mir")
        self.assertEqual(row["machines"]["new"]["targetId"], "amdgcn-amd-amdhsa/gfx1250")
        self.assertIn("%10:vgpr_32 = V_ADD_U32_e64 %0, %1, 0, implicit $exec", self.selected)
        for side in ("old", "new"):
            block = read(path / f"graph.{side}.json")
            self.assertEqual(block["inputs"], {"%0": 0, "%1": 1})
            self.assertEqual(block["outputs"]["$vgpr2"], "%10")
            self.assertEqual(block["code"], [2, 0, 1])
        _, auto = self.compare("auto", self.generic, self.selected, "auto", "PROVED")
        self.assertEqual(auto["contractHash"], row["contractHash"])

        edit(path, "contract.json", version_two)
        reseal(path)
        with self.assertRaisesRegex(proof.Rejected, "ComparisonContract/v2.*regenerate.*original MIR"):
            region_replay.strict(path)

    @native_report.retired(native_report.DOCUMENTS)
    def test_commutation_and_flags(self):
        swapped = self.selected.replace("V_ADD_U32_e64 %0, %1,", "V_ADD_U32_e64 %1, %0,")
        self.compare("swap", self.selected, swapped, "machine", "PROVED")
        self.compare("cross", self.generic, swapped, "auto", "PROVED")
        for flags in ("nsw", "nuw", "nuw nsw"):
            before = self.generic.replace(" = G_ADD ", f" = {flags} G_ADD ")
            _, row = self.compare(flags, before, swapped, "auto", "PROVED")
            self.assertIn("FlaggedLowering", row["function"]["theorem"])
        wrong = self.selected.replace("V_ADD_U32_e64 %0, %1,", "V_ADD_U32_e64 %0, %0,")
        self.compare("open", before, wrong, "auto", "UNKNOWN")

    @native_report.retired(native_report.DOCUMENTS)
    def test_retained_flags(self):
        for flags in ("nsw", "nuw", "nuw nsw"):
            ir = self.root / "flags.ll"
            ir.write_text(INPUT.read_text().replace("add i32", f"add {flags} i32"))
            before, after = [subprocess.check_output([fx.LLC, *ARGS, "-stop-after=" + stage, ir, "-o", "-"],
                                                     text=True) for stage in ("legalizer", "instruction-select")]
            path, row = self.compare(flags, before, after, "auto", "PROVED")
            for side in ("old", "new"):
                self.assertCountEqual(read(path / f"graph.{side}.json")["flags"], flags.split())
            self.assertIn("RetainedFlaggedLowering", row["function"]["theorem"])
            self.compare(flags + "-added", re.sub(r"(?:(?:nuw|nsw) )+G_ADD ", "G_ADD ", before),
                         after, "auto", "UNSUPPORTED")
            edit(path, "graph.new.json", lambda d: d.update(flags=[]))
            reseal(path)
            with self.assertRaises((ValueError, proof.Rejected)):
                region_replay.strict(path)

    @native_report.retired(native_report.DOCUMENTS)
    def test_operand(self):
        after = self.selected.replace("V_ADD_U32_e64 %0, %1,", "V_ADD_U32_e64 %0, %0,")
        path, row = self.compare("operand", self.generic, after, "gmir-to-machine", "REFUTED")
        inputs = row["function"]["inputs"]
        self.assertNotEqual(inputs["$vgpr0"], inputs["$vgpr1"])
        self.assertTrue(inputs["$exec"] & (1 << inputs["lane"]))
        edit(path, "refutation.json", lambda d: d["inputs"].update({"$exec": 0}))
        reseal(path)
        with self.assertRaisesRegex(proof.Rejected, "Lean rejected selected block"):
            region_replay.strict(path)

    @native_report.retired(native_report.DOCUMENTS)
    def test_clobber(self):
        after = self.selected.replace(RETURN, "S_CMP_EQ_U32 0, 0, implicit-def $scc\n    " + RETURN)
        _, row = self.compare("scc", self.generic, after, "gmir-to-machine", "REFUTED")
        self.assertEqual(row["function"]["inputs"]["$scc"], 0)

    @native_report.retired(native_report.DOCUMENTS)
    def test_rename_and_wrong_output(self):
        head, body = self.selected.split("body:")
        # Exchange the entry temporary and the sum, both of class vgpr_32.
        renamed = head + "body:" + re.sub(r"%(0|10)\b", lambda m: "%10" if m[1] == "0" else "%0", body)
        path, row = self.compare("rename", self.selected, renamed, "machine", "PROVED")
        self.assertEqual(row["semanticProfile"], "machine-v1")
        self.assertEqual(read(path / "graph.new.json")["outputs"]["$vgpr2"], "%0")
        programs = read(path / "function.json")["programs"]
        self.assertNotEqual(programs["old"], programs["new"])
        wrong = renamed.replace("V_ADD_U32_e64 %10, %1,", "V_ADD_U32_e64 %1, %1,")
        _, bad = self.compare("wrong", self.selected, wrong, "machine", "REFUTED")
        self.assertIn("¬ GMIR.Machine.Selected.Preserved", bad["function"]["theorem"])
        self.assertEqual(bad["function"]["inputs"]["register"], 2)

    @native_report.retired(native_report.DOCUMENTS)
    def test_unsupported(self):
        sub = self.selected.replace("V_ADD_U32_e64", "V_SUB_U32_e64")
        row = self.compare("sub", self.generic, sub, "auto", "UNSUPPORTED")
        self.assertIn("V_SUB_U32_e64", row["reason"])
        self.compare("back", self.selected, self.generic, "auto", "UNSUPPORTED")
        self.compare("both", self.selected, self.selected, "gmir-to-machine", "UNSUPPORTED")
        self.compare("mixed", self.generic, self.selected, "machine", "UNSUPPORTED")
        for profile in ("machine", "gmir-to-machine"):
            row = self.compare("generic-" + profile, self.generic, self.generic, profile, "UNSUPPORTED")
            self.assertIn("unsupported semantic profile for target stage gmir", row["reason"])
        self.compare("old", self.generic, self.selected, "gmir-v1", "UNSUPPORTED")

    def test_decoder_gaps(self):
        # Reader-only negatives include malformed MIR. No product verdict is requested.
        for old, new, reason in (
            (", implicit $exec", "", "implicit"),
            ("implicit $exec", "implicit $exec, implicit-def $vcc", "implicit"),
            ("%0, %1, 0, implicit", "%0, %1, 1, implicit", "operands"),
            ("%0, %1, 0, implicit", "undef %0, undef %0, 0, implicit", "operands"),
            ("%0, %1, 0, implicit", "%0, %3, 0, implicit", "SSA mapping"),
            ("id: 0, class: vgpr_32", "id: 0, class: sgpr_32", "register class"),
            ("gfx1250", "gfx1200", "target"),
            ("selected:        true", "selected:        false", "operands"),
            (RETURN, "S_BARRIER\n    " + RETURN, "S_BARRIER"),
        ):
            with self.subTest(change=new), self.assertRaisesRegex(ValueError, reason):
                _selected.project(self.selected.replace(old, new), "sum", "new", None)

    @native_report.retired(native_report.DOCUMENTS)
    def test_resealed_gmir(self):
        original = fx.FROZEN / "chain-n10"
        pair = [original / f"{side}.mir" for side in ("before", "after")]
        for path in pair:
            subprocess.run([fx.LLC, "-mcpu=gfx1250", "-run-pass=none", "-verify-machineinstrs",
                            "-o", os.devnull, path], check=True)
        out = self.root / "generic"
        run = gmir("diff", *pair, "--forward", "--output", out)
        self.assertEqual(run.returncode, 0, run.stderr)
        generic, = out.glob("evidence/*/function.json")
        self.assertIn("GMIR.Program.", read(generic)["theorem"])
        path, _ = self.compare("machine", self.selected, self.selected, "machine", "PROVED")
        # Rebind the genuine GMIR theorem to the selected graphs and contract.
        original = read(path / "function.json")
        forged = read(generic)
        forged.update({k: original[k] for k in ("composition", "contractHash", "graphs", "programs")})
        evidence.write(path, "function.json", forged)
        reseal(path)
        self.assertEqual(read(path / "manifest.json")["functionHash"], digest(forged))
        with self.assertRaisesRegex(proof.Rejected, "different selected certificate"):
            region_replay.strict(path)

    @native_report.retired(native_report.DOCUMENTS)
    def test_machine_profiles(self):
        import shutil

        original, _ = self.compare("original", self.generic, self.selected, "auto", "PROVED")
        for field, value in (("waveSize", 64), ("isaRevision", "gfx1200"), ("abi", "alternate"),
                             ("observationRule", dict(read(original / "profile.new.json")["observationRule"], outputs="none"))):
            with self.subTest(field=field):
                path = shutil.copytree(original, original.with_name(field))
                edit(path, "profile.new.json", lambda d: d.update({field: value}))
                profile = digest(read(path / "profile.new.json"))
                edit(path, "graph.new.json", lambda d: d.update(profileRef=profile))
                graph = digest(read(path / "graph.new.json"))
                def update(doc):
                    doc["profiles"]["new"] = profile
                    doc["graphs"]["new"] = graph
                    if field in doc["machines"]["new"]:
                        doc["machines"]["new"][field] = value
                edit(path, "contract.json", update)
                request = read(path / "contract.json")
                edit(path, "function.json", lambda d: d.update(contractHash=digest(request), graphs=request["graphs"],
                                                              composition=digest(request["graphs"])))
                reseal(path)
                with self.assertRaises((ValueError, proof.Rejected)):
                    region_replay.strict(path)

    @native_report.retired(native_report.DOCUMENTS)
    def test_resealed_domain(self):
        path, _ = self.compare("lower", self.generic, self.selected, "gmir-to-machine", "PROVED")
        edit(path, "contract.json", lambda d: d["admissible"]["and"].clear())
        edit(path, "function.json", lambda d: d.update(contractHash=digest(read(path / "contract.json"))))
        reseal(path)
        with self.assertRaisesRegex(proof.Rejected, "contract.json.*differs from snapshot"):
            region_replay.strict(path)


def reseal(path):
    old = read(path / "manifest.json")
    files = {k: read(path / k) for k in old["protocols"]}
    sealed = evidence.manifest(files, [], [], search_deps=old["searchDeps"], checker_deps=old["checkerDeps"],
                               used_budget=old["budget"], trust=old["trust"], identity=old["identity"])
    (path / "manifest.json").write_bytes(canonical(sealed) + b"\n")
