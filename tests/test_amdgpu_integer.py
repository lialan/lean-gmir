"""gfx1250 opcode batch B. Shared trust boundary for the original target instructions."""
from dataclasses import replace
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import region_fixtures as fx
import families
from families import _selected
import family
import mir
import proof
import region_capture
import region_graph
import region_program
import region_replay
from region_core.canon import RegionError
from test_amdgpu_gmir import AFTER, BEFORE, NAME, OP
from test_region_repairs import case_of
from test_region_replay import edit, reseal
from test_regions import gmir
from test_smin3 import FIXTURE, PIN, TARGET
from docs.gfx1250.capture import verify

CASES = json.loads((fx.ROOT / "docs/gfx1250/cases.json").read_bytes())["cases"]
CHECKED = {OP, "G_AMDGPU_FFBH_U32", "G_AMDGPU_FFBL_B32", "G_AMDGPU_SMED3", "G_AMDGPU_UMED3",
           *(f"G_AMDGPU_CVT_F32_UBYTE{k}" for k in range(4))}


class Declarations(unittest.TestCase):
    def test_frozen_signatures(self):
        owner = families.extension(NAME)
        names = {row["opcode"] for row in CASES}
        self.assertEqual(len(names), 16)
        fp = {"G_AMDGPU_CLAMP", "G_AMDGPU_FMED3"}
        context = {"G_AMDGPU_INTRINSIC_GROUPSTATICSIZE", "G_AMDGPU_INTRINSIC_WORKITEM_ID_X"}
        wave = {"G_AMDGPU_INTRINSIC_READFIRSTLANE", "G_AMDGPU_INTRINSIC_READLANE"}
        all_names = names | fp | context | wave
        self.assertCountEqual([op.name for op in owner.operations], all_names)
        self.assertTrue(all_names.isdisjoint(families.OPERATIONS))
        self.assertTrue(all_names.isdisjoint(families.listed()))
        self.assertEqual(families.available_extensions(), [families.dependency(NAME, CHECKED | fp | context)])
        for row in CASES:
            for index, ins in enumerate(row["operations"]):
                with self.subTest(case=row["id"], index=index, opcode=ins["opcode"]):
                    op = families.target_operation(ins["opcode"])
                    if row["refusal"] == "opcode":
                        self.assertIsNone(op)
                        continue
                    self.assertIsNotNone(op)
                    outputs = list(map(region_graph.scalar, ins["outputs"]))
                    inputs = list(map(region_graph.scalar, ins["inputs"]))
                    self.assertEqual(op.accepts(outputs, inputs), "LLT" not in (row["refusal"] or ""))
                    if op.name not in CHECKED:
                        self.assertEqual((op.lean, op.steps, op.theorem, op.counterexample, op.supplied),
                                         (None, (), "", False, False))

    def test_declaration_cannot_authorize_expansion(self):
        model = families.extension(NAME)
        scan = families.target_operation("G_AMDGPU_FFBH_U32")
        minimum = families.target_operation(OP)
        for bad in (replace(scan, widths=(32,)), replace(scan, operands=2),
                    replace(scan, steps=minimum.steps, theorem=minimum.theorem, counterexample=True)):
            with self.assertRaises(family.Invalid):
                family.check(replace(model, operations=(bad,)), model.name)
        with patch.dict(families.TABLES["operations"], {OP: replace(minimum, supplied=False)}):
            with self.assertRaisesRegex(mir.Unsupported, "compiler identity"):
                region_replay.project(AFTER, "min32", "new")
        byte = families.target_operation("G_AMDGPU_CVT_F32_UBYTE0")
        without_bits = replace(byte, signatures=((("f32",), ("i32",)),))
        with self.assertRaisesRegex(family.Invalid, "missing binary32 bit signature"):
            family.check(replace(model, operations=(without_bits,)), model.name)

    def test_gfx1250_target_requirements(self):
        positives = [r for r in CASES if r["id"].startswith(("C", "D", "E")) and r["expected"] == "PROVED"]
        self.assertEqual(len(positives), 12)
        self.assertEqual({r["opcode"] for r in positives}, CHECKED - {OP})
        with tarfile.open(fx.ROOT / "docs/gfx1250/snapshots.tar.xz") as files:
            for row in positives:
                text = files.extractfile(row["after"] + ".mir").read().decode()
                function = region_graph.read_functions(text)[row["function"]]
                profile = region_graph.build_profile(function, text, row["function"], None)
                model, = region_graph.resolve_extensions(function, profile)
                self.assertEqual(model["operations"], [row["opcode"]])
                for change, reason in (
                        (dict(targetId="x86_64-unknown-linux/gfx1250"), "architecture mismatch"),
                        (dict(targetId="amdgcn-amd-amdhsa/gfx900"), "capability unavailable"),
                        (dict(features=["+wavefrontsize64"], waveSize=64), "capability unavailable"),
                        (dict(features=[]), "capability unavailable"),
                        (dict(modelPin=None), "no applicable target")):
                    with self.subTest(case=row["id"], change=change), self.assertRaisesRegex(mir.Unsupported, reason):
                        region_graph.resolve_extensions(function, dict(profile, **change), blocked={})

    def test_other_profiles(self):
        op = "G_AMDGPU_FFBH_U32"
        with self.assertRaisesRegex(mir.Unsupported, op):
            mir.read_rewrite(f"inputs %x:_(i32)\n%r:_(i32) = {op} %x\nret %r\n=>\nret %x\n")
        for selected, ty in ((False, ":_(i32)"), (True, ":vgpr_32")):
            with self.assertRaisesRegex(RegionError, "unregistered opcode"):
                _selected.decode(["bb.0:", "liveins: $vgpr0", f"%0{ty} = COPY $vgpr0",
                                  f"%1{ty} = {op} %0", "$vgpr0 = COPY %1", "SI_RETURN implicit $vgpr0"], selected)

    def test_unchanged_scan_on_incompatible_target(self):
        row = next(r for r in CASES if r["id"] == "C1-B")
        with tarfile.open(fx.ROOT / "docs/gfx1250/snapshots.tar.xz") as files:
            text = files.extractfile(row["after"] + ".mir").read().decode()
        case = case_of([text, text], row["function"])
        case.settle({})
        report = case.report()
        self.assertEqual(report["status"], "UNSUPPORTED")
        self.assertIsNone(report["function"])
        self.assertIn("capability unavailable", report["reason"])

        # With the interpretation disabled the same text retains the original opaque diagnostic.
        op = row["opcode"]
        opaque = replace(families.target_operation(op), lean=None, steps=(), theorem="", supplied=False, counterexample=False)
        with patch.dict(families.TABLES["operations"], {op: opaque}):
            case = case_of([text, text], row["function"])
        self.assertEqual(case.outcome(), ("NO_GMIR_CHANGE", None))
        self.assertIsNone(case.function)
        self.assertFalse(case.new.extensions)
        ins, = (i for i in case.new.instrs if i["opKey"] == row["opcode"])
        self.assertIn("capability unavailable", ins["effects"]["unknowns"][0])

    def test_pending_operation_checks(self):
        """Malformed importer controls. A declaration alone cannot bypass target resolution."""
        op = "G_AMDGPU_SMAX3"
        text = AFTER.replace(OP, op)
        for old, new, reason in (
                ("amdgcn-amd-amdhsa", "x86_64-unknown-linux", "architecture mismatch"),
                ("gfx1250", "gfx900", "capability unavailable"),
                ('"target-cpu"="gfx1250"', "", "no applicable target"),
                ('"target-features"="+wavefrontsize32"', "", "no applicable target"),
                ("+wavefrontsize32", "+wavefrontsize64", "capability unavailable"),
                ("+wavefrontsize32", "+wavefrontsize32,-wavefrontsize32", "contradictory")):
            with self.subTest(change=new):
                _, _, invalid = region_replay.project(text.replace(old, new), "min32", "new")
                self.assertFalse(invalid.extensions)
                ins, = (i for i in invalid.instrs if i["opKey"] == op)
                self.assertIn(reason, ins["effects"]["unknowns"][0])
                with self.assertRaises(region_program.Unsupported):
                    region_program.Program(invalid.doc)
        for old, new, reason in (
                ("selected:        false", "selected:        true", "stage"),
                ("isSSA:           true", "isSSA:           false", "stage"),
                (op, "nsw " + op, "flag"),
                ("%0, %1, %2", "%0, %1, %2, implicit $vgpr0", "effect"),
                ("%0, %1, %2", "%0, %1, %2, implicit-def $scc", "effect"),
                ("%0, %1, %2", "undef %0, %1, undef %0", "effect")):
            with self.subTest(change=new), self.assertRaisesRegex(mir.Unsupported, reason):
                region_replay.project(text.replace(old, new), "min32", "new")
        function, profile, graph = region_replay.project(text, "min32", "new")
        self.assertFalse(graph.extensions)
        for field in ("failsVerification", "noVRegs"):
            bad = dict(function, properties=dict(function["properties"], **{field: "true"}))
            with self.assertRaisesRegex(mir.Unsupported, "representation"):
                region_graph.resolve_extensions(bad, profile)
        with self.assertRaises(region_program.Unsupported):
            region_program.Program(graph.doc)


class Provenance(unittest.TestCase):
    def test_pinned_build(self):
        compiler = region_capture.compiler_identity(fx.LLC)
        header = Path(fx.LLC).resolve().parents[1] / "include/llvm/Support/VCSRevision.h"
        self.assertEqual(compiler["vcsRevision"], PIN)
        self.assertEqual(compiler["vcsHeaderSHA256"], hashlib.sha256(header.read_bytes()).hexdigest())
        original = case_of([BEFORE, AFTER], "min32")
        self.assertIsNone(original.profiles[1]["captureCompiler"])
        capture = dict(original.capture, captureCompiler=compiler,
                       pairing=dict(original.capture["pairing"], build=compiler["sha256"]))
        _, profile, graph = region_replay.project(AFTER, "min32", "new", capture=capture)
        self.assertEqual(profile["captureCompiler"], compiler)
        self.assertNotEqual(graph.digest, original.new.digest)
        self.assertEqual(graph.extensions, original.new.extensions)
        for bad, reason in ((dict(compiler, commit=None, vcsRevision=None), "revision"),
                            (dict(compiler, commit="0" * 40), "revision"),
                            (dict(compiler, vcsRevision="0" * 40), "revision"),
                            (dict(compiler, vcsHeaderSHA256=None), "identity"),
                            (dict(compiler, sha256="0" * 64), "identity")):
            with self.subTest(reason=reason), self.assertRaisesRegex(mir.Unsupported, "compiler " + reason):
                region_replay.project(AFTER, "min32", "new", capture=dict(capture, captureCompiler=bad))

    def test_version_is_not_inferred(self):
        with tempfile.TemporaryDirectory() as tmp:
            binary = Path(tmp) / "llc"
            binary.write_bytes(b"unversioned compiler")
            with patch("region_capture.subprocess.run") as run:
                run.return_value.stdout = "LLVM version 24.0.0git\nother build " + PIN
                compiler = region_capture.compiler_identity(binary)
        self.assertIsNone(region_replay.revision(dict(captureCompiler=compiler)))
        self.assertNotIn("vcsRevision", compiler)
        with self.assertRaisesRegex(mir.Unsupported, "compiler revision"):
            region_replay.project(AFTER.replace(OP, "G_AMDGPU_UMIN3"), "min32", "new", compiler=compiler)


@fx.real_library_check
class Production(unittest.TestCase):
    def test_replay_rechecks_revision(self):
        with tempfile.TemporaryDirectory() as tmp:
            compiler = region_capture.compiler_identity(fx.LLC)
            sides = {}
            for side in ("before", "after"):
                data = subprocess.check_output([fx.LLC, *TARGET, "-global-isel=1",
                                                f"-stop-{side}=amdgpu-regbank-combiner", "input.ll", "-o", "-"],
                                               cwd=FIXTURE)
                verify(fx.LLC, TARGET, data)
                sides[side] = data.decode()
            source = fx.offline(Path(tmp) / "pair", dict(base=sides), compiler=compiler, name="amdgpu-regbank-combiner")
            out = Path(tmp) / "out"
            run = gmir("offline", source, "--output", out, "--no-cache")
            self.assertEqual(run.returncode, 0, run.stderr)
            path, = out.glob("evidence/*-min32")
            again, = region_replay.strict(path)["manifests"]
            self.assertEqual((again["status"], again["function"]["status"]), ("ACCEPTED", "PROVED"))
            self.assertEqual(json.loads((path / "profile.new.json").read_bytes())["captureCompiler"], compiler)
            edit(path, "capture.json", lambda doc: doc["captureCompiler"].update(vcsRevision="0" * 40))
            reseal(path)
            with self.assertRaisesRegex(proof.Rejected, "unsupported target compiler revision"):
                region_replay.strict(path)

    def test_two_independent_undefined_registers(self):
        text = fx.module({"picks": fx.number([
            "%u:vgpr_32(i32) = IMPLICIT_DEF", "%v:vgpr_32(i32) = IMPLICIT_DEF",
            "%dead = G_AMDGPU_SMIN3 %u, %u, %u", "%r = G_AMDGPU_SMIN3 %u, %v, %u",
            "$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"])})
        verify(fx.LLC, TARGET, text.encode())
        _, _, graph = region_replay.project(text, "picks", "new")
        program = region_program.programs(dict(old=graph.doc, new=graph.doc))["new"]
        (insts, _), = program.blocks
        dead, u, v = (i[2] for i in insts if i[0] == "pick")
        self.assertEqual(len({dead, u, v}), 3)
        inner, outer, first, last = (i for i in insts if not region_program.is_site(i) and i[2][:2] == ("op", "G_SMIN"))
        self.assertEqual([a[1] for a in inner[2][3]], [dead, dead])
        self.assertEqual([a[1] for a in outer[2][3]], [inner[1], dead])
        self.assertEqual([a[1] for a in first[2][3]], [u, v])
        self.assertEqual([a[1] for a in last[2][3]], [first[1], u])
