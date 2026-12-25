"""Phase 2.11 B. Requirements of original GMIR, before any checked target lowering."""
from dataclasses import asdict, replace
import sys
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch

import region_fixtures as fx
import families
import family
import region_capture
import region_graph
import region_program
from mir import Unsupported
from region_core import profiles
from region_core.canon import digest, sha256
from region_replay import project
from test_families import python
from test_region_alignment import extract
from test_region_repairs import case_of
from test_regions import gmir
from test_smin3 import FIXTURE, PIN

NAME = "amdgpu-gmir-v1"
OP = "G_AMDGPU_SMIN3"
BEFORE, AFTER = ((FIXTURE / f"{side}.mir").read_text() for side in ("before", "after"))


class Requirements(unittest.TestCase):
    def test_original_endpoints(self):
        """B01, B02, B10. The two real captures are MachineVerifier inputs in test_smin3."""
        for name in ("min16", "min32"):
            case = case_of([BEFORE, AFTER], name)
            self.assertIsNone(case.reason)
            self.assertEqual(case.old.extensions, [])
            model, = case.new.extensions
            self.assertEqual(model, dict(id=NAME, version=1, modelDigest=families.model_digest(NAME),
                                         operations=[OP], requiredCapabilities=["execute", "parse", "prove-local"]))
            rep = case.profiles[1]["representation"]
            self.assertEqual(rep["kind"], "gmir")
            self.assertEqual(rep["stage"], dict(isSSA=True, legalized=True, regBankSelected=True,
                                                selected=False, failedISel=False))
            self.assertFalse(region_capture.same_function(BEFORE, AFTER, name))

    def test_order_and_multiplicity(self):
        """B03. Change the traversal of parsed instructions, keeping the original snapshot intact."""
        function, profile, graph = project(AFTER, "min16", "new")
        reverse = list(reversed(function["body"]))
        self.assertEqual(region_graph.resolve_extensions(dict(function, body=reverse * 2), profile), graph.extensions)
        self.assertEqual(list(families.collect(reversed(families.FAMILIES))["extensions"]), [NAME])

    def test_no_generic_interpretation(self):
        """B09. Registration cannot enable decoding, execution, a refutation or a proof."""
        self.assertFalse(families.modeled(OP))
        self.assertFalse(families.exact(OP))
        self.assertNotIn(OP, families.listed())
        self.assertNotIn(OP, families.OPERATIONS)
        graph = region_graph.graph_of(AFTER, "min32", "new")
        raw, = (ins for ins in graph.instrs if ins["opKey"] == OP)
        self.assertEqual(raw["effects"]["unknowns"], ["missing-semantic-justification"])
        with self.assertRaisesRegex(region_program.Unsupported, "unmodeled-effect"):
            region_program.Program(graph.doc)
        registered = replace(families.target_operation(OP), steps=(), theorem="", counterexample=False)
        with patch.dict(families.TABLES["operations"], {OP: registered}), self.assertRaisesRegex(
                Unsupported, "missing-semantic-justification"):
            project(AFTER, "min32", "new")
        for raw, reason in (("nsw " + OP + " %0, %1, %2", "flag"),
                            (OP + " %0, %1, %2, implicit $vgpr0", "effect"),
                            (OP + " %0, %1, %2, implicit-def $scc", "effect"),
                            (OP + " %0, %1", "shape")):
            with self.subTest(raw=raw), self.assertRaisesRegex(Unsupported, reason):
                project(AFTER.replace(OP + " %0, %1, %2", raw), "min32", "new")
        wide = fx.module({"wide": ["%0:_(i32) = COPY $vgpr0", "%1:_(i64) = G_SEXT %0(i32)",
                                   f"%2:_(i64) = {OP} %1, %1, %1", "S_ENDPGM 0"]})
        with self.assertRaisesRegex(Unsupported, "shape"):
            project(wide, "wide", "new")

    def test_unknown_live_target(self):
        """B06. An unknown name cannot designate legal LLVM input. Exercise the importer refusal."""
        _, row = extract([BEFORE, AFTER.replace(OP, "G_AMDGPU_UNREGISTERED")])
        self.assertEqual((row["status"], row["reason"]), ("UNSUPPORTED", "unmodeled-target-opcode"))
        self.assertIsNone(row["function"])

    def test_machine_requirements(self):
        """B07, B08, B15. Invalid profile controls and missing attributes of the actual IR."""
        function, profile, _ = project(AFTER, "min32", "new")
        with self.assertRaisesRegex(Unsupported, "architecture mismatch"):
            region_graph.resolve_extensions(function, dict(profile, targetId="x86_64-unknown-linux/gfx1250"))
        for field in ('"target-cpu"="gfx1250"', '"target-features"="+wavefrontsize32"'):
            with self.subTest(field=field), self.assertRaisesRegex(Unsupported, "no applicable target"):
                project(AFTER.replace(field, ""), "min32", "new")
        for missing in (dict(capabilities=["parse", "prove-local"]), dict(features=[])):
            with self.subTest(missing=missing), self.assertRaisesRegex(Unsupported, "required target capability unavailable"):
                region_graph.resolve_extensions(function, dict(profile, **missing))
        for change in (("gfx1250", "gfx900"), ("+wavefrontsize32", "+wavefrontsize64")):
            with self.subTest(change=change), self.assertRaisesRegex(Unsupported, "required target capability unavailable"):
                project(AFTER.replace(*change), "min16", "new")

    def test_stage_validation(self):
        """B11. The bank and the opcode cannot overrule the representation flags."""
        for old, new in (("isSSA:           true", "isSSA:           false"),
                         ("failedISel:      false", "failedISel:      true"),
                         ("selected:        false", "selected:        true"),
                         ("isSSA:           true\n", ""),
                         ("legalized:       true", "legalized:       false")):
            with self.subTest(change=(old, new)), self.assertRaisesRegex(Unsupported, "stage"):
                project(AFTER.replace(old, new), "min32", "new")

    def test_search_independence(self):
        """B14. Change the proof budget and remove the local strategies."""
        normal = case_of([BEFORE, AFTER], "min32")
        with patch.dict(families.STRATEGIES, clear=True):
            limited = case_of([BEFORE, AFTER], "min32", bytes=1)
        self.assertNotEqual(normal.budget, limited.budget)
        self.assertEqual(normal.new.extensions, limited.new.extensions)
        self.assertEqual(normal.new.doc, limited.new.doc)


class Registry(unittest.TestCase):
    def test_ownership(self):
        """B04. All operation kinds share the same ownership check."""
        model = families.extension(NAME)
        with self.assertRaisesRegex(family.Invalid, "duplicate operation " + OP):
            families.collect([model, replace(model, name="duplicate")])
        arithmetic = sys.modules["families.arithmetic"].FAMILY
        generic = replace(arithmetic, operations=(replace(arithmetic.operations[0], name=OP),))
        with self.assertRaisesRegex(family.Invalid, "duplicate operation " + OP):
            families.collect([generic, model])
        with self.assertRaisesRegex(family.Invalid, "target opcode in a generic family"):
            families.collect([model, replace(generic, operations=(replace(generic.operations[0], name=OP + "_OTHER"),))])
        with self.assertRaisesRegex(family.Invalid, "duplicate extension"):
            other = replace(model.operations[0], name=OP + "_OTHER")
            families.collect([model, replace(model, strategies=(), operations=(other,))])

    def test_closed(self):
        """B05, B12. No external model, environment setting or profile request adds a declaration."""
        with self.assertRaisesRegex(family.Invalid, "unknown extension"):
            families.extension("unreviewed")
        self.assertEqual(profiles.REQUESTS, ("auto", "gmir-v1", "gmir-to-machine", "machine"))
        rejected = gmir("diff", FIXTURE / "before.mir", FIXTURE / "after.mir", "--semantic-profile", NAME)
        self.assertEqual(rejected.returncode, 2)
        self.assertIn("invalid choice", rejected.stderr)
        with tempfile.TemporaryDirectory() as tmp:
            outside = Path(tmp) / "unreviewed.py"
            outside.write_text("raise SystemExit('external semantics loaded')\n")
            run = python(fx.ROOT, "import families; print(*families.TABLES['extensions'])",
                         GMIR_EXTENSIONS=str(outside), GMIR_SEMANTIC_PROFILE="unreviewed")
            self.assertEqual((run.returncode, run.stdout.strip()), (0, NAME), run.stderr)

    def test_model(self):
        """B13. Check the model, its value identity and its explicit limitations."""
        model = families.extension(NAME)
        ext = model.extension
        self.assertEqual((ext.name, ext.version, ext.base, ext.stages), (NAME, 1, "gmir-v1", ("gmir",)))
        self.assertEqual((ext.architectures, ext.cpus, ext.wave, ext.features),
                         (("amdgcn",), ("gfx1250",), 32, ("+wavefrontsize32",)))
        self.assertEqual(ext.assumptions, ("bits-or-poison", "instruction-choice", "single-wave"))
        self.assertEqual(ext.replay_dependencies, ("original-mir", "target-profile", "model-pin", "checked-interpretation"))
        op = families.target_operation(OP)
        self.assertIn(op, model.operations)
        self.assertEqual((op.operands, op.widths, op.lean), (3, (16, 32), "GMIR.AMDGPUGMIR.smin3"))
        self.assertEqual((op.effects, op.implicit, op.counterexample), (("read-operands", "write-result"), (), True))
        self.assertEqual(op.theorem, "GMIR.AMDGPUGMIR.smin3_steps")
        self.assertEqual(op.steps, (("G_SMIN", (0, 1)), ("G_SMIN", (3, 2))))
        files = {path: sha256((fx.ROOT / path).read_bytes())
                 for path in ("GMIR/AMDGPUIntrinsics.lean", "GMIR/Machine/State.lean", "GMIR/Machine/SemanticProfile.lean",
                              "GMIR/AMDGPUGMIR.lean", "GMIR/AMDGPUScan.lean", "GMIR/AMDGPUMed3.lean", "GMIR/AMDGPUUByte.lean",
                              "GMIR/Conversion.lean", "GMIR/FPInteger.lean", "GMIR/BitOps.lean",
                              "GMIR/PureExpansion.lean", "GMIR/Program.lean",
                              "GMIR/Region.lean", "GMIR/Scalar.lean", "GMIR/VectorLanes.lean",
                              "GMIR/AMDGPUFloat.lean", "GMIR/FPIntegral.lean", "GMIR/FPWide.lean", "GMIR/FPWideRules.lean",
                              "GMIR/FPProgram.lean", "GMIR/FPSemantics.lean", "GMIR/FPExtreme.lean", "GMIR/FPMode.lean")}
        self.assertEqual(families.model_digest(NAME),
                         digest(dict(extension=asdict(ext), llvm=PIN, files=files,
                                     operations={item.name: asdict(item) for item in model.operations})))
        with self.assertRaisesRegex(family.Invalid, "Lean value is missing"):
            family.check(replace(model, operations=(replace(op, lean=""),)), model.name)
        with self.assertRaisesRegex(family.Invalid, "counterexample"):
            family.check(replace(model, operations=(replace(op, steps=(), theorem=""),)), model.name)
        with self.assertRaisesRegex(family.Invalid, "temporary"):
            family.check(replace(model, operations=(replace(op, steps=op.steps[:1]),)), model.name)
