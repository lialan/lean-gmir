"""Phase 2.11 C. Bind the two original GMIR functions to their semantic models."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace
import tempfile
import unittest

import native_report
import region_fixtures as fx
import families
import proof
import region_graph
import region_replay
import regions
from mir import Unsupported
from region_core import contract, keys, profiles, schema
from region_core.canon import RegionError
from region_core.closure import side_record
from region_core.graph import content_digest
from test_amdgpu_gmir import AFTER, BEFORE, NAME, OP
from test_region_alignment import extract
from test_region_repairs import case_of
from test_region_replay import edit, rebuild
from test_regions import gmir
from test_smin3 import FIXTURE


class Contracts(unittest.TestCase):
    def test_endpoints(self):
        """C01-C05, C13. test_smin3 checks both captures with MachineVerifier."""
        models = [dict(id=NAME, version=1, modelDigest=families.model_digest(NAME),
                       operations=[OP], requiredCapabilities=["execute", "parse", "prove-local"])]
        installed = ["G_AMDGPU_CLAMP", "G_AMDGPU_CVT_F32_UBYTE0", "G_AMDGPU_CVT_F32_UBYTE1",
                     "G_AMDGPU_CVT_F32_UBYTE2", "G_AMDGPU_CVT_F32_UBYTE3", "G_AMDGPU_FFBH_U32",
                     "G_AMDGPU_FFBL_B32", "G_AMDGPU_FMED3",
                     "G_AMDGPU_INTRINSIC_GROUPSTATICSIZE", "G_AMDGPU_INTRINSIC_WORKITEM_ID_X",
                     "G_AMDGPU_SMED3", OP, "G_AMDGPU_UMED3"]
        self.assertEqual(families.available_extensions(), [dict(models[0], operations=installed)])
        for source, left in ((BEFORE, []), (AFTER, models)):
            for target, right in ((BEFORE, []), (AFTER, models)):
                case = case_of([source, target], "min16")
                self.assertIsNone(case.reason)
                explicit = regions.Case(case.texts, case.name, case.capture, case.comparison, case.budget,
                                         regions.Clock(), requested="gmir-v1")
                self.assertIsNone(explicit.reason)
                doc = schema.check(case.contract, "ComparisonContract/v3")
                self.assertEqual(doc, explicit.contract)
                self.assertEqual(doc["availableExtensions"], families.available_extensions())
                self.assertEqual(doc["availableExtensions"], [dict(models[0], operations=installed)])
                self.assertEqual(doc["semanticExtensions"], left or right)
                label = "target-specific" if left or right else "target-independent"
                self.assertEqual(doc["targetCompatibility"], dict(status="same", differs=[], gaps=[], statements=label))
                for side, expected in (("source", left), ("target", right)):
                    endpoint = doc[side]
                    self.assertEqual(endpoint["semanticExtensions"], expected)
                    self.assertEqual(endpoint["representation"]["kind"], "gmir")
                    self.assertTrue(endpoint["representation"]["stage"]["regBankSelected"])
                    self.assertEqual(endpoint["semantics"], dict(
                        version="gmir-v1", values="bits-or-poison", registers="shared-defined-physical-entry",
                        undef="instruction-choice", floatingPoint="gmir-fp-v1", memory="sequential-memory-v3",
                        implicitState="explicitly-modeled-only"))
                self.assertEqual(doc["semanticProfile"], "gmir-v1")
                self.assertEqual(doc["entryPolicy"], "gmir-entry-v2")
                self.assertEqual(doc["memoryModel"], "sequential-memory-v3")
                self.assertEqual(doc["direction"], "new_refines_old")
                self.assertEqual(doc["relation"], "behavioral-refinement")
                self.assertEqual(doc["executionScope"], "single-wave")
                self.assertEqual(doc["registerMapping"], "shared-location-and-type")
                self.assertEqual(doc["observationPolicy"], "ordered-exits-and-events-v1")

    def test_target_mismatch(self):
        """C08. Each machine difference blocks both kinds of function claim."""
        case = case_of([BEFORE, AFTER], "min32")
        for field, value in (("targetId", "amdgcn-amd-amdhsa/gfx900"), ("features", []), ("waveSize", 64),
                             ("abi", "other"), ("provenance.layout", "other"), ("provenance.machine", {"mode": "other"})):
            machines = deepcopy(case.profiles)
            owner = machines[0]["provenance"] if "." in field else machines[0]
            owner[field.split(".")[-1]] = value
            doc = contract.build(case.old, case.new, machines, "gmir-v1")
            self.assertIn(field, doc["targetCompatibility"]["differs"])
            self.assertEqual(contract.target_gaps(doc), [dict(name="target-mismatch", blocks="instance", old=None, new=None)])

    def test_declarations(self):
        """C10. A valid digest alone cannot repair an inconsistent dependency set."""
        doc = case_of([BEFORE, AFTER], "min32").contract
        changes = {
            "missing endpoint": lambda d: d["source"].pop("semanticExtensions"),
            "unavailable": lambda d: d["availableExtensions"].clear(),
            "duplicate": lambda d: d["target"]["semanticExtensions"].extend(d["semanticExtensions"]),
            "missing union": lambda d: d["semanticExtensions"].clear(),
            "contradiction": lambda d: d["targetCompatibility"].update(statements="target-independent"),
            "conflict": lambda d: d["availableExtensions"][0].update(modelDigest="0" * 64),
            "wrong owner": lambda d: d["availableExtensions"][0].update(id="another-model"),
        }
        for field, value in (("version", True), ("version", 0), ("id", ""), ("modelDigest", "bad"),
                             ("operations", []), ("operations", [OP, OP]), ("requiredCapabilities", ["parse", "execute"])):
            changes[str((field, value))] = lambda d, k=field, v=value: d["target"]["semanticExtensions"][0].update({k: v})
        for name, change in changes.items():
            with self.subTest(name=name), self.assertRaises(RegionError):
                bad = deepcopy(doc)
                change(bad)
                schema.check(bad, "ComparisonContract/v3")

    def test_provenance(self):
        """C12. A graph hook can replace one original node by several, including generic nodes."""
        case = case_of([BEFORE, AFTER], "min32")
        g = region_graph.graph_of(AFTER, "min32", "new", case.profiles[1])
        i, = (i for i, ins in enumerate(g.instrs) if ins["opKey"] == OP)
        self.assertEqual(side_record(g, g.doc["profileRef"], {0}, set())["semanticExtensions"], [])
        self.assertEqual(side_record(g, g.doc["profileRef"], {0}, {i})["semanticExtensions"], case.new.extensions)
        doc = deepcopy(g.doc)
        owners = region_graph.opcodes(doc)
        ins = doc["instrs"][i]
        del ins["origin"]
        self.assertEqual(content_digest(doc), content_digest(g.doc))
        origin = ins.pop("semanticOrigin")
        self.assertNotEqual(content_digest(doc), content_digest(g.doc))
        key = keys.operation(g, i)
        self.assertNotEqual(key, keys.operation(SimpleNamespace(instrs=doc["instrs"]), i))
        ins["opKey"] = "G_SMIN"
        part = dict(ins, id=ins["id"] + ":part", reads=ins["reads"][:2])
        ins["reads"] = [{"def": part["id"] + "#0", "type": "i32"}, ins["reads"][2]]
        doc["instrs"].insert(i, part)
        doc["blocks"][0]["instrs"].insert(i, part["id"])
        projected = region_graph.derived(doc, owners)
        for node in (ins, part):
            self.assertEqual(node["semanticOrigin"], origin)
        projected_owners = region_graph.opcodes(projected)
        for node in (ins, part):
            del node["semanticOrigin"]
        region_graph.derived(projected, projected_owners)
        self.assertEqual(region_graph.opcodes(projected), owners)
        self.assertEqual(profiles.dependencies(projected["instrs"]), case.new.extensions)
        del doc["instrs"][i:i+2], doc["blocks"][0]["instrs"][i:i+2]
        with self.assertRaisesRegex(Unsupported, "missing semantic dependency"):
            region_graph.derived(doc, owners)

        original = g.instrs[i]
        g = case.new
        i, j = (i for i, ins in enumerate(g.instrs) if ins["opKey"] == "G_SMIN")
        self.assertEqual(j, i + 1)
        self.assertEqual(side_record(g, g.doc["profileRef"], {0}, set())["semanticExtensions"], [])
        for k in (i, j):
            self.assertEqual(side_record(g, g.doc["profileRef"], {0}, {k})["semanticExtensions"], g.extensions)
        doc = deepcopy(g.doc)
        part, ins = doc["instrs"][i:j+1]
        self.assertEqual(ins["id"], original["id"])
        self.assertEqual(part["origin"], original["origin"])
        self.assertEqual(ins["origin"], original["origin"])
        read = region_replay.raw_record(region_graph.read_functions(AFTER)["min32"], g)
        raw = b"%12:vgpr(i32) = G_AMDGPU_SMIN3 %0, %1, %2\n"
        self.assertEqual(read([[i, j + 1]]), dict(sha256=hashlib.sha256(raw * 2).hexdigest(),
                                                 types=[original["origin"]["types"]] * 2))
        ins["origin"] = None
        self.assertEqual(content_digest(doc), content_digest(g.doc))
        ins["origin"] = original["origin"]
        origin = original["semanticOrigin"]
        for node in (ins, part):
            self.assertEqual(node.pop("semanticOrigin"), origin)
        self.assertNotEqual(content_digest(doc), content_digest(g.doc))
        for k in (i, j):
            self.assertNotEqual(keys.operation(g, k), keys.operation(SimpleNamespace(instrs=doc["instrs"]), k))
        projected = region_graph.derived(doc, owners)
        self.assertEqual(schema.check(projected, "FlowGraph/v1"), g.doc)
        projected_owners = region_graph.opcodes(projected)
        for node in (ins, part):
            del node["semanticOrigin"]
        region_graph.derived(projected, projected_owners)
        self.assertEqual(region_graph.opcodes(projected), owners)
        self.assertEqual(profiles.dependencies(projected["instrs"]), case.new.extensions)
        del doc["instrs"][i:i+2], doc["blocks"][0]["instrs"][i:i+2]
        with self.assertRaisesRegex(Unsupported, "missing semantic dependency"):
            region_graph.derived(doc, owners)

    def test_unchanged_context(self):
        """An unchanged target operation still contributes to the function domain."""
        case, row = extract([AFTER, AFTER])
        self.assertTrue(case.unchanged)
        self.assertIsNone(row["function"])
        required = case.old.extensions
        self.assertEqual([item["id"] for item in required], [NAME])
        nodes = case.files["proof-plan.json"]["nodes"]
        self.assertIn(required, [n["semanticExtensions"] for n in nodes if n["kind"] == "context"])
        root, = (n for n in nodes if n["kind"] == "root")
        self.assertEqual(root["semanticExtensions"], required)

    def test_hidden_unknown(self):
        """C15. An unregistered name is an importer control, never a legal production fixture."""
        text = AFTER.replace(OP, "G_AMDGPU_UNREGISTERED")
        case, row = extract([text, text])
        self.assertTrue(case.unchanged)
        self.assertIsNone(row["function"])
        self.assertNotIn(row["status"], ("PROVED", "REFUTED"))
        self.assertTrue(any("unmodeled-target-opcode" in (ins["effects"] or {}).get("unknowns", ())
                            for ins in case.new.instrs))
        doc = deepcopy(case.new.doc)
        owners = region_graph.opcodes(doc)
        unknown, = (i for i in doc["instrs"] if i["opKey"] == "G_AMDGPU_UNREGISTERED")
        unknown["effects"] = region_graph.effects()
        with self.assertRaisesRegex(Unsupported, "unmodeled-target-opcode"):
            region_graph.derived(doc, owners)

    @fx.real_library_check
    def test_required_models(self):
        """C09, C12. A consistent set of rewritten hashes does not supply semantics."""
        with tempfile.TemporaryDirectory() as tmp:
            for side, a, b in (("target", "before", "after"), ("source", "after", "before")):
                out = Path(tmp) / side
                run = gmir("diff", FIXTURE / (a + ".mir"), FIXTURE / (b + ".mir"), "--forward", "--output", out)
                native_report.completed(run)
                path, = out.glob("evidence/*-min32")
                row, = region_replay.strict(path)["manifests"]
                self.assertEqual(row["function"]["status"], "PROVED")
                model, = row[side]["semanticExtensions"]
                self.assertEqual(model["id"], NAME)

                def omit(doc):
                    doc[side]["semanticExtensions"] = []
                    doc["semanticExtensions"] = []
                    doc["targetCompatibility"]["statements"] = "target-independent"

                edit(path, "contract.json", omit)
                schema.check(json.loads((path / "contract.json").read_bytes()), "ComparisonContract/v3")
                rebuild(path)
                reason = "contract." + side + ".semanticExtensions.*missing semantic dependency"
                with self.assertRaisesRegex(proof.Rejected, reason):
                    region_replay.strict(path)

                local, = out.glob("evidence/*-min16")
                edit(local, "regions.json", lambda d: d["regions"][0][side]["semanticExtensions"].clear())
                rebuild(local)
                with self.assertRaisesRegex(proof.Rejected, "regions.*" + side + ".semanticExtensions"):
                    region_replay.strict(local)
