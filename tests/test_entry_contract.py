"""Phase 2.10.2. The function boundary is common to the two snapshots and to replay."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import region_fixtures as fx
import choice_cases
import float_memory_cases
import gisel
import legal_mir
import proof
import region_program
import region_replay
import regions
import vector_store_cases
from region_core import contract, profiles, storage
from region_core.canon import RegionError
from test_region_repairs import case_of
from test_region_replay import edit, reseal
from test_regions import RETURN, gmir


def examples():
    # Only the target reads the physical register. The old poison witness for x & 0 is illegal.
    address = ["%0:_(p3) = COPY $vgpr0", "%1:_(i32) = G_CONSTANT i32 0"]
    store = "G_STORE %{}, %0 :: (store (s32), addrspace 3)"
    inputs = ["%2:_(i32) = COPY $vgpr1", "%3:_(i32) = G_AND %2, %1"]
    vector = vector_store_cases.build()
    choices = choice_cases.production(choice_cases.build())
    return dict(
        noundef_input=([*address, store.format(1), "SI_RETURN"], [*address, *inputs, store.format(3), "SI_RETURN"], None),
        overflow=(*([*fx.block(f"%r = {flag}G_ADD %x, %y", "%r"), RETURN] for flag in ("", "nsw ")), "REFUTED"),
        shared=([*fx.block("%r = G_ADD %x, %x", "%r", entry=1), RETURN],
                [*fx.block("%r = G_SHL %x, #1", "%r", entry=1), RETURN], "PROVED"),
        independent=(*(legal_mir.wide(lines) for lines in choices["c15_split"][:2]), "REFUTED"),
        vector_store=vector["swapped"], merge=vector["merged"],
        fp_store=(*([*lines, RETURN] for lines in float_memory_cases.CHOICES["joint_zero_memory"][:2]), "REFUTED"))


def snapshots():
    return [fx.module({name: pair[k] for name, pair in examples().items()}).replace(
        "void @noundef_input()", "void @noundef_input(ptr addrspace(3) %p, i32 noundef %x)") for k in (0, 1)]


def reject_inputs(test, folder):
    """Omission and explicit poison both contradict the same physical entry."""
    request = json.loads((folder / "contract.json").read_bytes())
    name = next(x["location"] for x in request["entry"]["inputs"] if x["origin"] == "physicalLiveIn")
    for change in (lambda d: d["inputs"].pop(name), lambda d: d["inputs"].update({name: "poison"})):
        with tempfile.TemporaryDirectory(dir=folder.parent) as tmp:
            forged = shutil.copytree(folder, Path(tmp) / folder.name)
            edit(forged, "refutation.json", change)
            reseal(forged)
            with test.assertRaises(proof.Rejected):
                region_replay.strict(forged)


class Entry(unittest.TestCase):
    def test_domains(self):
        self.assertEqual(contract.origin("%v"), "virtualLiveIn")
        self.assertEqual(contract.origin("$object.0"), "synthetic")
        self.assertEqual(contract.origin("$src_shared_base"), "physicalLiveIn")
        self.assertEqual(contract.origin("$src_private_base_lo"), "physicalLiveIn")
        self.assertEqual(contract.origin("$vgpr1_hi16"), "physicalLiveIn")
        self.assertEqual(contract.origin("$vgpr0_vgpr1[1:2xi32]"), "physicalLiveIn")
        self.assertTrue(storage.shared_inputs({"$vgpr0_vgpr1"}, {"$vgpr1"}))
        self.assertTrue(storage.shared_inputs({"$vgpr0_hi16"}, {"$vgpr0"}))
        self.assertIsNone(storage.shared_inputs({"$vgpr0_vgpr1[0:2xi32]"}, {"$vgpr0_vgpr1[1:2xi32]"}))
        request = case_of(snapshots(), "noundef_input").contract
        self.assertEqual(request["entry"]["inputs"][1]["old"], None)
        self.assertEqual(len(region_program.admissible(request)), 2)

    def test_live_in_declarations(self):
        from types import SimpleNamespace
        graph = SimpleNamespace(locations=["$sp_reg", "$src_shared_base", "$vgpr0", "$vgpr1"])
        function = dict(blocks=[dict(liveins=["$vgpr0:0x1"])], properties=["TracksLiveness"])
        self.assertEqual(region_replay.entry_origins(function, graph, "amdgcn"),
                         {"$sp_reg": "physicalLiveIn", "$src_shared_base": "physicalLiveIn",
                          "$vgpr0": "physicalLiveIn", "$vgpr1": None})
        graph = SimpleNamespace(locations=["$vgpr0"])
        for block, props, expected in (({}, {}, "physicalLiveIn"), ({}, ["TracksLiveness"], None),
                                       ({"liveins": ["$vgpr1"]}, {}, None),
                                       ({"liveins": ["$vgpr0"]}, {"tracksRegLiveness": "true"}, "physicalLiveIn")):
            function = dict(blocks=[block], properties=props)
            self.assertEqual(region_replay.entry_origins(function, graph, "amdgcn")["$vgpr0"], expected)

    def test_undeclared_read(self):
        # LLVM permits incomplete live-ins with tracking off. An explicit
        # entry list still cannot supply the missing physical declaration.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = [root / name for name in ("old.mir", "new.mir")]
            for path, op in zip(paths, ("G_ADD", "G_SUB"), strict=True):
                lines = ["liveins: $vgpr0", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
                         f"%2:_(i32) = {op} %0, %1", "$vgpr0 = COPY %2(i32)", RETURN]
                text = fx.module({"f": lines}, inputs=False).replace("body:", "tracksRegLiveness: false\nbody:")
                self.assertIsNone(legal_mir.errors(fx.LLC, text))
                path.write_text(text)
            out = root / "out"
            run = gmir("diff", *paths, "--forward", "--output", out)
            self.assertEqual(run.returncode, 0, run.stderr)
            row = json.loads((out / "report.json").read_bytes())["functions"]["f"]
            self.assertEqual(row["status"], "UNSUPPORTED")
            self.assertIn("missing or conflicting live-in declaration: $vgpr1", row["gaps"][0]["name"])

    def test_repeated_physical_use(self):
        from test_symbolic import pair, symbolic, BUDGET

        reads = ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr0", "%2:_(i32) = G_XOR %0, %1"]
        zero = ["%2:_(i32) = G_CONSTANT i32 0"]
        texts = [fx.module({"f": [*body, "$vgpr0 = COPY %2(i32)", RETURN]}) for body in (zero, reads)]
        for text in texts:
            self.assertIsNone(legal_mir.errors(fx.LLC, text))
        graphs, request = pair(texts)
        self.assertEqual(len(region_program.admissible(request)), 1)
        self.assertEqual(symbolic.refute(graphs, request, budget=BUDGET)["status"], "none")
        for lines in fx.pairs()["and_zero_exchanged"]:
            self.assertIsNone(legal_mir.errors(fx.LLC, fx.module({"f": lines})))

    def test_batch_separates_policies_for_the_same_text(self):
        left, right = (case_of(snapshots(), "overflow") for _ in range(2))
        left.contract["entryPolicy"] = "gmir-entry-v1"
        self.assertNotEqual(regions.profile_key(right.contract),
                            regions.profile_key(dict(right.contract, semanticProfile=profiles.profile_name(True))))
        left.cache_domain = profiles.cache_domain(left.contract)
        text = "inputs %x:_(i32)\n%r:_(i32) = G_ADD %x, %x\nret %r\n=>\nret %x\n"
        with tempfile.TemporaryDirectory() as tmp, patch("verify.verify_batch", side_effect=[
                [dict(status="UNKNOWN")], [dict(status="PROVED")]]) as verify:
            batch = regions.Batch(Path(tmp), "diff", cache=False)
            batch.prove_texts([(left, text), (right, text), (left, text)], "context")
            batch.prove_texts([(right, text)], "context")
            self.assertEqual(verify.call_count, 2)
            self.assertNotEqual(verify.call_args_list[0].args[0], verify.call_args_list[1].args[0])
            self.assertEqual(set(gisel.directions(batch)), {text})
            self.assertEqual(batch.answers[regions.profile_key(left.contract)][text]["status"], "UNKNOWN")
            self.assertEqual(batch.answers[regions.profile_key(right.contract)][text]["status"], "PROVED")

    @fx.real_library_check
    def test_function_boundary(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = [root / name for name in ("old.mir", "new.mir")]
            for path, text in zip(paths, snapshots(), strict=True):
                self.assertIsNone(legal_mir.errors(fx.LLC, text))
                path.write_text(text)
            out = root / "out"
            run = gmir("diff", *paths, "--forward", "--output", out)
            self.assertEqual(run.returncode, 0, run.stderr)
            rows = json.loads((out / "report.json").read_bytes())["functions"]
            self.assertEqual(region_replay.strict(out)["status"], "ACCEPTED")
            for name, (_, _, want) in examples().items():
                with self.subTest(name=name):
                    row = rows[name]
                    folder, = out.glob(f"evidence/*-{name}")
                    request = json.loads((folder / "contract.json").read_bytes())
                    self.assertEqual(request["entryPolicy"], "gmir-entry-v2")
                    if want is None:
                        self.assertNotIn(row["status"], {"PROVED", "REFUTED"}, row)
                        continue
                    self.assertEqual((row["status"], row["scope"]), (want, "Function"), row.get("function"))
                    self.assertIn("GMIR.EntryContract.Holds", row["function"]["theorem"])
                    if want == "REFUTED":
                        required = {x["location"] for x in request["entry"]["inputs"] if x["origin"] == "physicalLiveIn"}
                        self.assertTrue(required and required <= row["function"]["inputs"].keys())
                        self.reject(folder, "refutation.json", lambda doc: doc["inputs"].pop(min(required)))
                        self.reject(folder, "refutation.json", lambda doc: doc["inputs"].update({min(required): "poison"}))
                        self.reject(folder, "contract.json", lambda doc: doc.update(admissible={"and": []}))
                    self.reject(folder, "contract.json", lambda doc: doc.update(entryPolicy="gmir-entry-v1"))

    def reject(self, folder, name, change):
        forged = shutil.copytree(folder, Path(tempfile.mkdtemp(dir=folder.parent)) / folder.name)
        edit(forged, name, change)
        reseal(forged)
        with self.assertRaises((RegionError, proof.Rejected)):
            region_replay.strict(forged)
