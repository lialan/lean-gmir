"""Phase 2.11 A and F. Real, bank-selected GMIR at the function verifier boundary."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import region_graph
import region_replay
from test_region_report import replay
from test_regions import gmir

FIXTURE = fx.ROOT / "tests/gmir/fixtures/phase211-smin3"
TARGET = ["-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-mattr=+wavefrontsize32"]
PIN = "37a1706d0eac1774701a0a44d9fb4fa542f56fde"
RETURN = ["$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"]


class VGPRPairs:
    """Run and replay both sides of a gfx1250 pair returning one i32 in vgpr0."""
    @classmethod
    def setUpClass(cls):
        from docs.gfx1250.capture import verify
        from test_choice_production import run_texts

        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name) / "pairs"
        cls.texts = [fx.module({name: fx.number(body[side] + RETURN) for name, *body, _ in cls.pairs()})
                     for side in (0, 1)]
        for text in cls.texts:
            verify(fx.LLC, TARGET, text.encode())
        cls.rows, checked = run_texts(cls.root, cls.texts)
        cls.again = {Path(r["evidence"]).name.split("-", 1)[1]: r for r in checked}

    def evidence(self, name):
        path, = self.root.glob(f"out/evidence/*-{name}")
        return path


class Baseline(unittest.TestCase):
    def test_regbank_combiner(self):
        header = Path(fx.LLC).resolve().parents[1] / "include/llvm/Support/VCSRevision.h"
        self.assertIn(PIN, header.read_text())
        for side in ("before", "after"):
            path = FIXTURE / f"{side}.mir"
            run = subprocess.check_output(
                [fx.LLC, *TARGET, "-global-isel=1", f"-stop-{side}=amdgpu-regbank-combiner",
                 "input.ll", "-o", "-"], cwd=FIXTURE)
            self.assertEqual(run, path.read_bytes())
            subprocess.run([fx.LLC, *TARGET, "-run-pass=none", "-verify-machineinstrs",
                            path, "-o", os.devnull], check=True)
            for width in (16, 32):
                self.assertEqual(run.count(f":vgpr(i{width}) = G_SMIN ".encode()), 2 if side == "before" else 0)
                self.assertEqual(run.count(f":vgpr(i{width}) = G_AMDGPU_SMIN3 ".encode()), int(side == "after"))
            self.assertEqual(run.count(b"SI_RETURN implicit $vgpr0"), 2)

    @fx.real_library_check
    def test_function_limit(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "result"
            run = gmir("diff", FIXTURE / "before.mir", FIXTURE / "after.mir", "--forward", "--output", out)
            self.assertEqual(run.returncode, 0, run.stderr)
            report = json.loads((out / "report.json").read_bytes())
            self.assertEqual(report["counts"], {"PROVED": 2})
            self.assertEqual(report["summary"]["attempted"], 2)
            manifests = region_replay.strict(out)["manifests"]
            self.assertEqual([r["function"]["status"] for r in manifests], ["PROVED", "PROVED"])
            code, answer, error = replay(out)
            self.assertEqual(code, 0, error)
            self.assertEqual(answer["status"], "ACCEPTED")
            self.assertEqual(len(answer["manifests"]), 2)
            checked = {Path(r["evidence"]).name.split("-", 1)[1]: r for r in answer["manifests"]}
            after = (FIXTURE / "after.mir").read_text()
            originals = region_graph.read_functions(after)
            types = {"min16": "i16", "min32": "i32"}
            self.assertEqual(set(report["functions"]), set(types))
            for name, row in report["functions"].items():
                self.assertEqual(row["semanticProfile"], "gmir-v1")
                for side in ("source", "target"):
                    rep = row[side]["representation"]
                    self.assertEqual(rep["kind"], "gmir")
                    self.assertEqual(rep["stage"], dict(isSSA=True, legalized=True, regBankSelected=True,
                                                        selected=False, failedISel=False))
                self.assertEqual(row["targetCompatibility"]["status"], "same")
                self.assertEqual(row["targetCompatibility"]["statements"], "target-specific")
                required = row["semanticExtensions"]
                model, = required
                self.assertEqual(model["id"], "amdgpu-gmir-v1")
                self.assertEqual(row["source"]["semanticExtensions"], [])
                self.assertEqual(row["target"]["semanticExtensions"], required)
                self.assertEqual(row["regions"][0]["semanticExtensions"], required)
                self.assertEqual(row["regions"][0]["status"], "REGION_PROVED")
                self.assertEqual(row["gaps"], [])
                self.assertEqual(row["profiles"]["old"], row["profiles"]["new"])
                self.assertEqual((row["captureSource"], row["pairCheck"]), ("supplied", "not-run"))
                observation, = row["observations"]
                for side in ("old", "new"):
                    machine = row["machines"][side]
                    self.assertEqual((machine["targetId"], machine["waveSize"], machine["modelPin"]),
                                     ("amdgcn-amd-amdhsa/gfx1250", 32, PIN))
                    self.assertEqual(observation[side], dict(loc="$vgpr0", type="i32"))
                self.assertEqual(row["function"]["status"], "PROVED")
                again = checked[name]
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                 ("ACCEPTED", "PROVED", "PROVED"))
                path, = out.glob(f"evidence/*-{name}/graph.new.json")
                manifest = json.loads(path.with_name("manifest.json").read_bytes())
                self.assertTrue(manifest["functionHash"])
                self.assertIsNone(manifest["refutationHash"])
                graph = json.loads(path.read_bytes())
                first, last = (inst for inst in graph["instrs"] if inst["opKey"] == "G_SMIN")
                raw = region_graph.graph_of(after, name, "new")
                op, = (inst for inst in raw.instrs if inst["id"] == last["id"])
                self.assertEqual(op["opKey"], "G_AMDGPU_SMIN3")
                self.assertEqual(op["semanticOrigin"], dict(instruction=op["id"], opcode=op["opKey"], model=model))
                region, = json.loads(path.with_name("regions.json").read_bytes())["regions"]
                self.assertEqual(region["source"]["semanticExtensions"], [])
                self.assertEqual(region["target"]["semanticExtensions"], required)
                plan = json.loads(path.with_name("proof-plan.json").read_bytes())
                for kind in ("apply", "root"):
                    node, = (n for n in plan["nodes"] if n["kind"] == kind)
                    self.assertEqual(node["semanticExtensions"], required)
                self.assertEqual(op["defs"], [types[name]])
                self.assertEqual([read["type"] for read in op["reads"]], [types[name]] * 3)
                self.assertEqual(op["effects"]["unknowns"], ["missing-semantic-justification"])
                self.assertEqual(first["origin"], last["origin"])
                original = originals[name]["body"][first["origin"]["line"]]
                self.assertEqual(original["opcode"], "G_AMDGPU_SMIN3")
                instance, = json.loads(path.with_name("instances.json").read_bytes())["instances"]
                self.assertEqual(instance["semanticExtensions"], required)
                self.assertEqual(instance["raw"]["new"]["sha256"],
                                 hashlib.sha256(((original["text"] + "\n") * 2).encode()).hexdigest())
                self.assertTrue(first["id"].startswith(last["id"] + ".G_AMDGPU_SMIN3."))
                for inst in (first, last):
                    self.assertEqual(inst["semanticOrigin"], op["semanticOrigin"])
                    self.assertEqual(inst["semanticOrigin"],
                                     dict(instruction=last["id"], opcode="G_AMDGPU_SMIN3", model=model))
                    self.assertEqual(inst["defs"], [types[name]])
                    self.assertEqual([read["type"] for read in inst["reads"]], [types[name]] * 2)
                    self.assertIsNone(inst["effects"])
                self.assertEqual(last["reads"][0]["def"], first["id"] + "#0")
                old = json.loads(path.with_name("graph.old.json").read_bytes())
                inner, outer = (inst for inst in old["instrs"] if inst["opKey"] == "G_SMIN")
                self.assertEqual(outer["reads"][0], {"def": inner["id"] + "#0", "type": types[name]})
                # The two captures have identical input copies and truncations before the fold.
                self.assertEqual(op["reads"], [*inner["reads"], outer["reads"][1]])
                self.assertEqual(first["reads"], inner["reads"])
                self.assertEqual(last["reads"][1], outer["reads"][1])
                self.assertEqual((row["status"], row.get("reason"), row["scope"], row["basis"]),
                                 ("PROVED", None, "Function", "function-theorem"))

    def test_frozen_inventory(self):
        frozen = (fx.ROOT / "docs/phase211/cases.json").read_bytes()
        self.assertEqual(hashlib.sha256(frozen).hexdigest(),
                         "83234b37301c63d31a1f357c5b92a2f2cf336dddb64c443058ea59598f37c88b",
                         "Record the LLVM or contract reason for any change to the Phase 2.11 freeze")
        plan = json.loads(frozen)
        self.assertEqual(plan["llvm"], PIN)
        rows = plan["cases"]
        self.assertEqual(len(rows), len({row["id"] for row in rows}))
        self.assertEqual({row["section"] for row in rows}, set(range(4, 10)))
        self.assertEqual(len({row["mutation"] for row in rows if row["id"].startswith("E-T")}), 12)
        for width in (16, 32):
            functions = [row for row in rows if row["section"] == 8 and row.get("width") == width]
            self.assertEqual({row["id"] for row in functions}, {f"F{i:02}-s{width}" for i in range(1, 16)})
            for row in functions:
                self.assertIn(row["expected"], ("PROVED", "REFUTED"))
                self.assertEqual((row["scope"], row["strictReplay"]), ("Function", "ACCEPTED"))
        inventory = plan["genericInventory"]
        raw = (fx.ROOT / "integration/opcodes.txt").read_bytes()
        self.assertEqual(len(set(raw.splitlines())), 283)
        self.assertEqual(inventory, dict(path="integration/opcodes.txt", count=283,
                                         sha256=hashlib.sha256(raw).hexdigest()))
