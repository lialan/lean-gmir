"""Frozen gfx1250 opcode batch. Record the running product without feeding it expected answers."""
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest

import native_report
import region_fixtures as fx
from gfx1250 import capture
from slots import each, slot
from test_region_report import replay
from test_regions import gmir

FROZEN = "1e4cc977e42b6f81ab9079aae85b5ad3ca64f18518f8d34e79593f1d8f4d783f"
TARGET = ["-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-mattr=+wavefrontsize32"]
PASSES = {"legalizer", "amdgpu-prelegalizer-combiner", "amdgpu-postlegalizer-combiner", "amdgpu-regbank-combiner"}


@fx.real_library_check
class Freeze(unittest.TestCase):
    def check_target(self, recipe, data):
        self.assertEqual(capture.representation(data), recipe["representation"])
        triple, cpu, features = [arg.split("=", 1)[1] for arg in recipe["target"]]
        self.assertIn(f'target triple = "{triple}"', data.decode())
        self.assertIn(f'"target-cpu"="{cpu}" "target-features"="{features}"', data.decode())

    def snapshots(self, ledger, source, llc):
        archive = capture.DOCS / "snapshots.tar.xz"
        self.assertEqual(capture.sha(archive.read_bytes()), ledger["archiveSHA256"])
        recipes = ledger["snapshots"]
        with tarfile.open(archive) as files:
            self.assertCountEqual(files.getnames(), [name + ".mir" for name in recipes])
            files.extractall(source, filter="data")
        bodies = {}
        for name, recipe in recipes.items():
            data = (source / (name + ".mir")).read_bytes()
            self.assertEqual(capture.sha(data), recipe["sha256"], name)
            self.assertEqual(recipe["repeatSHA256"], recipe["sha256"], name)
            self.assertEqual(recipe["machineVerifier"], [0, 0], name)
            self.assertEqual(capture.sha(capture.source_of(recipe).read_bytes()), recipe["inputSHA256"])
            self.check_target(recipe, data)
            capture.verify(llc, recipe["target"], data)
            bodies[name] = capture.bodies(data)
        return bodies

    def inventory(self, ledger, bodies):
        numbers = dict(C=range(1, 5), D=range(4), E=range(1, 5), G=range(1, 9),
                       H=range(1, 3), I=range(1, 3), J=range(1, 3))
        self.assertCountEqual([row["id"] for row in ledger["cases"]],
                              [f"{group}{n}-{k}" for group, ns in numbers.items() for n in ns for k in "PRB"])
        self.assertEqual(sum(len(row["functions"]) for row in ledger["upstream"]), 89)
        actual, stages = set(), set()
        recipes = ledger["snapshots"]
        pairs = ledger["cases"] + ledger["companions"] + ledger["misses"] + ledger["upstream"]
        self.assertEqual(len(pairs), len({row["id"] for row in pairs}))
        self.assertEqual(set(recipes), {row[k] for row in pairs for k in ("before", "after")})
        for row in pairs:
            a, b = row["before"], row["after"]
            left, right = recipes[a], recipes[b]
            self.assertEqual(left["target"], TARGET)
            self.assertEqual(left["runPass"], "none")
            if row.get("refusal") == "target":
                self.assertNotEqual(right["target"], TARGET)
            else:
                self.assertEqual(right["target"], TARGET)
            if right["runPass"] != "none":
                self.assertEqual(left["input"], right["input"])
                self.assertIn(right["runPass"], PASSES)
            if "functions" in row:
                self.assertIn(right["runPass"], PASSES)
                self.assertEqual(capture.source_of(left), capture.DOCS / "upstream" / Path(row["source"]).name)
                self.assertEqual(list(bodies[a]), row["functions"])
                self.assertEqual(list(bodies[b]), row["functions"])
                for name in row["functions"]:
                    if bodies[a][name] == bodies[b][name]:
                        self.assertEqual(row["misses"][name]["state"], "BLOCKED")
                        self.assertTrue(row["misses"][name]["reason"])
                continue
            name = row["function"]
            self.assertEqual(list(bodies[a]), [name])
            self.assertEqual(list(bodies[b]), [name])
            self.assertNotEqual(bodies[a], bodies[b])
            if "state" in row:
                self.assertEqual(row["state"], "BLOCKED")
                self.assertIn(right["runPass"], PASSES)
                self.assertNotIn(row["opcode"], bodies[b][name])
                self.assertTrue(row["reason"])
                continue
            kind = row["id"][-1]
            self.assertEqual(row["expected"], dict(P="PROVED", R="REFUTED", B="UNSUPPORTED")[kind])
            self.assertEqual(bool(row["refusal"]), kind == "B")
            self.assertEqual(row["scope"], None if kind == "B" else "Function")
            self.assertTrue(row["rationale"])
            facts = capture.observed(bodies[b][name])
            self.assertEqual(facts, {key: row[key] for key in facts})
            self.assertEqual(capture.observed(bodies[a][name])["observations"], row["observations"])
            self.assertTrue(row["operations"])
            for op in row["operations"]:
                self.assertTrue(op["observedResults"])
            if kind == "P":
                self.assertEqual(row["opcode"], row["operations"][0]["opcode"])
                if right["runPass"] != "none":
                    self.assertEqual(right["runPass"], row["stage"])
                    self.assertNotIn(row["opcode"], bodies[a][name])
                    actual.add(row["opcode"])
                    stages.add(row["stage"])
        self.assertCountEqual([r["id"] for r in ledger["companions"] if r["id"].startswith("shift")],
                              [f"shift{k}-P" for k in range(1, 4)])
        self.assertEqual(stages, PASSES)
        self.assertEqual(len(actual), 16)
        self.assertEqual(actual, {row["opcode"] for row in ledger["cases"]})
        return pairs

    def test_baseline(self):
        raw = (capture.DOCS / "cases.json").read_bytes()
        self.assertEqual(capture.sha(raw), FROZEN)
        ledger = json.loads(raw)
        self.assertEqual(ledger["llvm"], capture.PIN)
        llc = os.environ["GMIR_LLC"]
        compiler = capture.toolchain(llc, os.environ["GMIR_IR_TOOLS"])
        for tool, frozen in ledger["compiler"].items():
            self.assertEqual(compiler[tool]["version"], frozen["version"], tool)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        source, outputs = Path(tmp.name) / "inputs", Path(tmp.name) / "raw"
        source.mkdir()
        outputs.mkdir()
        bodies = self.snapshots(ledger, source, llc)
        pairs = self.inventory(ledger, bodies)
        # Regenerate both ends of each real Package C change from the same LLVM input.
        for pair in pairs:
            if (pair["id"].startswith(("C", "D", "E", "shift")) and pair.get("expected") == "PROVED"
                    and ledger["snapshots"][pair["after"]]["runPass"] != "none"):
                for name in (pair["before"], pair["after"]):
                    live = capture.capture(llc, ledger["snapshots"][name])
                    self.check_target(ledger["snapshots"][name], live)
                    self.assertEqual(capture.bodies(live), bodies[name], name)

        def answer(pair):
            out = outputs / pair["id"]
            with slot():
                native_report.completed(gmir(*(word.format(**pair) for word in ledger["compare"]), "--output", out, cwd=source))
                return native_report.functions(out), {x["name"]: x for x in native_report.accepted(out, replay(out))}
        for pair, (rows, again) in zip(pairs, each(answer, pairs), strict=True):
            key = pair["id"]
            self.assertCountEqual(list(rows), pair["functions"] if "functions" in pair else [pair["function"]])
            for name, row in rows.items():
                with self.subTest(key, function=name):
                    status = row["status"]
                    if status == native_report.UNCHANGED:
                        self.assertIn("functions", pair)
                        continue
                    self.assertEqual(again[name]["claim"]["status"], status)
                    if status not in native_report.DECIDED:
                        self.assertIn(status, ("UNSUPPORTED", "UNKNOWN"), row)
                        self.assertTrue(row["reason"], row)
                    elif "expected" in pair:
                        self.assertEqual(status, pair["expected"], row)
                    if status in native_report.DECIDED:
                        contract = ledger["contract"]
                        self.assertEqual((row["scope"], row["direction"], row["requestedProfile"]), ("Function", contract["direction"], contract["profile"]))
                        # A claim that does not need the entry contract has no policy.
                        self.assertIn(row.get("entryPolicy"), (None, contract["entry"]))
                    # The groups with a Lean model. The other ones must have no wrong verdict.
                    if "expected" in pair and key.startswith(("C", "D", "E", "shift")):
                        self.assertEqual(status, pair["expected"], row)
                    if status == "REFUTED" and key.startswith(("C", "D", "E")):
                        self.check_inputs(key, row["function"]["inputs"])

    def check_inputs(self, key, inputs):
        """The two operations differ for the input of each counterexample."""
        if key in ("C1-R", "C3-R"):
            self.assertEqual(inputs["$vgpr0"], 0)
        elif key == "C2-R":
            self.assertGreater(64 - inputs["$vgpr0_vgpr1"].bit_length(), 32)
        elif key == "C4-R":
            x = inputs["$vgpr0_vgpr1"]
            self.assertEqual(x & 0xffffffff, 0)
            self.assertNotEqual(x >> 32, 0)
        elif key.startswith("D"):
            k, x = int(key[1]), inputs["$vgpr0"]
            self.assertNotEqual(x >> (8 * k) & 255, x >> (8 * (k ^ 1)) & 255)
        elif key == "E1-R":
            x = inputs["$vgpr0"] & 0xffff
            signed = x - 65536 if x >= 32768 else x
            self.assertNotEqual(min(max(signed, -12), 17) & 0xffff, sorted((x, 0xfff4, 17))[1])
        elif key == "E2-R":
            self.assertTrue(17 <= inputs["$vgpr0"] < 1 << 31)
        elif key == "E3-R":
            self.assertNotEqual(inputs["$vgpr0"] & 0x8000, 0)
        elif key == "E4-R":
            self.assertGreater(inputs["$vgpr0"], 12)

    def test_unknown_byte_is_not_legal_mir(self):
        # Outside the 78 legal comparisons. LLVM rejects the name before MachineVerifier.
        with tarfile.open(capture.DOCS / "snapshots.tar.xz") as files:
            data = files.extractfile("D0.pass.mir").read()
        invalid = data.replace(b"G_AMDGPU_CVT_F32_UBYTE0", b"G_AMDGPU_CVT_F32_UBYTE4")
        run = subprocess.run([os.environ["GMIR_LLC"], *TARGET, "-run-pass=none", "-verify-machineinstrs",
                              "-x", "mir", "-", "-o", os.devnull], input=invalid, capture_output=True)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn(b"unknown machine instruction name 'G_AMDGPU_CVT_F32_UBYTE4'", run.stderr)
