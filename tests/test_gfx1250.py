"""Frozen gfx1250 opcode batch. Record the running product without feeding it expected answers."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest

import region_fixtures as fx
import dependencies
import families
import verdicts
from region_core import schema
from worker import digest
from docs.gfx1250 import capture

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
            self.assertEqual(capture.sha(Path(recipe["input"]).read_bytes()), recipe["inputSHA256"])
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
                self.assertEqual(Path(left["input"]), capture.DOCS / "upstream" / Path(row["source"]).name)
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

    def check_claim(self, ledger, pair, row, evidence):
        """Bind a replayed function claim to the frozen machine and output boundary."""
        contract = json.loads((evidence / "contract.json").read_bytes())
        self.assertEqual(digest(contract), row["contractHash"])
        self.assertEqual(row["scope"], "Function")
        self.assertEqual(ledger["contract"]["schema"], "ComparisonContract/v2")
        schema.check(contract, "ComparisonContract/v3")
        for field, expected in (("direction", "direction"), ("semanticProfile", "profile"), ("entryPolicy", "entry")):
            self.assertEqual(row[field], contract[field])
            self.assertEqual(contract[field], ledger["contract"][expected])
        for side, part, snapshot in (("old", "source", "before"), ("new", "target", "after")):
            machine = contract["machines"][side]
            self.assertEqual(machine["targetId"], "amdgcn-amd-amdhsa/gfx1250")
            self.assertEqual(machine["waveSize"], 32)
            self.assertEqual(machine["modelPin"], ledger["llvm"])
            recipe = ledger["snapshots"][pair[snapshot]]
            self.assertEqual(contract[part]["representation"]["stage"], recipe["representation"])
            if "observations" in pair:
                self.assertEqual([obs[side]["loc"] for obs in contract["observations"]], pair["observations"])

    def test_baseline(self):
        raw = (capture.DOCS / "cases.json").read_bytes()
        self.assertEqual(capture.sha(raw), FROZEN)
        ledger = json.loads(raw)
        self.assertEqual(ledger["llvm"], capture.PIN)
        llc = os.environ["GMIR_LLC"]
        compiler = capture.toolchain(llc, os.environ["GMIR_IR_TOOLS"])
        for tool, frozen in ledger["compiler"].items():
            self.assertEqual(compiler[tool]["version"], frozen["version"], tool)
        ci = fx.ROOT / ".build/phase21/ci"
        ci.mkdir(parents=True, exist_ok=True)
        work = Path(tempfile.mkdtemp(dir=ci))
        source, outputs = work / "inputs", work / "raw"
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
        jobs = {row["id"]: dict(command=[word.format(**row) for word in ledger["compare"]]) for row in pairs}
        (source / "jobs.json").write_text(json.dumps(jobs, indent=2) + "\n")
        commands = verdicts.plan(jobs, source, True)
        outputs.mkdir()
        verdicts.capture_commands(fx.ROOT, commands, outputs, 1, dict(os.environ, GMIR_COMPOSERS="1"))
        # Use actual signed-off input identities and strict replay, changing only the expectation.
        from test_preisel import benchmark, preisel
        _, frozen = preisel.load()
        for key, opposite in (("C1-P", "REFUTED"), ("C1-R", "PROVED")):
            pair, = (r for r in pairs if r["id"] == key)
            row, = (r for r in frozen if r["population"] == "opcode-cases" and r["origin"] == key)
            inputs = [(source / (pair[side] + ".mir")).read_bytes() for side in preisel.SIDES]
            self.assertEqual(list(map(capture.sha, inputs)), row["inputSHA256"])
            actual = benchmark.result_of(dict(row, expected=opposite), outputs / key, inputs)
            self.assertEqual((actual["verdict"], actual["replay"]), (row["expected"], "ACCEPTED"))
        args = argparse.Namespace(inputs=source, outputs=outputs, out=work / "read",
                                  only="", replay=True, checkout=fx.ROOT)
        self.assertFalse(verdicts.read(args))
        rows = json.loads((args.out / "verdicts.json").read_bytes())
        self.assertEqual(rows.keys(), jobs.keys())
        product = dict(checkerFilesSHA256=digest(dependencies.checker_files()), searchSHA256=dependencies.search_digest())
        results = dict(**product, compiler=compiler, casesSHA256=FROZEN, revision=os.getenv("GITHUB_SHA"),
                       run=os.getenv("GITHUB_RUN_ID"), stageBase=ledger["stageBase"],
                       baseline=all(ledger[k] == v for k, v in product.items()), comparisons={})
        for pair in pairs:
            key = pair["id"]
            result = rows[key]
            self.assertEqual(result["code"], 0, key)
            functions = result["answer"]["functions"]
            self.assertCountEqual(list(functions), pair["functions"] if "functions" in pair else [pair["function"]])
            out = outputs / key / "out"
            index = json.loads((out / "run.json").read_bytes())
            evidence = {item["function"]: out / item["path"] for item in index["manifests"]}
            clock, = map(json.loads, (out / "timing.jsonl").read_text().splitlines())
            self.assertGreaterEqual(clock["verify_wall_ms"], 0)
            self.assertGreater(clock["peak_rss_bytes"], 0)
            summary = {}
            for name, row in functions.items():
                status = row["status"]
                self.assertNotEqual(status, "TOOL_ERROR", key)
                reason = row.get("reason") or (row.get("function") or {}).get("reason")
                # A local result can leave the first function blocker only in coverage.
                if status in ("REGIONS_PROVED", "REGIONS_REFUTED") and not reason and row["gaps"]:
                    reason = row["gaps"][0]["name"]
                if status in ("UNSUPPORTED", "UNKNOWN", "INVALID_INPUT"):
                    self.assertTrue(reason, key)
                if key in ("regbankcombiner-smed3", "regbankcombiner-umed3") and name != "test_uniform_min_max":
                    self.assertEqual((status, reason), ("UNSUPPORTED", "no observable output"), (key, name))
                if pair in ledger["cases"]:
                    # Check the actual target of R too. It can differ from the opcode under test.
                    ops = [families.target_operation(i["opcode"]) for i in pair["operations"]]
                    if pair["refusal"] or any(op is None or not op.lean for op in ops):
                        self.assertEqual(status, "UNSUPPORTED", key)
                        self.assertNotIn((row.get("function") or {}).get("status"), ("PROVED", "REFUTED"), key)
                    if key.startswith(("C", "D", "E")):
                        self.assertEqual(status, pair["expected"], key)
                        if not pair["refusal"]:
                            self.assertEqual(row["function"]["status"], status, key)
                            self.assertEqual(verdicts.finished(outputs / (key + ".replay")).returncode, 0, key)
                        if status == "REFUTED":
                            inputs = row["function"]["inputs"]
                            if key in ("C1-R", "C3-R"):
                                self.assertEqual(inputs["$vgpr0"], 0, key)
                            elif key == "C2-R":
                                self.assertGreater(64 - inputs["$vgpr0_vgpr1"].bit_length(), 32, key)
                            elif key == "C4-R":
                                x = inputs["$vgpr0_vgpr1"]
                                self.assertEqual(x & 0xffffffff, 0, key)
                                self.assertNotEqual(x >> 32, 0, key)
                            elif key.startswith("D"):
                                k, x = int(key[1]), inputs["$vgpr0"]
                                self.assertEqual(ops[0].name, f"G_AMDGPU_CVT_F32_UBYTE{k ^ 1}")
                                self.assertNotEqual(x >> (8 * k) & 255, x >> (8 * (k ^ 1)) & 255, key)
                            elif key == "E1-R":
                                x = inputs["$vgpr0"] & 0xffff
                                signed = x - 65536 if x >= 32768 else x
                                self.assertNotEqual(min(max(signed, -12), 17) & 0xffff,
                                                    sorted((x, 0xfff4, 17))[1], key)
                            elif key == "E2-R":
                                self.assertTrue(17 <= inputs["$vgpr0"] < 1 << 31, key)
                            elif key == "E3-R":
                                self.assertNotEqual(inputs["$vgpr0"] & 0x8000, 0, key)
                            elif key == "E4-R":
                                self.assertGreater(inputs["$vgpr0"], 12, key)
                    refusal = pair["refusal"]
                    if refusal == "target":
                        enabled = any(op is not None and op.lean for op in ops)
                        self.assertIn("capability unavailable" if enabled else "target-mismatch", reason, key)
                    elif refusal:
                        expected = "shape" if "LLT" in refusal else {
                            "implicit operand": "operand or effect", "flags": "flag",
                            "extension proof": "extension proof", "opcode": "unmodeled-target-opcode"}[refusal]
                        self.assertIn(expected, reason, key)
                if key.startswith("shift") and pair in ledger["companions"]:
                    k = int(key[5])
                    self.assertIn(f"G_CONSTANT i32 {8 * k}\n", bodies[pair["before"]][name])
                    self.assertIn("G_AMDGPU_CVT_F32_UBYTE0 %shift", bodies[pair["before"]][name])
                    self.assertEqual(pair["opcode"], f"G_AMDGPU_CVT_F32_UBYTE{k}")
                    self.assertEqual((status, row["function"]["status"]), ("PROVED", "PROVED"), key)
                    self.assertEqual(verdicts.finished(outputs / (key + ".replay")).returncode, 0, key)
                if status in ("PROVED", "REFUTED"):
                    if "expected" in pair:
                        self.assertEqual(status, pair["expected"], key)
                    self.check_claim(ledger, pair, row, evidence[name])
                summary[name] = dict(status=status, reason=reason, scope=row.get("scope"),
                                     gaps=row.get("gaps"), diagnostics=row.get("diagnostics"))
            results["comparisons"][key] = dict(functions=summary, timing=clock,
                                               replayCode=verdicts.finished(outputs / (key + ".replay")).returncode)
        (work / "results-A.json").write_text(json.dumps(results, indent=2) + "\n")

    def test_unknown_byte_is_not_legal_mir(self):
        # Outside the 78 legal comparisons. LLVM rejects the name before MachineVerifier.
        with tarfile.open(capture.DOCS / "snapshots.tar.xz") as files:
            data = files.extractfile("D0.pass.mir").read()
        invalid = data.replace(b"G_AMDGPU_CVT_F32_UBYTE0", b"G_AMDGPU_CVT_F32_UBYTE4")
        run = subprocess.run([os.environ["GMIR_LLC"], *TARGET, "-run-pass=none", "-verify-machineinstrs",
                              "-x", "mir", "-", "-o", os.devnull], input=invalid, capture_output=True)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn(b"unknown machine instruction name 'G_AMDGPU_CVT_F32_UBYTE4'", run.stderr)
