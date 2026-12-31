"""Capture pairs, the saved directory entry and the profile rules."""
import copy
import json
from pathlib import Path
import re
import shutil
import tempfile
import unittest

import region_fixtures as fx
import region_capture as rc
from test_regions import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

LLC = fx.LLC
NAMES = ("chain-n10", "chain-n100", "count-mask")
COMMAND = "llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -mattr=+wavefrontsize32 -run-pass=" + fx.PASS + " %s"


def function(name):
    return "count_mask" if name == "count-mask" else "long_chain"


class Frames(unittest.TestCase):
    def check(self, name="chain-n10", **kw):
        s = kw.pop("texts", None) or fx.saved(name)
        kw = {**dict(first=fx.PASS, last=fx.PASS), **kw}
        return rc.pair_check(s["before"], s["after"], s["log"], function(name), **kw)

    def test_frozen_files(self):
        import hashlib
        for name in NAMES:
            for line in (fx.FROZEN / name / "SHA256SUMS").read_text().splitlines():
                sha, file = line.split()
                data = (fx.FROZEN / name / file).read_bytes()
                self.assertEqual(hashlib.sha256(data).hexdigest(), sha, f"{name}/{file}")


class Directory(unittest.TestCase):
    """E08, E26 and E34: saved directories without a compiler."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def check(self, sides, code=0, **kw):
        k = len(list(self.root.iterdir()))
        source = fx.offline(self.root / f"in{k}", sides, **kw)
        run = gmir("offline", source, "--output", self.root / f"out{k}", "--no-cache")
        self.assertEqual(run.returncode, code, run.stderr)
        if code:
            return run.stderr
        return json.loads((self.root / f"out{k}" / "report.json").read_text())

    @real_library_check
    def test_verdict_follows_the_output(self):
        good = fx.saved("chain-n10")
        lie = "# CHECK-LABEL: name: long_chain\n# CHECK: G_CONSTANT i32 99\n# CHECK-NOT: G_XOR\n"
        good = {k: v if k == "log" else lie + v for k, v in good.items()}
        bad = dict(good, after=re.sub(r"G_CONSTANT i32 15\b", "G_CONSTANT i32 14", good["after"]))
        self.assertNotEqual(bad["after"], good["after"])
        bad.pop("log")
        sides = dict(base=good, patched=bad)
        source = fx.offline(self.root / "in", sides)
        out = self.root / "out"
        run = gmir("offline", source, "--strict-ci", "--output", out)
        self.assertEqual(run.returncode, 4, run.stderr)
        report = json.loads((out / "report.json").read_text())
        self.assertEqual(report["engine"], "llvm-cpp")
        self.assertEqual(report["counts"], {"PROVED": 1, "REFUTED": 1})
        self.assertEqual(report["libraryChecks"], 1)
        self.assertEqual([r["build"] for r in report["runs"]], ["base", "patched"])
        for r in report["runs"]:
            row = r["functions"]["long_chain"]
            self.assertEqual(row["scope"], "Function")
            self.assertEqual(row["comparison"], r["comparison"])
        shutil.rmtree(source)
        replay = gmir("replay", "--strict", "--evidence", out)
        self.assertEqual(replay.returncode, 0, replay.stderr)
        self.assertEqual(json.loads(replay.stdout), dict(status="ACCEPTED", summary=report["summary"],
                                                       libraryChecks=1))
        rows = [r["functions"]["long_chain"] for r in report["runs"]]
        self.assertEqual([r["status"] for r in rows], ["PROVED", "REFUTED"])
        self.assertEqual([(r["captureSource"], r["pairCheck"]) for r in rows],
                         [("paired-replay", "pass"), ("supplied", "not-run")])
        self.assertEqual([r["comparison"] for r in report["runs"]],
                         ["base.after_refines_base.before", "patched.after_refines_patched.before"])
        self.assertEqual([r["regions"][0]["status"] for r in rows], ["REGION_PROVED", "REGION_REFUTED"])

    @real_library_check
    def test_offline_strict_pairing(self):
        saved = fx.saved("chain-n10")
        source = fx.offline(self.root / "in", dict(base=saved, patched=fx.saved("count-mask")))
        out = self.root / "out"
        run = gmir("offline", source, "--output", out, "--diff-only")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(json.loads(run.stdout)["counts"], {"GMIR_CHANGE": 2})
        replay = gmir("replay", "--strict", "--evidence", out)
        self.assertEqual(replay.returncode, 0, replay.stderr)
        self.assertEqual(json.loads(replay.stdout)["libraryChecks"], 0)
        second = out / "run-1"
        for file, reason in (("capture.json", "mismatched capture.json"), ("patched.log", "offline log digest"),
                             ("right.mir", "offline snapshot digest")):
            with self.subTest(file=file):
                path = second / file
                data = path.read_bytes()
                path.write_bytes(data + b" ")
                replay = gmir("replay", "--strict", "--evidence", out)
                self.assertNotEqual(replay.returncode, 0)
                self.assertIn(reason, replay.stderr)
                path.write_bytes(data)
        replay = gmir("replay", "--strict", "--evidence", out / "run-0")
        self.assertNotEqual(replay.returncode, 0)
        self.assertIn("offline batch length", replay.stderr)

    def test_offline_dump_frames(self):
        saved = fx.saved("chain-n10")
        wrong = saved["log"].replace("G_CONSTANT i32 15", "G_CONSTANT i32 14")
        self.assertNotEqual(saved["log"], wrong)
        # All hashes are correct, including those of the mismatched frames.
        for i, (log, occurrence, reason) in enumerate((
                (wrong, 0, "snapshot differs"),
                # The dump says a property of the function that the snapshot does not have.
                (saved["log"].replace(": IsSSA", ": FailsVerification, IsSSA", 1), 0, "snapshot differs"),
                (saved["log"], 1, "occurrence mismatch"),
                (saved["log"].replace("Dump After", "Dump Before"), 0, "pass mismatch"),
                (saved["log"] + saved["log"].splitlines()[0], 0, "incomplete offline dump"),
                (wrong + saved["log"], 1, None))):
            with self.subTest(i=i):
                source = fx.offline(self.root / f"in{i}", dict(patched=dict(saved, log=log)), occurrence=occurrence)
                run = gmir("offline", source, "--diff-only")
                if reason:
                    self.assertNotEqual(run.returncode, 0)
                    self.assertIn(reason, run.stderr)
                else:
                    self.assertEqual(run.returncode, 0, run.stderr)
                    row, = json.loads(run.stdout)["runs"]
                    self.assertEqual(row["build"], "patched")
                    self.assertEqual(row["functions"]["long_chain"]["pairCheck"], "pass")
        name = "AMDGPUPostLegalizerCombiner"
        log = re.sub(r"^# \*\*\* IR Dump (Before|After) \S+ \(\S+\) \*\*\*:$",
                     rf"; *** IR Dump \1 {name} on long_chain ***", saved["log"], flags=re.M)
        source = fx.offline(self.root / "new", dict(base=dict(saved, log=log)), name=name)
        manifest = source / "capture.json"
        manifest.write_text(json.dumps(dict(json.loads(manifest.read_text()), passManager="new")))
        run = gmir("offline", source, "--diff-only")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(json.loads(run.stdout)["runs"][0]["functions"]["long_chain"]["pairCheck"], "pass")

    def test_nothing_succeeds_without_evidence(self):
        s = fx.saved("chain-n10")
        failed = dict(before=s["before"], after=None)
        empty = dict(before="--- |\n...\n", after="--- |\n...\n")
        mixed = dict(s, after=fx.saved("chain-n100")["after"])
        same = dict(before=s["before"], after=s["before"])
        report = self.check(dict(base=failed, patched=mixed))
        self.assertEqual([r["status"] for r in report["runs"]], ["COMPILATION_FAILURE", "PAIR_UNVERIFIED"])
        report = self.check(dict(base=empty, patched=same))
        self.assertEqual(report["runs"][0]["status"], "UNSUPPORTED")
        self.assertIn("indentation of the embedded IR", report["runs"][0]["reason"])
        self.assertNotIn("PROVED", json.dumps([r.get("status") for r in report["runs"]]))
        self.assertEqual(report["runs"][1]["functions"]["long_chain"]["status"], "NO_GMIR_CHANGE")
        report = self.check({})
        self.assertEqual({r["status"] for r in report["runs"]}, {"NO_COMPARABLE_GMIR"})
        for r in (report, ):
            self.assertEqual((r["regionInstances"], r["uniqueGoals"]), (0, 0))

    @real_library_check
    def test_forged_function_name(self):
        s = fx.saved("chain-n10")
        forged = {k: v.replace("name:            long_chain", 'name: "long_chain\\n# Machine code"') for k, v in s.items()}
        report = self.check(dict(base=forged))
        self.assertEqual(report["runs"][0]["status"], "UNSUPPORTED")
        self.assertIn("unsafe name", report["runs"][0]["reason"])

    def test_wrong_digest(self):
        source = fx.offline(self.root / "x", dict(base=fx.saved("chain-n10")))
        (source / "base.after.mir").write_text("changed")
        run = gmir("offline", source, "--output", self.root / "y")
        report = json.loads(run.stdout or "{}")
        self.assertTrue(run.returncode or report["runs"][0]["status"] == "UNSUPPORTED", run.stdout)

    def test_sensitive_patch(self):
        path = "llvm/lib/CodeGen/MIRPrinter.cpp"
        report = self.check(dict(base=fx.saved("chain-n10")), patch=f"--- a/{path}\n+++ b/{path}\n@@ -1 +1 @@\n-a\n+b\n")
        row = report["runs"][0]["functions"]["long_chain"]
        self.assertEqual((row["status"], row["reason"]), ("UNKNOWN", "pr-modified-format-or-opcodes"))
        self.assertEqual(report["sensitivePaths"], [path])
        capture, = self.root.glob("out*/evidence/*/capture.json")
        trust = json.loads(capture.read_text())["trust"]
        self.assertEqual((trust["capture"], trust["paths"]), ("pr-modified-format-or-opcodes", [path]))

    def test_three_functions(self):
        # E26
        body = fx.pairs()["two_adjacent"]
        odd = ["%0:_(i32) = COPY $vgpr0", "S_ENDPGM 0"]
        texts = {k: fx.module(dict(changed=body[i], equal=body[0], odd=odd[i:])) for i, k in enumerate(("before", "after"))}
        report = self.check(dict(base=texts))
        out, = self.root.glob("out*")
        run = json.loads((out / "run.json").read_text())
        states = {m["function"]: m["status"] for m in run["manifests"]}
        self.assertEqual(states, dict(changed="PROVED", equal="NO_GMIR_CHANGE", odd="UNSUPPORTED"), report)
        snapshots = {json.dumps(json.loads(p.read_text())["snapshots"], sort_keys=True)
                     for p in out.glob("evidence/*/capture.json")}
        self.assertEqual((len(snapshots), len(list(out.glob("evidence/*/manifest.json")))), (1, 3))


@unittest.skipUnless(LLC, "llc is not on PATH")
class Compiler(unittest.TestCase):
    @real_library_check
    def test_llvm_ir_legalizer_refinement(self):
        """Capture real rewrites, require function proofs and reject a wrong mask."""
        if "aarch64" not in rc.compiler_identity(LLC)["targets"]:
            self.skipTest("need an AArch64-enabled llc")
        src = fx.ROOT / "tests/gmir/legalize-i8.ll"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "proof"
            result = gmir("pass", src, "--llc", LLC, "--pass", "legalizer", "--no-cache",
                          "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(result.returncode, 0, (result.stdout, result.stderr))
            report = json.loads((out / "report.json").read_text())
            self.assertEqual(report["counts"], {"PROVED": 2})
            run, = report["runs"]
            self.assertEqual(set(run["functions"]), {"and_zext", "narrow"})
            native = Path(LLC).resolve().name == "mir-llc"
            if native:
                self.assertEqual(report["engine"], "llvm-cpp")
                self.assertEqual(run["native"]["passes"], "legalizer")
                self.assertEqual(run["native"]["compiler"], rc.compiler_identity(LLC)["sha256"])
                self.assertNotIn("log", run)
                pairs = json.loads((out / "machine.json").read_text())["pairs"]
                self.assertEqual([p["fn"] for p in pairs], ["and_zext", "narrow"])
                self.assertEqual(pairs[1]["analysis"]["regions"],
                                 [{"old": [2, 3, 4, 5], "new": [2, 4], "ports": [0]}])
            else:
                self.assertIn("-stop-before=legalizer", run["base"]["argv"])
                self.assertIn("-stop-after=legalizer", run["head"]["argv"])
                for key in ("base", "head", "log"):
                    self.assertEqual(Path(run[key]["argv"][0]), Path(LLC).resolve())
            for row in run["functions"].values():
                self.assertEqual(row["pairCheck"], "pass")
                self.assertEqual(row["captureSource"], "native" if native else "paired-replay")
                self.assertEqual(row["comparison"], "base.after_refines_base.before")
                self.assertEqual(row["direction"], "new_refines_old")
                self.assertEqual(row["conclusion"], "behavioral_refinement")
                self.assertEqual((row["scope"], row["basis"], row["status"]),
                                 ("Function", "function-theorem", "PROVED"))
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            checked = json.loads(replay.stdout)
            self.assertEqual(checked["status"], "ACCEPTED")
            self.assertEqual(checked["summary"]["proven"], 2)
            self.assertGreater(checked["libraryChecks"], 0)

            # Mutate the actual post-pass program outside the original evidence.
            # Clearing the low bit must yield a counterexample for each function.
            before = out / run["base"]["dump"]
            after = (out / run["head"]["dump"]).read_text()
            self.assertEqual(after.count("G_CONSTANT i32 255"), 2)
            bad = root / "incorrect.mir"
            bad.write_text(after.replace("G_CONSTANT i32 255", "G_CONSTANT i32 254"))
            result = gmir("diff", before, bad, "--forward", "--strict-ci", "--no-cache",
                          "--output", root / "negative", timeout=fx.COMMAND_LIMIT)
            self.assertEqual(result.returncode, 4, (result.stdout, result.stderr))
            self.assertEqual(json.loads(result.stdout)["counts"], {"REFUTED": 2})
            if native:
                checked = gmir("replay", "--strict", "--evidence", root / "negative", timeout=fx.COMMAND_LIMIT)
                self.assertEqual(checked.returncode, 0, checked.stderr)
                self.assertEqual(json.loads(checked.stdout)["summary"]["refuted"], 2)
                path = out / "machine.json"
                path.write_text(path.read_text().replace('"ports":[0]', '"ports":[]'))
                rejected = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
                self.assertNotEqual(rejected.returncode, 0)
                self.assertIn("region or coverage mismatch", rejected.stderr)

    @real_library_check
    def test_ir_pass_excludes_only_unchanged_functions(self):
        if "aarch64" not in rc.compiler_identity(LLC)["targets"]:
            self.skipTest("need an AArch64-enabled llc")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "mixed.ll"
            source = (fx.ROOT / "tests/gmir/legalize-i8.ll").read_text()
            src.write_text(source + """
define void @unrelated() {
  call void asm sideeffect "nop", ""()
  ret void
}
""")
            out = root / "proof"
            result = gmir("pass", src, "--llc", LLC, "--pass", "legalizer", "--no-cache",
                          "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(result.returncode, 0, (result.stdout, result.stderr))
            report = json.loads((out / "report.json").read_text())
            run, = report["runs"]
            self.assertEqual(run["unchangedFunctions"], ["unrelated"])
            self.assertEqual(set(run["functions"]), {"and_zext", "narrow"})
            self.assertEqual(report["counts"], {"PROVED": 2})
            for row in run["functions"].values():
                self.assertEqual((row["basis"], row["conclusion"]), ("function-theorem", "behavioral_refinement"))
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["summary"]["proven"], 2)

    def test_ir_pass_new_pm_unchanged(self):
        if "x86" not in rc.compiler_identity(LLC)["targets"]:
            self.skipTest("need an X86-enabled llc")
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "binop.ll"
            src.write_text("""; RUN: llc -mtriple=x86_64-linux-gnu -enable-new-pm -global-isel < %s
define i64 @sub(i64 %x, i64 %y) {
  %r = sub i64 %x, %y
  ret i64 %r
}
""")
            result = gmir("pass", src, "--llc", LLC, "--pass", "legalizer", "--strict-ci",
                          "--output", Path(tmp) / "check", timeout=fx.COMMAND_LIMIT)
            self.assertEqual(result.returncode, 7, (result.stdout, result.stderr))
            report = json.loads(result.stdout)
            self.assertEqual(report["counts"], {"NO_GMIR_CHANGE": 1})
            self.assertEqual(report["summary"]["verdict"], "EMPTY")
            self.assertEqual(report["summary"]["proven"], 0)

    @real_library_check
    def test_three_entries_agree(self):
        with tempfile.TemporaryDirectory() as tmp:
            root, found, claims = Path(tmp), [], []
            shutil.copy(fx.FROZEN / "chain-n10/input.mir", root / "input.mir")
            runs = (["pass", root / "input.mir", "--llc", LLC, "--run", COMMAND],
                    ["offline", fx.offline(root / "in", dict(base=fx.saved("chain-n10")))],
                    ["diff", fx.FROZEN / "chain-n10/before.mir", fx.FROZEN / "chain-n10/after.mir", "--forward"])
            for k, args in enumerate(runs):
                run = gmir(*args, "--output", root / f"o{k}")
                self.assertEqual(run.returncode, 0, run.stderr)
                if Path(LLC).resolve().name == "mir-llc":
                    directory = root / f"o{k}"
                    report = json.loads((directory / "report.json").read_text())
                    self.assertEqual(report["engine"], "llvm-cpp")
                    row = report["runs"][0]["functions"]["long_chain"]
                    self.assertEqual((row["scope"], row["basis"], row["status"]),
                                     ("Function", "function-theorem", "PROVED"))
                    self.assertEqual(row["direction"], "new_refines_old")
                    self.assertEqual(row["captureSource"], ("native", "paired-replay", "supplied")[k])
                    self.assertEqual(row["pairCheck"], "pass" if k < 2 else "not-run")
                    binding = json.loads((directory / "binding-0.json").read_text())
                    local, = binding["regions"]
                    self.assertTrue(local["dag"]["nodes"] and local["dag"]["outputs"])
                    self.assertEqual(row["regions"][0]["status"], "REGION_PROVED")
                    self.assertTrue((directory / row["claim"]).is_file())
                    self.assertTrue((directory / row["regions"][0]["claim"]).is_file())
                    found.append(local)
                    claims.append((row["semanticKey"], binding["dag"], row["regions"]))
                    continue
                path, = (root / f"o{k}").glob("evidence/*/regions.json")
                rows = copy.deepcopy(json.loads(path.read_text())["regions"])
                found.append([(r["source"]["coveredIds"], r["target"]["coveredIds"], r["entry"], r["exits"]) for r in rows])
                claims.append(self.claim(root / f"o{k}", path.parent, rows))
            self.assertEqual(found[0], found[1])
            self.assertEqual(found[1], found[2])
            self.assertEqual(claims[0], claims[1])
            self.assertEqual(claims[1], claims[2])

    def claim(self, out, evidence, regions):
        """The meaning of the one forward claim of a command, without paths, times or raw digests."""
        report = json.loads((out / "report.json").read_text())
        # `diff` reports functions directly. `pass` and `offline` report them per run.
        groups = [r["functions"] for r in report["runs"]] if "runs" in report else [report["functions"]]
        row, = [g["long_chain"] for g in groups if "long_chain" in g]
        entry, = json.loads((out / "run.json").read_text())["manifests"]
        self.assertEqual((entry["function"], out / entry["path"]), ("long_chain", evidence))
        fields = ("comparison", "semanticKey", "direction", "conclusion", "basis", "status")
        claim = {k: row[k] for k in fields}
        self.assertEqual({k: entry[k] for k in fields}, claim)
        self.assertRegex(claim["semanticKey"], r"\A[0-9a-f]{64}\Z")
        # The frozen pair is a decided function proof, not only a set of proved regions.
        self.assertEqual({k: claim[k] for k in fields if k != "semanticKey"}, dict(
            comparison="base.after_refines_base.before", direction="new_refines_old",
            conclusion="behavioral_refinement", basis="function-theorem", status="PROVED"))
        self.assertEqual(row["scope"], "Function")
        proof = json.loads((evidence / "function.json").read_text())
        self.assertEqual((proof["theorem"], proof["conclusion"]), (row["function"]["theorem"], claim["conclusion"]))
        # Each region has one proved statement with real operations and outputs, in region order.
        records = json.loads((evidence / "instances.json").read_text())["instances"]
        self.assertTrue(records)
        self.assertEqual([x["regionId"] for x in records], [r["id"] for r in regions])
        for x in records:
            self.assertTrue(x["dag"]["nodes"] and x["dag"]["outputs"], x["regionId"])
            self.assertEqual(x["status"], "PROVED")
        keys = [x["statementKey"] for x in records]
        self.assertEqual([r["statementKey"] for r in row["regions"]], keys)
        self.assertEqual({r["status"] for r in row["regions"]}, {"REGION_PROVED"})
        return dict(claim, statements=[(x["statementKey"], x["dag"]) for x in records])


if __name__ == "__main__":
    unittest.main()
