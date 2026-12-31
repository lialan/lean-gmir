"""Saved captures for `gmir offline`, and the captures that `gmir pass` makes with its own compiler."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_region_report import replay
from test_regions import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

NAMES = ("chain-n10", "chain-n100", "count-mask")
COMMAND = "llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -mattr=+wavefrontsize32 -run-pass=" + fx.PASS + " %s"


class Frames(unittest.TestCase):
    def test_frozen_files(self):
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

    def offline(self, name, sides, **kw):
        out = self.root / (name + "-out")
        return out, gmir("offline", fx.offline(self.root / name, sides, **kw), "--output", out)

    def refused(self, name, reason, sides, **kw):
        out, run = self.offline(name, sides, **kw)
        self.assertEqual((run.returncode, run.stdout), (2, ""), run.stderr)
        self.assertIn(reason, run.stderr)
        self.assertFalse((out / "report.json").exists())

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
        empty = "--- |\n...\n"
        for name, sides, reason in (("failed", dict(before=s["before"], after=None), "offline compilation failed"),
                                    ("mixed", dict(s, after=fx.saved("chain-n100")["after"]), "snapshot differs"),
                                    ("empty", dict(before=empty, after=empty), "missing pass or occurrence"),
                                    ("none", None, "missing offline pair or unmatched log")):
            with self.subTest(name):
                self.refused(name, reason, dict(base=sides) if sides else {})

    def test_an_equal_pair_has_no_claim(self):
        text = fx.saved("chain-n10")["before"]
        out, run = self.offline("same", dict(patched=dict(before=text, after=text)))
        report = native_report.completed(run)
        self.assertEqual((report["counts"], report["summary"]["verdict"]), ({"NO_GMIR_CHANGE": 1}, "EMPTY"))
        self.assertEqual({n: r["status"] for n, r in native_report.functions(out).items()}, {"long_chain": "NO_GMIR_CHANGE"})

    @real_library_check
    def test_forged_function_name(self):
        """A name with a line of a dump in it. The module has no such function."""
        forged = {k: v.replace("name:            long_chain", 'name: "long_chain\\n# Machine code"')
                  for k, v in fx.saved("chain-n10").items()}
        self.refused("forged", "[LLVM_CAPTURE] old: error: input.mir: function 'long_chain", dict(base=forged))

    def test_wrong_digest(self):
        source = fx.offline(self.root / "x", dict(base=fx.saved("chain-n10")))
        (source / "base.after.mir").write_text("changed")
        run = gmir("offline", source, "--output", self.root / "y")
        self.assertEqual((run.returncode, run.stdout), (2, ""), run.stderr)
        self.assertIn("offline snapshot digest", run.stderr)

    def test_sensitive_patch(self):
        path = "llvm/lib/CodeGen/MIRPrinter.cpp"
        self.refused("patch", "patched capture requires separate format and opcode review", dict(base=fx.saved("chain-n10")),
                     patch=f"--- a/{path}\n+++ b/{path}\n@@ -1 +1 @@\n-a\n+b\n")

    @real_library_check
    def test_three_functions(self):
        body = fx.pairs()["two_adjacent"]
        odd = ["%0:_(i32) = COPY $vgpr0", "S_ENDPGM 0"]
        texts = {k: fx.module(dict(changed=body[i], equal=body[0], odd=odd[i:])) for i, k in enumerate(("before", "after"))}
        out, run = self.offline("three", dict(base=texts))
        native_report.completed(run)
        states = {r["name"]: r["claim"]["status"] for r in native_report.accepted(out, replay(out))}
        self.assertEqual(states, dict(changed="PROVED", equal="NO_GMIR_CHANGE", odd="UNSUPPORTED"))


class Compiler(unittest.TestCase):
    @real_library_check
    def test_llvm_ir_legalizer_refinement(self):
        """Capture real rewrites, require function proofs and reject a wrong mask."""
        src = fx.ROOT / "tests/gmir/legalize-i8.ll"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "proof"
            result = gmir("pass", src, "--pass", "legalizer", "--no-cache",
                          "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(result.returncode, 0, (result.stdout, result.stderr))
            report = json.loads((out / "report.json").read_text())
            self.assertEqual(report["counts"], {"PROVED": 2})
            run, = report["runs"]
            self.assertEqual(set(run["functions"]), {"and_zext", "narrow"})
            self.assertEqual(report["engine"], "llvm-cpp")
            self.assertEqual(run["native"]["passes"], "legalizer")
            self.assertEqual(run["native"]["compiler"], hashlib.sha256((fx.ROOT / ".build/mir/mir-llc").read_bytes()).hexdigest())
            self.assertNotIn("log", run)
            pairs = json.loads((out / "machine.json").read_text())["pairs"]
            self.assertEqual([p["fn"] for p in pairs], ["and_zext", "narrow"])
            self.assertEqual(pairs[1]["analysis"]["regions"],
                             [{"old": [2, 3, 4, 5], "new": [2, 4], "ports": [0]}])
            for row in run["functions"].values():
                self.assertEqual(row["pairCheck"], "pass")
                self.assertEqual(row["captureSource"], "native")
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
            result = gmir("pass", src, "--pass", "legalizer", "--no-cache",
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
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "binop.ll"
            src.write_text("""; RUN: llc -mtriple=x86_64-linux-gnu -enable-new-pm -global-isel < %s
define i64 @sub(i64 %x, i64 %y) {
  %r = sub i64 %x, %y
  ret i64 %r
}
""")
            result = gmir("pass", src, "--pass", "legalizer", "--strict-ci",
                          "--output", Path(tmp) / "check", timeout=fx.COMMAND_LIMIT)
            self.assertEqual(result.returncode, 7, (result.stdout, result.stderr))
            report = json.loads(result.stdout)
            self.assertEqual(report["counts"], {"NO_GMIR_CHANGE": 1})
            self.assertEqual(report["summary"]["verdict"], "EMPTY")
            self.assertEqual(report["summary"]["proven"], 0)

    @real_library_check
    def test_three_entries_agree(self):
        """The compiler, a saved capture and two files give one claim, one graph and one set of regions."""
        with tempfile.TemporaryDirectory() as tmp:
            root, claims = Path(tmp), []
            shutil.copy(fx.FROZEN / "chain-n10/input.mir", root / "input.mir")
            runs = (("native", "pass", ["pass", root / "input.mir", "--run", COMMAND]),
                    ("paired-replay", "pass", ["offline", fx.offline(root / "in", dict(base=fx.saved("chain-n10")))]),
                    ("supplied", "not-run", ["diff", fx.FROZEN / "chain-n10/before.mir", fx.FROZEN / "chain-n10/after.mir", "--forward"]))
            for source, check, args in runs:
                out = root / source
                native_report.completed(gmir(*args, "--output", out))
                row = native_report.functions(out)["long_chain"]
                self.assertEqual((row["scope"], row["basis"], row["status"], row["direction"]),
                                 ("Function", "function-theorem", "PROVED", "new_refines_old"))
                self.assertEqual((row["captureSource"], row["pairCheck"]), (source, check))
                self.assertEqual([r["status"] for r in row["regions"]], ["REGION_PROVED"])
                binding = native_report.binding(out, row)
                local, = binding["regions"]
                self.assertTrue(local["dag"]["nodes"] and local["dag"]["outputs"])
                for x in (row, *row["regions"]):
                    self.assertTrue(native_report.claim(out, x))
                claims.append((row["semanticKey"], row["function"], row["regions"], binding["dag"], local))
            self.assertEqual(claims[0], claims[1])
            self.assertEqual(claims[1], claims[2])


if __name__ == "__main__":
    unittest.main()
