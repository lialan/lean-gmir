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
from mir import Invalid, Unsupported
from region_core.graph.model import content_digest
from region_graph import build_graph, build_profile, read_functions
from test_regions import gmir

LLC = shutil.which("llc")
NAMES = ("chain-n10", "chain-n100", "count-mask")
COMMAND = "llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -mattr=+wavefrontsize32 -run-pass=" + fx.PASS + " %s"


def function(name):
    return "count_mask" if name == "count-mask" else "long_chain"


class Frames(unittest.TestCase):
    def check(self, name="chain-n10", **kw):
        s = kw.pop("texts", None) or fx.saved(name)
        kw = {**dict(first=fx.PASS, last=fx.PASS), **kw}
        return rc.pair_check(s["before"], s["after"], s["log"], function(name), **kw)

    def test_both_forms_give_one_graph(self):
        # E19
        for name in NAMES:
            s = fx.saved(name)
            row, = rc.instances(rc.frames(s["log"]))
            for yaml, frame in ((s["before"], row["before"]), (s["after"], row["after"])):
                graphs = [build_graph(read_functions(t)[function(name)], "old") for t in (yaml, frame)]
                self.assertEqual(*map(content_digest, graphs))
            self.assertEqual(self.check(name), dict(status="pass", checks=dict(frames=1, before=True, after=True)))

    def test_unknown_token(self):
        for old, new in (("G_XOR %0, %1", "frob G_XOR %0, %1"), ("G_XOR %0, %1", "G_XOR %0, %1, frob"),
                         ("G_XOR %0, %1", "G_XOR %0, killed-ish %1")):
            # The reader rejects the line or keeps it as an unknown operation.
            with self.subTest(text=new):
                texts = [fx.saved("chain-n10")[k] for k in ("before", "after")]
                self.assertTrue(all(old in t for t in texts))
                _, row = fx.extract([t.replace(old, new, 1) for t in texts])
                self.assertIn(row["status"], ("UNSUPPORTED", "UNKNOWN"))
                self.assertNotEqual(row.get("coverage"), "complete")
                self.assertTrue(row["gaps"])

    def test_wrong_instances(self):
        # E27
        s = fx.saved("chain-n10")
        self.assertEqual(self.check(occurrence=1)["status"], "fail")
        row = self.check(first="no-such-pass", last="no-such-pass")
        self.assertEqual((row["status"], row["checks"]["frames"]), ("fail", 0))
        self.assertIn("no dump frame", self.check(texts=dict(s, log="warning: nothing\n"))["checks"]["reason"])
        for k in ("before", "after"):
            row = self.check(texts=dict(s, **{k: fx.saved("chain-n100")[k]}))
            self.assertEqual((row["status"], row["checks"][k]), ("fail", False))
        cut = s["log"].replace("# End machine code for function long_chain.", "", 1)
        self.assertEqual(self.check(texts=dict(s, log=cut))["status"], "fail")
        self.assertEqual(self.check(texts=dict(s, log=s["log"] + s["log"]), occurrence=2)["status"], "fail")
        self.assertEqual(self.check(texts=dict(s, log="noise\n" + s["log"]))["status"], "pass")

    def test_new_pass_manager_header(self):
        s = fx.saved("chain-n10")
        log = re.sub(r"^# \*\*\* IR Dump (Before|After) \S+ \(\S+\) \*\*\*:$",
                     r"; *** IR Dump \1 AMDGPUPostLegalizerCombiner on long_chain ***", s["log"], flags=re.M)
        rows = rc.frames(log)
        self.assertEqual([(r["position"], r["manager"]) for r in rows], [("Before", "new"), ("After", "new")])
        one = "AMDGPUPostLegalizerCombiner"
        self.assertEqual(self.check(texts=dict(s, log=log), first=one, last=one)["status"], "pass")

    def test_forged_names(self):
        for text in ('name: "f\\n# *** IR Dump"\n', "name: 'a b'\n", 'define void @"x\ny"()\n', "  bb.0.a b:\n"):
            with self.assertRaises(Invalid):
                rc.check_names(text)
        for name in NAMES:
            rc.check_names(fx.saved(name)["before"])

    def test_limits(self):
        with tempfile.TemporaryDirectory() as tmp:
            out, log = Path(tmp) / "o", Path(tmp) / "l"
            with self.assertRaisesRegex(rc.CaptureLimit, "wallSeconds"):
                rc.run_llc(["sleep", "5"], out, log, limits=dict(rc.LIMITS, wallSeconds=0.2))
            with self.assertRaisesRegex(rc.CaptureLimit, "outputBytes"):
                rc.run_llc(["head", "-c", "100000", "/dev/zero"], out, log, limits=dict(rc.LIMITS, outputBytes=4096))

    def test_frozen_files(self):
        import hashlib
        for name in NAMES:
            for line in (fx.FROZEN / name / "SHA256SUMS").read_text().splitlines():
                sha, file = line.split()
                data = (fx.FROZEN / name / file).read_bytes()
                self.assertEqual(hashlib.sha256(data).hexdigest(), sha, f"{name}/{file}")


class Profiles(unittest.TestCase):
    """E11: a target is recorded as it is. Nothing falls back to GFX1250."""
    BODY = fx.block("%r = G_ADD %x, %y", "%r")

    def profile(self, text=None, **kw):
        text = text or fx.module(dict(f=self.BODY), **kw)
        return build_profile(read_functions(text)["f"], text, "f", None)

    def test_target_fields(self):
        base = self.profile()
        self.assertEqual((base["targetId"], base["waveSize"]), ("amdgcn-amd-amdhsa/gfx1250", 32))
        other = self.profile(cpu="gfx9999", features="+wavefrontsize64")
        self.assertEqual((other["targetId"], other["waveSize"]), ("amdgcn-amd-amdhsa/gfx9999", 64))
        self.assertEqual(self.profile(features="")["waveSize"], "unspecified")
        bare = self.profile(fx.module(dict(f=self.BODY)).replace('"target-cpu"="gfx1250" ', ""))
        self.assertEqual((bare["targetId"], bare["gaps"]), ("amdgcn-amd-amdhsa/unspecified", ["target-cpu not set"]))
        self.assertEqual(self.profile(cpu="generic", triple="aarch64--")["decoder"], "not_applicable")

    def test_missing_fields(self):
        text = fx.module(dict(f=self.BODY))
        for old, new, field in (('  target triple = "amdgcn-amd-amdhsa"\n', "", "triple"),
                                (f'  target datalayout = "{fx.LAYOUT}"\n', "", "datalayout"),
                                ("define void @f()", "define void @g()", "target-cpu")):
            self.assertIn(old, text)
            with self.assertRaisesRegex(Unsupported, "missing field " + field):
                self.profile(text.replace(old, new))

    def test_parallel_edges(self):
        body = fx.DIAMOND
        build_graph(read_functions(fx.module(dict(f=body.splitlines())))["f"], "old")
        for old, new, reason in (("successors: %bb.1, %bb.2", "successors: %bb.1, %bb.1", "duplicate successor"),
                                 ("%6(i32), %bb.2", "%6(i32), %bb.1", "repeated or foreign"),
                                 (", %6(i32), %bb.2", "", "each incoming edge")):
            bad = body.replace(old, new)
            self.assertNotEqual(bad, body)
            with self.assertRaisesRegex(Unsupported, reason):
                build_graph(read_functions(fx.module(dict(f=bad.splitlines())))["f"], "old")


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

    def test_verdict_follows_the_output(self):
        good = fx.saved("chain-n10")
        lie = "# CHECK-LABEL: name: long_chain\n# CHECK: G_CONSTANT i32 99\n# CHECK-NOT: G_XOR\n"
        good = {k: v if k == "log" else lie + v for k, v in good.items()}
        bad = dict(good, after=re.sub(r"G_CONSTANT i32 15\b", "G_CONSTANT i32 14", good["after"]))
        self.assertNotEqual(bad["after"], good["after"])
        bad.pop("log")
        report = self.check(dict(base=good, patched=bad))
        rows = [r["functions"]["long_chain"] for r in report["runs"]]
        self.assertEqual([r["status"] for r in rows], ["PROVED", "REFUTED"])
        self.assertEqual([(r["captureSource"], r["pairCheck"]) for r in rows],
                         [("paired-replay", "pass"), ("supplied", "not-run")])
        self.assertEqual([r["comparison"] for r in report["runs"]],
                         ["base.after_refines_base.before", "patched.after_refines_patched.before"])
        self.assertEqual([r["regions"][0]["status"] for r in rows], ["REGION_PROVED", "REGION_REFUTED"])

    def test_nothing_succeeds_without_evidence(self):
        s = fx.saved("chain-n10")
        failed = dict(before=s["before"], after=None)
        empty = dict(before="--- |\n...\n", after="--- |\n...\n")
        mixed = dict(s, after=fx.saved("chain-n100")["after"])
        same = dict(before=s["before"], after=s["before"])
        report = self.check(dict(base=failed, patched=mixed))
        self.assertEqual([r["status"] for r in report["runs"]], ["COMPILATION_FAILURE", "PAIR_UNVERIFIED"])
        report = self.check(dict(base=empty, patched=same))
        self.assertNotIn("PROVED", json.dumps([r.get("status") for r in report["runs"]]))
        self.assertEqual(report["runs"][1]["functions"]["long_chain"]["status"], "NO_GMIR_CHANGE")
        report = self.check({})
        self.assertEqual({r["status"] for r in report["runs"]}, {"NO_COMPARABLE_GMIR"})
        for r in (report, ):
            self.assertEqual((r["regionInstances"], r["uniqueGoals"]), (0, 0))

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
            conclusion="source_returns_implies_target_returns", basis="function-theorem", status="PROVED"))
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
