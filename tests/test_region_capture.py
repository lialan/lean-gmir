"""Capture pairs, the saved directory entry and the profile rules."""
import copy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

import region_fixtures as fx
import region_capture as rc
from mir import Invalid, Unsupported
from region_core import contract
from region_core.graph.model import content_digest
from region_graph import build_graph, build_profile, read_functions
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
                from test_region_alignment import extract
                _, row = extract([t.replace(old, new, 1) for t in texts])
                self.assertIn(row["status"], ("UNSUPPORTED", "UNKNOWN"))
                self.assertNotEqual(row.get("coverage"), "complete")
                self.assertTrue(row["gaps"])

    def test_printer_witness(self):
        yaml = fx.module({"f": ["%src:vgpr_32 = COPY $vgpr0",
                                "%out:vgpr_32 = TARGET_OP %src.sub0, 5 /* e32 */", "S_ENDPGM 0"]})
        dump = """# Machine code for function f: IsSSA, TracksLiveness
0B	bb.0:
  liveins: $vgpr0
16B	  %src:vgpr_32 = COPY $vgpr0, debug-location !5; a:1:1
  DBG_VALUE %src:vgpr_32, $noreg, !"1", !DIExpression(), debug-location !5
32B	  %out:vgpr_32 = TARGET_OP %src.sub0:vgpr_32, 5
48B	  S_ENDPGM 0
# End machine code for function f.
"""
        self.assertTrue(rc.same_function(yaml, dump, "f"))
        for old, new in (("sub0", "sub1"), ("sub0:vgpr_32", "sub0:sgpr_32"), ("32, 5", "32, 6"),
                         ("DBG_VALUE", "G_STORE"), ("$vgpr0", "$vgpr1"), ("bb.0", "bb.1"),
                         ("TARGET_OP", "TARGET_OP2"), ("5; a", "5, implicit $exec; a")):
            with self.subTest(old=old):
                self.assertFalse(rc.same_function(yaml, dump.replace(old, new, 1), "f"))

    def test_mask_requires_complete_register_list(self):
        yaml = fx.module({"f": ["KILL csr_64", "S_ENDPGM 0"]}, triple="x86_64-linux-gnu")
        dump = """# Machine code for function f: IsSSA, TracksLiveness
bb.0:
  KILL <regmask $bh $bl $bp $bph $bpl $bx $ebp $ebx $hbp $hbx $rbp $rbx $r12 $r13 $r14 $r15 $r12b $r13b $r14b $r15b $r12bh $r13bh $r14bh $r15bh $r12d $r13d $r14d $r15d $r12w $r13w $r14w $r15w $r12wh $r13wh $r14wh $r15wh>
  S_ENDPGM 0
# End machine code for function f.
"""
        self.assertTrue(rc.same_function(yaml, dump, "f"))
        for wrong in ("$rax", "and 1 more...", ""):
            self.assertFalse(rc.same_function(yaml, dump.replace("$r15wh", wrong), "f"))
        self.assertFalse(rc.same_function(yaml.replace("csr_64", "csr_32"), dump, "f"))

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

    def test_truncated_machine_markers(self):
        saved = fx.saved("chain-n10")
        log = saved["log"]
        banner = log.splitlines(keepends=True)[0]
        for tail in ("# Machine code for function long_chain", "# End machine code for function long_chain",
                     "# Machine code for function", "# Machine code for function long_chain: IsSSA"):
            with self.subTest(tail=tail):
                row = self.check(texts=dict(saved, log=log + banner + tail))
                self.assertEqual(row["status"], "fail")
                self.assertEqual(row["checks"]["reason"], "incomplete dump frame")
        # Another marker inside a complete frame cannot be discarded either.
        broken = log.replace("bb.0:", "# End machine code for function long_chain\nbb.0:", 1)
        self.assertFalse(rc.frames(broken)[0]["complete"])
        # Non-machine pass output may follow a complete pair.
        self.assertEqual(self.check(texts=dict(saved, log=log + banner + "; ordinary IR\n"))["status"], "pass")

    def test_new_pass_manager_header(self):
        s = fx.saved("chain-n10")
        log = re.sub(r"^# \*\*\* IR Dump (Before|After) \S+ \(\S+\) \*\*\*:$",
                     r"; *** IR Dump \1 AMDGPUPostLegalizerCombiner on long_chain ***", s["log"], flags=re.M)
        rows = rc.frames(log)
        self.assertEqual([(r["position"], r["manager"]) for r in rows], [("Before", "new"), ("After", "new")])
        one = "AMDGPUPostLegalizerCombiner"
        self.assertEqual(self.check(texts=dict(s, log=log), first=one, last=one)["status"], "pass")

    @real_library_check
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

    def test_yaml_comment_ends_at_carriage_return(self):
        text = fx.module(dict(f=self.BODY))
        marker = "    %1:_(i32) = COPY $vgpr1"
        self.assertIn(marker, text)
        changed = text.replace(marker, "    ; comment\r    $vgpr1 = COPY %0(i32)\n" + marker)
        self.assertEqual(read_functions(changed), read_functions(changed.replace("\r", "\n")))
        self.assertIn("$vgpr1 = COPY %0(i32)", rc.instruction_lines(read_functions(changed)["f"]))

    def test_target_fields(self):
        base = self.profile()
        self.assertEqual((base["targetId"], base["waveSize"]), ("amdgcn-amd-amdhsa/gfx1250", 32))
        other = self.profile(cpu="gfx9999", features="+wavefrontsize64")
        self.assertEqual((other["targetId"], other["waveSize"]), ("amdgcn-amd-amdhsa/gfx9999", 64))
        self.assertEqual(self.profile(features="")["waveSize"], "unspecified")
        bare = self.profile(fx.module(dict(f=self.BODY)).replace('"target-cpu"="gfx1250" ', ""))
        self.assertEqual((bare["targetId"], bare["gaps"]), ("amdgcn-amd-amdhsa/unspecified", ["target-cpu not set"]))
        self.assertEqual(self.profile(cpu="generic", triple="aarch64--")["decoder"], "not_applicable")

    def test_function_headers(self):
        """The pinned llvm-as reads the header, and the machine is what it reads.

        Each header form that LLVM accepts gives the CPU of its attributes. A module that LLVM does not
        accept gives no profile (`target-unknown`). Where LLVM picks one of two values, the profile has
        the value that LLVM picks, as llc does when it reads the same module.
        """
        text = fx.module(dict(f=self.BODY)).replace("  attributes #0", "  attributes #1 = { cold }\n  attributes #0")
        text = text.replace("  attributes #1", "  declare void @g()\n  !7 = !{}\n  attributes #1")
        start = "define void @f() #0 {"
        self.assertIn(start, text)
        for head in ("define void @f() #0 prefalign(16) {", "define void @f() unnamed_addr #0 align 4 {",
                     'define void @f() #0 section "a) #1 {" {', "define void @f() #0 prefix { i32 } { i32 1 } {",
                     "define void @f() #0 personality ptr @g {", "define void @f() #0 !dbg !7 {",
                     'define void @f() #0 "target-cpu"="gfx1200" {', "define void @f() /* #1 { */ #0 {",
                     "define void @f() #1 #0 {", 'define void @"f"() #0 {',
                     'define noundef "k"="@g(" i32 @f(ptr byval({ i32 }) %p, i32 "k"=")" %q) #0 {',
                     'define void @f() "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" {',
                     'define void @f() "target\\2Dcpu" = "gfx1250" "target-features"="+wavefrontsize32" prefalign(16) {'):
            with self.subTest(head):
                found = self.profile(text.replace(start, head))
                self.assertEqual((found["targetId"], found["waveSize"], found["gaps"]),
                                 ("amdgcn-amd-amdhsa/gfx1250", 32, []))
        for new in ("  attributes #0 = {\n    ", '  attributes #0 = { "target-cpu"="gfx1200" }\n  attributes #0 = { '):
            with self.subTest(new):
                found = self.profile(text.replace("  attributes #0 = { ", new))
                self.assertEqual((found["targetId"], found["waveSize"], found["gaps"]),
                                 ("amdgcn-amd-amdhsa/gfx1250", 32, []))
        # LLVM reads an undefined group as no attribute: the function has no CPU.
        bare = self.profile(text.replace(start, "define void @f() #2 {"))
        self.assertEqual((bare["targetId"], bare["provenance"]["machine"]["function"]),
                         ("amdgcn-amd-amdhsa/unspecified", "void @ ( )"))
        for head in ("define void @f() #0", "define void @f() ; #0 {", "define void @f() @ #0 {",
                     "define void @f() #0 {\n    unreachable\n  }\n  define void @f() #1 {",
                     "define void @f() #0 !dbg !8 {"):
            with self.subTest(head), self.assertRaisesRegex(Unsupported, "target-unknown: llvm-as: "):
                self.profile(text.replace(start, head))
        with self.assertRaisesRegex(Unsupported, "target-unknown: llvm-as: "):
            self.profile(text.replace("  attributes #0 = { ", "  attributes #0 = { } "))
        # A second IR module, a YAML form other than `--- |` and a missing IR function hide the machine too.
        for bad, reason in ((text + fx.module(dict(h=self.BODY), cpu="gfx1200"), "two different IR modules"),
                            (text.replace("--- |", "--- |2", 1), "YAML block form"),
                            (text.replace("define void @f()", "define void @g2()"), "no IR definition")):
            with self.subTest(reason), self.assertRaisesRegex(Unsupported, "target-unknown: " + reason):
                self.profile(bad)

    def test_missing_fields(self):
        text = fx.module(dict(f=self.BODY))
        for old, new, field in (('  target triple = "amdgcn-amd-amdhsa"\n', "", "triple"),
                                (f'  target datalayout = "{fx.LAYOUT}"\n', "", "datalayout"),
                                ("define void @f()", "define void @g()", "target-unknown: no IR definition")):
            self.assertIn(old, text)
            with self.assertRaisesRegex(Unsupported, field if " " in field else "missing field " + field):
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

    @real_library_check
    def test_verdict_follows_the_output(self):
        good = fx.saved("chain-n10")
        lie = "# CHECK-LABEL: name: long_chain\n# CHECK: G_CONSTANT i32 99\n# CHECK-NOT: G_XOR\n"
        good = {k: v if k == "log" else lie + v for k, v in good.items()}
        bad = dict(good, after=re.sub(r"G_CONSTANT i32 15\b", "G_CONSTANT i32 14", good["after"]))
        self.assertNotEqual(bad["after"], good["after"])
        bad.pop("log")
        sides = dict(base=good, patched=bad)
        if os.environ.get("GMIR_MIR_ENGINE") == "paired":
            report = self.check(sides)
        else:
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
    @unittest.skipIf(os.environ.get("GMIR_MIR_ENGINE") == "paired", "native offline evidence")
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

    @unittest.skipIf(os.environ.get("GMIR_MIR_ENGINE") == "paired", "native offline evidence")
    def test_offline_dump_frames(self):
        saved = fx.saved("chain-n10")
        wrong = saved["log"].replace("G_CONSTANT i32 15", "G_CONSTANT i32 14")
        self.assertNotEqual(saved["log"], wrong)
        # All hashes are correct, including those of the mismatched frames.
        for i, (log, occurrence, reason) in enumerate((
                (wrong, 0, "snapshot differs"),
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

    def test_patch_paths(self):
        """Each form that Git gives a patch names its paths. An unreadable patch counts as a sensitive one."""
        repo, unreadable = self.root / "repo", [contract.UNREADABLE_PATCH]
        names = ["lib/CodeGen/MIRPrinter.cpp", "lib/a file \u00e9.cpp", "lib/Other.cpp"]

        def git(*argv):
            # Compare two directories without creating or modifying a repository.
            opts = list(argv)
            selected = names
            if "--" in opts:
                i = opts.index("--")
                selected, opts = opts[i + 1:], opts[:i]
            for folder in ("old", "new"):
                for name in names:
                    path = repo / folder / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    if name not in selected:
                        path.unlink(missing_ok=True)
                        continue
                    lines = list(map(str, range(20)))
                    if folder == "new":
                        lines[0], lines[-1] = "++ b/MIRPrinter.cpp", "-- a/MIRPrinter.cpp"
                    path.write_text("\n".join(lines) + "\n")
            result = subprocess.run(["git", *opts, "--no-index", "old", "new"], cwd=repo, capture_output=True,
                                    env=dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1"))
            self.assertEqual(result.returncode, 1, result.stderr)
            return result.stdout.decode().replace("old/lib/", "lib/").replace("new/lib/", "lib/")

        forms = {"default": (), "no prefix": ("--no-prefix",), "other prefix": ("--src-prefix=i/", "--dst-prefix=w/"),
                 "stat": ("--stat", "-p"), "no context": ("-U0",), "binary": ("--binary",)}
        for config in ("diff.noprefix", "diff.mnemonicPrefix"):
            forms[config] = ("-c", config + "=true")
        for form, options in forms.items():
            with self.subTest(form):
                command = [*options, "diff"] if options[:1] == ("-c",) else ["diff", *options]
                self.assertEqual(sorted(set(rc.patch_files(git(*command)))), sorted(names))
                self.assertEqual(rc.touched(git(*command)), names[:1])
                self.assertEqual(rc.touched(git(*command, "--", *names[1:])), [])
        custom = rc.touched(git("diff", "--src-prefix=x/y/", "--dst-prefix=x/z/"))
        self.assertEqual(custom, ["x/y/" + names[0], "x/z/" + names[0]])
        for form in (["--color"], ["--stat"], ["--name-only"], ["--line-prefix=> "], ["--word-diff"]):
            with self.subTest(form):
                self.assertEqual(rc.touched(git("diff", *form)), unreadable)
        message = "From: Test <t@localhost>\nSubject: [PATCH] two\n\n- a list in the message\n---\n"
        self.assertEqual(rc.touched(message + git("diff", "--no-prefix")), names[:1])
        rename = (f"diff --git {names[0]} lib/Moved.cpp\nsimilarity index 100%\n"
                  f"rename from {names[0]}\nrename to lib/Moved.cpp\n")
        self.assertEqual(rc.touched(rename), names[:1])
        good = ("diff --git lib/Moved.cpp lib/Moved.cpp\nnew file mode 100644\n"
                "--- /dev/null\n+++ lib/Moved.cpp\n@@ -0,0 +1 @@\n+added\n")
        deletion = (f"diff --git {names[0]} {names[0]}\ndeleted file mode 100644\n"
                    f"--- {names[0]}\n+++ /dev/null\n@@ -1 +0,0 @@\n-deleted\n")
        self.assertEqual(rc.touched(deletion + good), names[:1])
        for bad in ("diff --cc lib/x.cpp\n", "Submodule llvm 1..2:\n", "@@@ -1 -1 +1 @@@\n", "--- lib/x.cpp\n"):
            with self.subTest(bad):
                self.assertEqual((rc.touched(good), rc.touched(good + bad)), ([], unreadable))
        self.assertEqual(rc.touched(good[:good.rindex("\n")][:good.rindex("\n+")]), unreadable)
        self.assertEqual(rc.touched(""), [])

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
            native = Path(LLC).resolve().name == "mir-llc" and os.environ.get("GMIR_MIR_ENGINE") != "paired"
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
                if Path(LLC).resolve().name == "mir-llc" and os.environ.get("GMIR_MIR_ENGINE") != "paired":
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
