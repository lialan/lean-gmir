import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"integration"))
import gisel
import region_fixtures as fx
import mir


BODY = """---
name: f
legalized: false
regBankSelected: false
selected: false
failedISel: false
body: |
  bb.1:
    liveins: $w0
    %0:_(i32) = COPY $w0
    %2:_(i32) = G_CONSTANT i32 0
    %1:_(i32) = G_ADD %0, %2
    $w0 = COPY %1(i32)
    RET_ReallyLR implicit $w0
...
"""


class Review(unittest.TestCase):
    def test_run(self):
        line, = gisel.runs("; RUN: llc -global-isel=0 %s\n; RUN: llc < %s -global-isel \\\n"
                           "; RUN: -mtriple amdgcn -stop-after=legalizer -o - | FileCheck %s")
        args = gisel.options(line)
        self.assertEqual(args, ["-global-isel", "-mtriple=amdgcn", "-stop-after=legalizer"])
        self.assertEqual(gisel.cuts(args, ""), ["after-legalizer"])
        hints = gisel.pass_hints(["llvm/lib/CodeGen/GlobalISel/IRTranslator.cpp",
                                  "llvm/lib/Target/AMDGPU/AMDGPUPostLegalizerCombiner.cpp"])
        self.assertEqual(gisel.cuts(args[:-1], "", hints), ["ir-translator", "amdgpu-reg-bank-select"])
        self.assertEqual(gisel.cuts(args[:-1], ""), ["legalizer", "amdgpu-reg-bank-select"])
        self.assertEqual(gisel.cuts(args, "", hints), ["after-legalizer"])
        self.assertEqual(gisel.options("llc -global-isel %s 2>&1 | FileCheck %s"), ["-global-isel"])
        for value in ["-stop-after=bogus", "-stop-after=legalizer -stop-before=legalizer", "2>file", "-load=plugin", "@args", "$(touch file)", "-o path", "-global-isel=0"]:
            with self.assertRaises(ValueError):
                gisel.options("llc -global-isel %s " + value)

    def test_discover_compiler_flags(self):
        for option in ('"-global-isel=1"', "'--global-isel'", '-global-isel="true"'):
            command = f"llc {option} %s | FileCheck %s"
            self.assertEqual(list(gisel.runs("; RUN: " + command)), [command])
            self.assertTrue(gisel.options(command))
        for option in ('"-global-isel=0"', '-global-isel-abort=1', '| FileCheck %s -global-isel'):
            self.assertEqual(list(gisel.runs("; RUN: llc %s " + option)), [])
        tail = " %s | FileCheck %s"
        for flag in ('"-run-pass=legalizer"', "'--run-pass' legalizer", '"-passes=legalizer"'):
            command = "llc " + flag + tail
            text = "# RUN: " + command
            self.assertEqual(list(gisel.runs(text, True, filecheck=True)), [command])
            self.assertEqual(list(gisel.runs(text, True)), [] if "-passes=" in flag else [command])
        self.assertFalse(list(gisel.runs("# RUN: llc" + tail + " -run-pass=legalizer", True)))
        bad = 'llc "-global-isel %s'
        good = "llc -global-isel %s"
        self.assertEqual(list(gisel.runs(f"; RUN: {bad}\n; RUN: {good}")), [bad, good])
        with self.assertRaises(ValueError):
            gisel.options(bad)

    def test_ir_target_for_pass_boundary(self):
        amdgpu = 'source_filename = "x"\ntarget triple="amdgcn-amd-amdhsa"'
        for text in (amdgpu, 'target /* gap */ triple = "amdgpu9.0a"',
                     'target triple = "aarch64"\ntarget triple="amdgcn"'):
            self.assertEqual(gisel.cuts(["-global-isel"], text, ["post"]), ["amdgpu-reg-bank-select"])
        self.assertEqual(gisel.cuts(["-mtriple=aarch64"], amdgpu), ["legalizer", "reg-bank-select"])
        self.assertEqual(gisel.cuts(["-stop-before=legalizer"], amdgpu), ["legalizer"])
        self.assertEqual(gisel.cuts([], '; target triple="amdgcn"'), ["legalizer", "reg-bank-select"])

    def test_irtranslator(self):
        line = "llc -global-isel -mattr=+sve -aarch64-enable-gisel-sve -stop-after=ir-translator %s"
        args = gisel.options(line)
        self.assertEqual(gisel.cuts(args, ""), ["ir-translator"])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"test.ll"
            with patch.object(gisel.subprocess, "run", return_value=subprocess.CompletedProcess(
                    [], 0, BODY.encode(), b"")) as run:
                _, functions = gisel.compile_side("llc", args, path, "ir-translator", path.with_suffix(".mir"))
                self.assertTrue(functions["f"])
                stops = [a for a in run.call_args.args[0] if a.startswith("-stop-")]
                self.assertEqual(stops, ["-stop-after=ir-translator"])
        late = BODY.replace("legalized: false", "legalized: true")
        self.assertIsNone(gisel.functions(late, "ir-translator")["f"])

    def test_virtual_copy(self):
        body = BODY.replace("G_ADD %0, %2", "COPY %0(i32)")
        lines = gisel.functions(body, "legalizer")["f"]
        _, _, code = gisel.computation(lines)
        self.assertIn("COPY %in0(i32)", code)
        with self.assertRaises(gisel.Unsupported):
            gisel.computation([x.replace("COPY %0", "COPY undef %0") for x in lines])

    def test_pointer_layout(self):
        left = """bb.0:
%0:_(i64) = COPY $x0
%1:_(p0) = G_INTTOPTR %0(i64)
%2:_(i64) = G_PTRTOINT %1(p0)
$x0 = COPY %2(i64)
RET_ReallyLR implicit $x0""".splitlines()
        right = left[:2] + ["$x0 = COPY %0(i64)", left[-1]]
        for layout in ("", "e-p:32:32", "e-p0:64:64:64:32", "e-pu0:64:64", "e-ni:0"):
            with self.subTest(layout=layout):
                cache = {}
                result = gisel.compare(left, right, None, cache, False, layout)
                self.assertEqual(result["status"], "UNSUPPORTED")
                self.assertIn("p0", result["reason"])
                self.assertFalse(cache)
        with tempfile.TemporaryDirectory() as tmp:
            cache = {}
            for layout in ("e-p270:32:32", "e-p0:64:64:64:64"):
                result = fx.check_slice(Path(tmp), gisel.compare(left, right, None, cache, False, layout))
                self.assertEqual(result["status"], "PROVED", result)
                for direction in ("forward", "reverse"):
                    self.assertEqual(result[direction]["replay"], "ACCEPTED")

    def test_run_pass(self):
        for separator in ("=", " "):
            line, = gisel.runs("# RUN: llc -run-pass" + separator +
                               "aarch64-prelegalizer-combiner %s -o - | FileCheck %s", True)
            args = gisel.options(line, True)
            self.assertEqual(gisel.cuts(args, ""), ["-run-pass=aarch64-prelegalizer-combiner"])
            self.assertTrue(gisel.functions(BODY, args[0])["f"])
        with self.assertRaises(ValueError):
            gisel.options("llc -run-pass=legalizer -load=library %s", True)
        self.assertIsNone(gisel.functions(BODY, "-run-pass=legalizer")["f"])

    def test_bitfield_rule(self):
        rule = '--aarch64postlegalizercombiner-only-enable-rule="bitfield_extract_from_and"'
        run = f"llc {rule} -mtriple aarch64 -run-pass=aarch64-postlegalizer-combiner %s"
        self.assertIn(rule.replace('"', ''), gisel.options(run, mir=True))
        for invalid in (run.replace(" aarch64 ", " amdgcn "), run.replace("postlegalizer-", "prelegalizer-"),
                        run.replace("aarch64post", "amdgpupost"), run.replace("and", "and,other"),
                        run.replace("and", "unknown"), run.replace(" %s", ",legalizer %s"),
                        run + " " + rule.replace("bitfield_extract_from_and", "simplify_demanded_bits"),
                        run + " -mtriple=riscv64", run + " -load=module"):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                gisel.options(invalid, mir=True)
        with self.assertRaises(ValueError):
            gisel.options("llc -global-isel %s " + rule)

    def test_demanded_bits_rule(self):
        for arch in ("aarch64", "amdgpu"):
            flag = f"-{arch}postlegalizercombiner-only-enable-rule="
            line = f"llc -run-pass={arch}-postlegalizer-combiner %s " + flag
            self.assertEqual(gisel.options(line + "simplify_demanded_bits", True)[-1],
                             flag + "simplify_demanded_bits")
            with self.assertRaises(ValueError):
                gisel.options(line + "another_rule", True)
            with self.assertRaises(ValueError):
                gisel.options("llc -global-isel %s " + flag + "simplify_demanded_bits")

    def test_output_copy_fixture(self):
        lines = gisel.functions(BODY, "-run-pass=combiner")["f"]
        fragment = lines[:-1]
        sig, _, code = gisel.computation(fragment, fixture=True)
        self.assertEqual(sig, (None, [("$w0", "i32")], [("$w0", "i32")]))
        self.assertTrue(code.endswith("ret %v1\n"))
        with self.assertRaises(gisel.Unsupported):
            gisel.computation(fragment)
        for other in (lines, fragment[:-1] + ["$w1 = COPY %1(i32)"],
                      fragment[:-1], fragment + ["UNKNOWN_TERMINATOR"],
                      fragment + ["%3:_(i32) = COPY $w1", "$w1 = COPY %3(i32)"]):
            result = gisel.compare(fragment, other, None, {}, False, "e", fixture=True)
            self.assertEqual(result["status"], "UNSUPPORTED")

    def test_stage(self):
        self.assertTrue(gisel.functions(BODY, "legalizer")["f"])
        for field in ["failedISel", "selected", "regBankSelected", "legalized"]:
            bad = BODY.replace(field + ": false", field + ": true")
            self.assertIsNone(gisel.functions(bad, "legalizer")["f"])
        self.assertIsNone(gisel.functions(BODY, "reg-bank-select")["f"])

    def test_debug_frames_after_embedded_ir(self):
        module = "--- |\n  define void @g() { unreachable }\n...\n"
        start = "# Machine code for function g: IsSSA\nbb.0:\n  S_ENDPGM 0\n"
        end = "# End machine code for function g.\n"
        frame = start + end
        self.assertEqual(gisel.dump_functions(module + frame), {"g": (["S_ENDPGM 0"], 0)})
        interrupted = start + "# *** IR Dump After Legalizer (legalizer) ***:\n  $vgpr0 = COPY %0(i32)\n" + end
        misplaced = frame.replace("bb.0:", "  S_CMP_EQ_U32 0, 0, implicit-def $scc\nbb.0:")
        for text in (start, end, end + start, start + frame + end, frame + frame, BODY + frame, frame + BODY,
                     interrupted, misplaced):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "ambiguous machine dump"):
                gisel.dump_functions(module + text)

    @fx.real_library_check
    def test_conflicting_debug_snapshots(self):
        import region_capture
        import region_replay

        fixture = ROOT / "tests/gmir/fixtures/pr-241191"
        module = (fixture / "module.mir").read_text()
        log = (fixture / "parent.log").read_text()
        pair = region_capture.instances(region_capture.frames(log))[0]
        self.assertEqual(pair["function"], "shl_and_positive_control")
        after = pair["after"]
        self.assertEqual(after.count("G_CONSTANT i32 4"), 1)
        changed = after.replace("G_CONSTANT i32 4", "G_CONSTANT i32 3")
        first = after.replace("# End machine", " # End machine")
        second = changed.replace("# Machine", " # Machine")
        conflict = module + first + second
        with self.assertRaisesRegex(ValueError, "ambiguous machine dump"):
            gisel.dump_functions(conflict)

        with tempfile.TemporaryDirectory() as tmp:
            snapshots = {"base.before": dict(sha256=region_capture.store(tmp, (module + pair["before"]).encode())),
                         "base.after": dict(sha256=region_capture.store(tmp, conflict.encode()))}
            capture = dict(captureCompiler=None, snapshots=snapshots)
            ident = dict(function=pair["function"], comparison="base.after_refines_base.before")
            with self.assertRaisesRegex(region_replay.BindingError, r"graph\.new\.json: ambiguous machine dump"):
                region_replay.Adapter().rebuild(tmp, capture, ident, "new")

    def test_pr(self):
        pr = dict(head=dict(sha="a"*40), base=dict(sha="b"*40), changed_files=2)
        path = "llvm/test/CodeGen/AArch64/f.ll"
        files = [dict(filename=path,status="added"), dict(filename="other.ll",status="removed")]
        with patch.object(gisel, "github", side_effect=[pr, files, pr, b"test"]) as api:
            self.assertEqual(list(gisel.inputs(["42"], {})), [(path,b"test")])
            self.assertIn("?ref="+"a"*40, api.call_args.args[0])

    def test_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            test = d/"input.ll"
            test.write_text("; RUN: llc -global-isel %s\n")
            base, head = d/"base", d/"head"
            from region_fixtures import module, pairs
            before, after = [module({"f": body}).replace("legalized:       true", "legalized:       false")
                             for body in pairs()["two_adjacent"]]
            for path, text in [(base, before), (head, after)]:
                path.write_text("#!/bin/sh\ncat <<'END'\n" + text + "END\n")
                path.chmod(0o755)

            def run(dest):
                output = subprocess.check_output(
                    [gisel.BIN, "review", test, "--base-llc", base, "--head-llc", head,
                     "--output", d/dest], text=True)
                return json.loads(output)["counts"]

            self.assertEqual(run("result"), {"PROVED": 2})
            report = json.loads((d/"result/report.json").read_text())
            fn = report["runs"][0]["functions"]["f"]
            for direction in ("forward", "reverse"):
                self.assertEqual(fn[direction]["basis"], "function-theorem")
            for binary, triple in [(base, "aarch64"), (head, "amdgcn")]:
                binary.write_text(f"""#!/bin/sh\ncat <<'END'\n  target triple = "{triple}"\n""" + BODY + "END\n")
            self.assertEqual(run("mismatch"), {"UNSUPPORTED": 2})
            head.write_text("#!/bin/sh\nexit 1\n")
            self.assertEqual(run("failure"), {"COMPILATION_FAILURE": 2})

    def test_unchanged_pass_requires_both_captures(self):
        before = BODY.replace("body:", "tracksRegLiveness: true\nbody:")
        after = before.replace("legalized: false", "legalized: true")
        frame = ("# Machine code for function f: IsSSA\n" +
                 BODY.split("body: |\n")[1].split("...")[0] +
                 "# End machine code for function f.\n")
        log = ("# *** IR Dump Before Legalizer (legalizer) ***:\n" + frame +
               "# *** IR Dump After Legalizer (legalizer) ***:\n" + frame.replace("IsSSA", "IsSSA, Legalized"))

        def skipped(snapshot=after, trace=log):
            return gisel.unchanged_pass_functions(before, snapshot, trace, ["legalizer"])

        self.assertEqual(skipped(), {"f"})
        self.assertFalse(skipped(after.replace("tracksRegLiveness: true", "tracksRegLiveness: false")))
        self.assertFalse(skipped(after.replace("$w0", "$w1")))
        self.assertFalse(skipped(after.replace("G_ADD", "G_UNKNOWN")))
        self.assertFalse(skipped('--- |\n  target triple = "aarch64"\n...\n' + after))
        self.assertFalse(skipped(trace=log.replace("G_ADD", "G_SUB", 1)))
        self.assertFalse(skipped(trace=log.replace("(legalizer)", "(other)")))
        self.assertFalse(skipped(trace=log.replace(", Legalized", "")))
        self.assertFalse(skipped(trace=log + log))
        self.assertFalse(skipped(trace=""))

    def test_pass_report(self):
        header = """--- |
  target triple = "aarch64"
  target datalayout = "e-m:e"
  define void @f() {
    unreachable
  }
...
"""
        before = header + BODY.replace("body:", "isSSA: true\nbody:")
        after = before.replace("legalized: false", "legalized: true").replace("G_ADD %0, %2", "COPY %0(i32)")
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            test = d/"case.mir"
            test.write_text("# RUN: llc -run-pass=legalizer %s | FileCheck %s\n")
            llc = d/"llc"
            llc.write_text(f"""#!/bin/sh
case "$1" in
-run-pass=none) cat <<'END'
{before}END
;;
-run-pass=legalizer) cat <<'END'
{after}END
;;
*) exit 1 ;;
esac
""")
            llc.chmod(0o755)
            out = d/"result"
            subprocess.check_output([gisel.BIN, "pass", test, "--llc", llc, "--output", out])
            report = json.loads((out/"report.json").read_text())
            self.assertTrue(report["forwardOnly"])
            # This fake binary emits no pass log. A snapshot alone cannot prove pairing.
            self.assertEqual(report["counts"], {"PAIR_UNVERIFIED": 1})
            self.assertEqual(report["summary"]["verdict"], "UNSUPPORTED")
            run, = report["runs"]
            cmd = [gisel.BIN, "diff", out/run["base"]["dump"], out/run["head"]["dump"],
                   "--forward", "--diff-only", "--output", d/"saved"]
            self.assertEqual(json.loads(subprocess.check_output(cmd))["counts"], {"GMIR_CHANGE": 1})
            head = out/run["head"]["dump"]
            head.write_text(head.read_text().replace("aarch64", "amdgcn"))
            mismatch = subprocess.run(cmd, capture_output=True)
            self.assertNotEqual(mismatch.returncode, 0)
            self.assertIn(b"incompatible targets", mismatch.stderr)
            llc.write_text("#!/bin/sh\nexit 1\n")
            result = subprocess.check_output([gisel.BIN, "pass", test, "--llc", llc, "--output", d/"bad"])
            self.assertEqual(json.loads(result)["counts"], {"COMPILATION_FAILURE": 1})

    def test_pass_stages(self):
        full = BODY.replace("body:", "isSSA: true\nbody:")
        for text in (BODY, full.replace("failedISel: false", "failedISel: true"),
                     full.replace("selected: false", "selected: true")):
            self.assertIsNone(gisel.functions(text, "dump", forward=True)["f"])
        for cut in ("legalizer", "instruction-select"):
            self.assertIsNone(gisel.functions(full, "-run-pass=" + cut, forward=True)["f"])
        self.assertEqual(gisel.functions(full, "dump", forward=True)["f"][1], 0)

    def test_pass_banks(self):
        text = (ROOT/"examples/sqadd-mixed.mir").read_text().replace(
            "), %lhs, %rhs", "), %lhs(i64), %rhs(i64)").replace("COPY %result\n=>", "COPY %result(i64)\n=>")
        self.assertEqual(mir.read_rewrite(text)[1]["model"], "neonCopies")
        with self.assertRaises(mir.Unsupported):
            mir.read_rewrite(text.replace("%rhs(i64)", "%rhs(i32)"))

    def test_pass_interleave(self):
        text = """interleave aarch64
bb.1 (%ir-block.0):
liveins: $q0, $q1, $q2, $x0
%0:_(p0) = COPY $x0
%1:_(<4 x i32>) = COPY $q0
%2:_(<4 x i32>) = COPY $q1
%3:_(<4 x i32>) = COPY $q2
%6:_(<4 x i32>) = G_IMPLICIT_DEF
%4:_(<8 x i32>) = G_SHUFFLE_VECTOR %1(<4 x i32>), %2, shufflemask(0, 1, 2, 3, 4, 5, 6, 7)
%5:_(<8 x i32>) = G_SHUFFLE_VECTOR %3(<4 x i32>), %6, shufflemask(0, 1, 2, 3, undef, undef, undef, undef)
%7:_(<12 x i32>) = G_SHUFFLE_VECTOR %4(<8 x i32>), %5, shufflemask(0, 4, 8, 1, 5, 9, 2, 6, 10, 3, 7, 11)
G_STORE %7(<12 x i32>), %0(p0) :: (store (<12 x i32>) into %ir.ptr, align 4)
RET_ReallyLR
=>
bb.1 (%ir-block.0):
liveins: $q0, $q1, $q2, $x0
%0:_(p0) = COPY $x0
%1:_(<4 x i32>) = COPY $q0
%2:_(<4 x i32>) = COPY $q1
%3:_(<4 x i32>) = COPY $q2
G_INTRINSIC_W_SIDE_EFFECTS intrinsic(@llvm.aarch64.neon.st3), %1(<4 x i32>), %2(<4 x i32>), %3(<4 x i32>), %0(p0) :: (store (<12 x i32>) into %ir.ptr, align 4)
RET_ReallyLR
"""
        self.assertEqual(mir.read_rewrite(text)[1]["model"], "interleavedStore")
        for a, b in [("0, 1, 2", "1, 0, 2"), ("0, 4, 8", "0, 4, 12"),
                     ("%ir.ptr", "%ir.other"), ("$q0, $q1", "$q1, $q1"), ("align 4", "align 1")]:
            with self.assertRaises(mir.Unsupported):
                mir.read_rewrite(text.replace(a, b, 1))
        swapped = (ROOT/"examples/st2.mir").read_text().replace("%y, %x, %p", "%x, %y, %p")
        with self.assertRaises(mir.Unsupported):
            mir.read_rewrite(swapped)
