"""Black-box tests. No imports from integration or region-core."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
BIN = Path(os.environ.get("MIR_BUILD", ROOT / ".build/mir")).resolve()
REAL = Path(os.environ.get("MIR_SAMPLES", ROOT / ".build/real")).resolve()


def run(tool, *args, ok=True, **env):
    p = subprocess.run([BIN / tool, *args], capture_output=True, timeout=90,
                       env=dict(os.environ, **env, PATH="/usr/bin:/bin"))
    if (p.returncode == 0) != ok:
        raise AssertionError((tool, args, p.returncode, p.stderr[:900]))
    return p.stdout


def unpack(path):
    with path.open("rb") as stream:
        while size := stream.read(4):
            yield json.loads(stream.read(int.from_bytes(size, "big")))


def reseal(path, frames):
    def frame(obj):
        data = json.dumps(obj, separators=(",", ":"), sort_keys=True).encode()
        return len(data).to_bytes(4, "big") + data

    content = b"".join(frame(item) for item in frames[:-1])
    trailer = dict(frames[-1], digest=hashlib.sha256(content).hexdigest(),
                   frames=len(frames) - 1, seq=len(frames))
    path.write_bytes(content + frame(trailer))


def fixture(body):
    return '''--- |
  target triple = "aarch64"
  define void @test() { ret void }
...
---
name: test
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $w0
    %0:_(i32) = COPY $w0
''' + "\n".join("    " + line for line in body.splitlines()) + '''
    $w0 = COPY %5(i32)
    $w1 = COPY %6(i32)
    RET_ReallyLR implicit $w0, implicit $w1
...
'''


OLD = """%1:_(i32) = G_CONSTANT i32 3
%2:_(i32) = G_ADD %0, %1
%3:_(i32) = G_CONSTANT i32 1
%4:_(i32) = G_CONSTANT i32 2
%5:_(i32) = G_ADD %2, %3
%6:_(i32) = G_ADD %2, %4"""
PAIRED = OLD.replace("i32 1", "i32 -1").replace("i32 2", "i32 -2").replace("G_ADD %2", "G_SUB %2")
SHARED = PAIRED.replace("i32 3", "i32 -3").replace("G_ADD %0", "G_SUB %0")


def single_output():
    body = "\n".join(line for line in OLD.splitlines() if not line.startswith(("%4:", "%6:")))
    return fixture(body).replace("    $w1 = COPY %6(i32)\n", "").replace(", implicit $w1", "")


class Native(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_value_tracking(self):
        source = self.root / "analysis.mir"
        source.write_text("""
--- |
  target triple = "aarch64"
  define void @first(ptr %p) { ret void }
  define void @second() { ret void }
  !0 = !{i8 -4, i8 9, i8 32, i8 40}
...
---
name: first
body: |
  bb.4:
    liveins: $x0
    %1:_(p0) = COPY $x0
    %0:_(i8) = G_LOAD %1 :: (load (i8) from %ir.p, !range !0)
    %sum:_(i8) = G_ADD %0, %0
    %2:_(i8) = G_ASSERT_ZEXT %sum, 4
    G_BR %bb.9
  bb.9:
    RET_ReallyLR
...
---
name: second
body: |
  bb.3:
    %0:_(i8) = G_CONSTANT i8 7
    RET_ReallyLR
...
""")
        args = ("analyze", source, "--llc", BIN / "mir-llc")
        f = json.loads(run("gmir-native", *args))["functions"]["first"]
        self.assertEqual(f["blocks"][0]["successors"], ["%bb.9"])
        self.assertEqual(f["blocks"][1]["predecessors"], ["%bb.4"])
        regs = f["registers"]
        self.assertEqual(regs["%0"]["printedRegister"], "%1")
        self.assertEqual(regs["%1"]["printedRegister"], "%0")
        self.assertEqual(regs["%0"]["uses"], [2, 2])
        self.assertEqual(f["body"][2]["uses"], ["%0", "%0"])
        self.assertEqual(regs["%sum"]["definitions"], [2])
        self.assertEqual(regs["%0"]["range"]["halfOpen"], [[252, 9], [32, 40]])
        self.assertEqual(regs["%2"]["assertion"], "urange(%2, 0, 15)")
        self.assertEqual(regs["%2"]["KnownBits"], "0000????")
        rewrite = self.root / "rule.mir"
        rule = "inputs %0:_(i8), %2:_(i8)\nret %0, %2\n=>\nret %0, %2\n"
        rewrite.write_text(rule)
        run("gmir-native", *args, "--rewrite", rewrite, ok=False)
        select = (*args, "--function=@first", "--integer-only", "--rewrite", rewrite)
        text = run("gmir-native", *select).decode()
        self.assertTrue(text.startswith(rule.splitlines()[0] + "\npre %0 KnownBits:????????"))
        self.assertIn("pre ranges(%0, 252, 9, 32, 40)\n", text)
        self.assertTrue(text.endswith("pre urange(%2, 0, 15)\nret %0, %2\n=>\nret %0, %2\n"))
        self.assertNotIn("FPClasses", text)
        for bad in [rule.replace("i8", "i16"), rule.replace("%2", "%3"),
                    rule.replace("ret %0, %2", "ret %other, %2")]:
            rewrite.write_text(bad)
            run("gmir-native", *select, ok=False)

    def test_saved_value_tracking(self):
        source = self.root / "saved.mir"
        text = (ROOT / "examples/value-tracking.mir").read_text()
        source.write_text(text.replace("%5:", "%15:"))
        integer, fp = self.root / "integer", self.root / "fp"
        rule = self.root / "rewrite"
        rule.write_text((ROOT / "examples/ctlz-nonzero.mir").read_text().replace("%5", "%15"))
        args = ("analyze", source, "--mtriple=aarch64")
        bits = "?" * 32
        fields = f"KnownBits:{bits} SignBits:1 IsKnownNeverZero:0"
        header = "name: @test\n  %15:_ "
        integer.write_text(header + fields + "\n")
        classes = "FPClasses:(nan pinf pzero psub pnorm) SignBitKnown:0"
        fp.write_text(header + classes + "\n")
        for files, guard in [([integer], fields), ([fp], classes),
                             ([fp, integer], fields + " " + classes)]:
            data = json.loads(run("gmir-native", *args, *files))
            regs = data["functions"]["test"]["registers"]
            self.assertEqual(regs["%15"]["printedRegister"], "%5")
            self.assertNotIn("KnownBits", regs["%2"])
            self.assertNotIn("FPClasses", regs["%9"])
            self.assertEqual(run("gmir-native", *args, *files, "--rewrite", rule).decode(),
                             f"pre %15 {guard}\n" + rule.read_text())
        run("gmir-native", *args, "--rewrite", rule, ok=False)
        rule.write_text("ret %7(p0)\n=>\nret %7\n")
        self.assertEqual(run("gmir-native", *args, "--rewrite", rule).decode(),
                         "pre align(%7, 8)\n" + rule.read_text())
        for extra in [(integer, integer), (fp, fp), (integer, "--integer-only"),
                      (integer, "--llc", BIN / "mir-llc")]:
            run("gmir-native", *args, *extra, ok=False)
        for value in ["", fields, header + fields + " junk", header + "KnownBits:?",
                      header + fields.replace(bits, "?" * 31),
                      header + fields.replace("SignBits:1", "SignBits:33"),
                      header + fields.replace("Zero:0", "Zero:2"),
                      header + classes.replace("nan", "qnan nan"),
                      header + classes.replace("Known:0", "Known:2"),
                      header.replace("@test", "@other") + fields,
                      header.replace("%15", "%5") + fields,
                      header.replace(":_", ":gpr") + fields]:
            integer.write_text(value)
            run("gmir-native", *args, integer, ok=False)

    def test_index_assertions(self):
        source = self.root / "assertions.mir"
        rule = self.root / "rule"
        source.write_text("""---
name: f
body: |
  bb.0:
    liveins: $w0, $x1
    %a:_(i32) = COPY $w0
    %b:_(i32) = G_ASSERT_SEXT %a, 8
    %c:_(i32) = G_ASSERT_ZEXT %a, 8
    %p:_(p0) = COPY $x1
    %q:_(p0) = G_ASSERT_ALIGN %p, 16
    %x:_(i32) = G_LOAD %q :: (load (i32), align 16)
...
""")
        args = ("analyze", source)
        result = json.loads(run("gmir-native", *args))["functions"]["f"]
        self.assertTrue(result["target"]["inferredFromBody"])
        self.assertTrue(result["target"]["triple"].startswith("aarch64"))
        for reg, ty, term in [("%b", "i32", "signbits(%b, 25)"),
                              ("%c", "i32", "urange(%c, 0, 255)"),
                              ("%q", "p0", "align(%q, 16)")]:
            rule.write_text(f"ret {reg}({ty})\n=>\nret {reg}\n")
            self.assertEqual(run("gmir-native", *args, "--rewrite", rule).decode(),
                             f"pre {term}\n" + rule.read_text())
        for reg, ty in [("%a", "i32"), ("%p", "p0"), ("%x", "i32"), ("%c", "i16")]:
            rule.write_text(f"ret {reg}({ty})\n=>\nret {reg}\n")
            run("gmir-native", *args, "--rewrite", rule, ok=False)
        source.write_text(source.read_text().replace("    liveins: $w0, $x1\n", ""))
        self.assertIn(b"undefined physical register", run("gmir-native", *args, ok=False))

    def test_tracking_symbols(self):
        # LLVM YAML quotes apostrophes, while ValueTracking escapes bytes.
        names = [
            ("'a''b'", '"a\'b"', "a'b"),
            ("'a\"b'", r'"a\22b"', 'a"b'),
            (r"'a\b'", r'"a\\b"', "a\\b"),
            ('"中文"', r'"\E4\B8\AD\E6\96\87"', "中文"),
            (r'"\x01sym"', r'"\01sym"', "\x01sym"),
            ("'@f'", '"@f"', "@f"),
            ("'2'", '"2"', '"2"'),
            ("'\"2\"'", r'"\222\22"', r'"\222\22"'),
        ]
        source = self.root / "names.mir"
        report = self.root / "names.txt"
        source.write_text("".join(f"---\nname: {yaml}\nbody: |\n  bb.0:\n"
                                  "    liveins: $w0\n    %0:_(i32) = COPY $w0\n...\n"
                                  for yaml, _, _ in names))
        self.assertIn(b"ambiguous MIR target", run("gmir-native", "analyze", source, ok=False))
        report.write_text("".join(f"name: @{ir}\n  %0:_ KnownBits:{i:032b} SignBits:1 "
                                  "IsKnownNeverZero:0\n" for i, (_, ir, _) in enumerate(names)))
        for args in [(source, report, "--mtriple=aarch64"), (report,)]:
            data = json.loads(run("gmir-native", "analyze", *args))
            self.assertEqual({k: f["registers"]["%0"]["KnownBits"]
                              for k, f in data["functions"].items()},
                             {k: f"{i:032b}" for i, (_, _, k) in enumerate(names)})
            one = json.loads(run("gmir-native", "analyze", *args, "--function", r'@"a\22b"'))
            self.assertEqual(list(one["functions"]), ['a"b'])
        for bad in [r'@"\0"', r'@"\GG"', r'@"\FF"', r'@"a"b"', '@x\nname: @"x"']:
            report.write_text(f"name: {bad}\n")
            run("gmir-native", "analyze", report, ok=False)

    def test_tracking_pass_frames(self):
        source = self.root / "dump"
        integer = "GISelValueTrackingPrinterPass"
        fp = "GISelValueTrackingFPClassPrinterPass"
        mir = ROOT / "examples/value-tracking.mir"
        args = ("analyze", source)
        log = subprocess.run([BIN / "mir-llc", mir, "-mtriple=aarch64",
                              "-passes=print<gisel-value-tracking>,print<gisel-value-tracking-fpclass>",
                              "-print-before-all", "-print-after-all", "-o", os.devnull],
                             capture_output=True, check=True, text=True, timeout=90).stderr
        source.write_text(log)
        frames = json.loads(run("gmir-native", *args))["snapshots"]["test"]
        self.assertEqual([f["pass"]["id"] for f in frames], [integer, integer, fp, fp])
        for i, frame in enumerate(frames):
            self.assertEqual(frame["index"], i)
            self.assertEqual(frame["pass"]["position"], ("Before", "After")[i % 2])
            reg = frame["registers"]["%5"]
            self.assertEqual("FPClasses" in reg, i >= 2)
            self.assertEqual("KnownBits" in reg, i < 2)
        rule = ROOT / "examples/ctlz-nonzero.mir"
        run("gmir-native", *args, "--pass", integer, "--rewrite", rule, ok=False)
        first = log.split("; *** IR Dump After", 1)[0]
        source.write_text(first)
        result = run("gmir-native", *args, "--pass", integer, "--rewrite", rule)
        self.assertIn(b"IsKnownNeverZero:1", result)
        self.assertNotIn(b"FPClasses", result)
        for bad in [first.replace(integer, fp), first.replace("name: @test", "name: @other"),
                    first.replace("%5:_ KnownBits", "%99:_ KnownBits"),
                    log.replace("G_CONSTANT i32 31", "G_CONSTANT i32 30", 1),
                    log.replace("After " + integer, "After " + fp, 1),
                    log.replace("function test.", "function other.", 1),
                    first.replace("COPY $w0", "COPY $w0\n  %10:_(i128) = COPY $w0")]:
            source.write_text(bad)
            data = json.loads(run("gmir-native", *args, ok=False))
            self.assertEqual(data["status"], "INVALID_INPUT")

    def test_tracking_anonymous_dump(self):
        source = self.root / "anonymous"
        dump = """name: @1
  %0:_ KnownBits:00000001 SignBits:7 IsKnownNeverZero:1
; *** IR Dump After GISelValueTrackingPrinterPass on  ***
# Machine code for function : IsSSA
bb.0:
  %0:_(i8) = G_CONSTANT i8 1
# End machine code for function .
"""
        source.write_text(dump)
        args = ("analyze", source)
        result = json.loads(run("gmir-native", *args, "--function", "@1"))["functions"]["1"]
        self.assertEqual(result["target"], {"parserOnly": "aarch64"})
        self.assertNotIn("machine", result)
        self.assertEqual(result["registers"]["%0"]["KnownBits"], "00000001")
        for bad in [dump.replace("@1", '@"1"'), dump.replace("@1", "@other"),
                    dump.replace("i8 1", "i8 1\n  %1:_(p0) = G_IMPLICIT_DEF")]:
            source.write_text(bad)
            run("gmir-native", *args, ok=False)

    def test_tracking_phi_source_slots(self):
        source = self.root / "phi.mir"
        source.write_text("""--- |
  target triple = "aarch64"
  define void @join() { entry: ret void }
...
---
name: join
body: |
  bb.4.entry (align 16, max-bytes-for-alignment 7, bb_id 17 3):
    successors: %bb.12(3), %bb.7(0x1)
    liveins: $w0:0x1, $x1:0x2
    %8:_(i32) = COPY $w0
    %0:_(i1) = G_TRUNC %8
    G_BRCOND %0, %bb.12
    G_BR %bb.7
  bb.7:
    %inc:_(i32) = G_CONSTANT i32 42
    G_BR %bb.12
  bb.12:
    %3:_(i32) = G_PHI %inc, %bb.7, %8, %bb.4
    $w0 = COPY %3
    RET_ReallyLR implicit $w0
...
""")
        args = ("analyze", source, "--llc", BIN / "mir-llc")
        f = json.loads(run("gmir-native", *args))["functions"]["join"]
        entry, other, join = f["blocks"]
        self.assertEqual(entry["irBlock"], "%ir-block.entry")
        self.assertEqual(entry["liveInMasks"], {"$w0": 1, "$x1": 2})
        self.assertEqual(entry["alignment"], 16)
        self.assertEqual(entry["maxBytesForAlignment"], 7)
        self.assertEqual(entry["bbId"], {"baseId": 17, "cloneId": 3})
        self.assertEqual(entry["branchTargets"], ["%bb.12", "%bb.7"])
        self.assertEqual(entry["successorSource"], "printed")
        self.assertEqual(entry["weights"], {"%bb.12": 3, "%bb.7": 1})
        self.assertEqual(entry["probabilityNumerators"],
                         {"%bb.12": 0x60000000, "%bb.7": 0x20000000})
        self.assertEqual(other["successorSource"], "llc")
        self.assertNotIn("bbId", other)
        self.assertNotIn("weights", other)
        self.assertEqual(other["probabilityNumerators"], {"%bb.12": 0x80000000})
        self.assertEqual(join["predecessors"], ["%bb.4", "%bb.7"])
        self.assertNotIn("branchTargets", join)
        phi = f["body"][join["start"]]
        self.assertEqual(phi["blockOperands"], ["%bb.7", "%bb.4"])
        self.assertEqual(phi["incoming"], [{"value": "%inc", "block": "%bb.7"},
                                           {"value": "%8", "block": "%bb.4"}])
        self.assertEqual(phi["operands"][3]["register"], "%8")
        self.assertEqual(phi["operands"][4]["block"], 0)
        self.assertEqual(phi["operands"][4]["blockRef"], "%bb.4")
        self.assertEqual(f["registers"]["%8"]["uses"], [1, 6])
        source.write_text(source.read_text().replace("%inc, %bb.7", "%inc, %bb.4"))
        run("gmir-native", *args, ok=False)

    def test_value_tracking_rejects_mismatched_printer(self):
        tool = self.root / "llc"
        source = ROOT / "examples/value-tracking.mir"
        for mutation, error in [
            ("sed -i 's/IsKnownNeverZero:1/IsKnownNeverZero:0/' log", "report differs"),
            ("echo '# changed' >> \"$5\"", "canonical MIR differs"),
        ]:
            tool.write_text(f"""#!/bin/sh
set -eu
"{BIN / 'mir-llc'}" "$@" 2>log
{mutation}
cat log >&2
""")
            tool.chmod(0o755)
            result = subprocess.run([BIN / "gmir-native", "analyze", source, "--llc", tool,
                                     "--mtriple=aarch64"], cwd=self.root, text=True,
                                    capture_output=True, timeout=90)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, result.stderr)
            self.assertEqual(result.stdout, "")

    def capture(self, name, text):
        path = self.root / name
        path.with_suffix(".mir").write_text(text)
        run("mir-llc", "-run-pass=none", path.with_suffix(".mir"), "-o", "-",
            MIR_CAPTURE=str(path), MIR_PASSES="@import")
        return path

    def compare(self, old, new, *options, suffix=""):
        left = self.capture("before" + suffix, old)
        right = self.capture("after" + suffix, new)
        data = run("mir", "compare", left, right, *options)
        self.assertEqual(data, run("mir", "compare", left, right, *options, "--force-collisions"))
        path = self.root / "report"
        path.write_bytes(data)
        run("mir-check", "check-compare", left, right, path)
        return json.loads(data)["pairs"][0]["analysis"]

    def diagnostic(self, *args, status=2, stdout=subprocess.PIPE):
        result = subprocess.run([BIN / args[0], *args[1:]], stdout=stdout, stderr=subprocess.PIPE,
                                text=True, timeout=90, env=dict(os.environ, PATH="/missing"))
        self.assertEqual(result.returncode, status, result.stderr[:900])
        records = [json.loads(line.removeprefix("mir-diagnostic: "))
                   for line in result.stderr.splitlines() if line.startswith("mir-diagnostic: ")]
        self.assertTrue(records, result.stderr[:900])
        self.assertEqual(records[-1]["format"], "MirDiagnostic/v1")
        return records[-1]

    def test_lean_worker_reply(self):
        # The native driver locates the worker relative to its executable.
        driver = self.root / ".build/mir/gmir-native"
        driver.parent.mkdir(parents=True)
        shutil.copy(BIN / driver.name, driver)
        (driver.parent / "mir-llc").symlink_to(BIN / "mir-llc")
        worker = self.root / ".lake/build/bin/gmir"
        worker.parent.mkdir(parents=True)
        for size, reason in [(3, "invalid Lean worker frame"),
                             (2, "unexpected Lean response count")]:
            with self.subTest(size=size):
                worker.write_text(f"#!/bin/sh\nprintf '\\000\\000\\000\\00{size}[]'\n")
                worker.chmod(0o700)
                result = self.diagnostic(driver, "check", ROOT / "examples/xor.mir")
                self.assertEqual((result["code"], result["reason"]), ("INVALID_INPUT", reason))

    def test_diagnose_llvm_input(self):
        left, right = self.root / "a.mir", self.root / "bad input.mir"
        left.write_text(fixture(OLD))
        bad = "G_INVALID_" + "X" * 600
        right.write_text(fixture(OLD.replace("G_ADD", bad, 1)))
        result = self.diagnostic("gmir-native", "diff", left, right, "--diff-only")
        self.assertEqual(result["code"], "LLVM_MIR_INPUT")
        self.assertEqual((result["file"], result["side"]), (str(right), "new"))
        self.assertEqual((result["function"], result["block"]), ("test", "bb.0"))
        self.assertEqual((result["line"], result["column"]), (13, 17))
        self.assertEqual(result["sourceLine"], right.read_text().splitlines()[12])
        self.assertIn("unknown machine instruction name", result["reason"])
        self.assertIn(bad, result["stderr"])
        self.assertIn(str(right), result["argv"])
        left.write_text(fixture(OLD).replace("tracksRegLiveness", "unknownAttribute"))
        result = self.diagnostic("gmir-native", "diff", left, right, "--diff-only")
        self.assertEqual((result["code"], result["line"], result["side"]),
                         ("LLVM_YAML_INPUT", 7, "old"))
        self.assertNotIn("block", result)
        path = self.root / "bad.ll"
        path.write_text("define void @foo() { ret vxxx }\n")
        result = self.diagnostic("gmir-native", "pass", path, "--pass", "legalizer",
                                 "--run", "llc -mtriple=aarch64 -global-isel %s", "--diff-only")
        self.assertEqual((result["code"], result["line"], result["column"]),
                         ("LLVM_IR_INPUT", 1, 26))

    def test_diagnose_binding_and_replay(self):
        left, right, out = self.root / "a.mir", self.root / "b.mir", self.root / "evidence"
        text = single_output()
        left.write_text(text)
        right.write_text(text.replace("G_ADD", "G_FADD", 1))
        result = self.diagnostic("gmir-native", "diff", left, right, "--output", out,
                                 "--strict-ci", status=3)
        self.assertEqual((result["code"], result["side"], result["file"]),
                         ("UNSUPPORTED_BINDING", "new", str(right)))
        self.assertEqual((result["mi"], result["instruction"]["mnemonic"]), (2, "G_FADD"))
        self.assertNotIn("line", result)
        self.assertEqual(json.loads((out / "report.json").read_text())["counts"], {"UNSUPPORTED": 1})
        run("gmir-native", "replay", "--strict", "--evidence", out)
        (out / "report.json").write_text("{}")
        result = self.diagnostic("gmir-native", "replay", "--strict", "--evidence", out)
        self.assertEqual((result["code"], result["reason"]), ("REPLAY_FAILED", "mismatched report.json"))

    def test_diagnose_coverage_and_bridge(self):
        left, right = self.root / "a.mir", self.root / "b.mir"
        text = single_output()
        left.write_text(text.replace("    %5:", "    %4:_(i32) = G_SUB %0, %1\n    $w2 = COPY %4(i32)\n    %5:"))
        right.write_text(text)
        result = self.diagnostic("gmir-native", "diff", left, right, "--diff-only", status=0)
        self.assertEqual((result["code"], result["side"], result["opcode"]),
                         ("SSA_COVERAGE", "old", "G_SUB"))
        self.assertIn(["old", result["mi"], "unresolved"], result["gaps"])
        # The helper deliberately runs with an empty executable search path.
        left.write_text(text.replace("G_ADD", "G_SUB", 1))
        result = self.diagnostic("gmir-native", "diff", left, right)
        self.assertEqual((result["stage"], result["code"], result["claim"]),
                         ("proof", "LEAN_BRIDGE", "claim-0.lean"))
        self.assertIn("python3", result["reason"])

    def test_diagnose_invalid_run(self):
        path = self.root / "bad.run"
        path.write_bytes(b"\xff" * 4)
        for tool in ("mir", "mir-check"):
            result = self.diagnostic(tool, "info", path)
            self.assertEqual((result["code"], result["file"]), ("INVALID_RUN", str(path)))
            self.assertEqual((result["frame"], result["offset"], result["reason"]), (1, 0, "frame length"))

    def test_separate(self):
        a = self.compare(fixture(OLD), fixture(PAIRED))
        self.assertEqual([len(c["ports"]) for c in a["regions"]], [1, 1])
        self.assertFalse(a["gaps"])

    def test_shared(self):
        a = self.compare(fixture(OLD), fixture(SHARED))
        self.assertEqual(a["regions"], [{"old": [2, 5, 6], "new": [2, 5, 6], "ports": [0, 1]}])

    def test_joint(self):
        a = self.compare(fixture(OLD), fixture(SHARED), "--joint=2:2")
        self.assertEqual((len(a["regions"]), len(a["ports"])), (3, 3))
        self.assertEqual(a["old"]["interfaces"], [["node", 6, 2], ["node", 5, 2]])

    def test_joint_order(self):
        left = fixture("""%1:_(i32) = G_CONSTANT i32 3
%2:_(i32) = G_ADD %0, %1
%3:_(i32) = G_MUL %2, %1
%5:_(i32) = G_AND %3, %1
%6:_(i32) = G_OR %3, %1""")
        right = left.replace("G_ADD", "G_SUB").replace("G_MUL", "G_XOR")
        a = self.compare(left, right, "--joint=2:2", "--joint=3:3")
        self.assertEqual(len(a["regions"]), 4)
        old, new, report = (self.root / name for name in ("before", "after", "report"))
        result = self.diagnostic("mir", "compare", old, new, "--joint=2:3", "--joint=3:2")
        self.assertEqual(result["reason"], "cyclic joint dependencies")
        doc = json.loads(report.read_bytes())
        doc["pairs"][0]["analysis"]["joints"] = [[2, 3], [3, 2]]
        report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
        result = self.diagnostic("mir-check", "check-compare", old, new, report)
        self.assertEqual(result["reason"], "cyclic joint dependencies")

    def test_joint_result_slots(self):
        left = fixture("""%1:_(i32) = G_CONSTANT i32 3
%2:_(i32), %3:_(i1) = G_UADDO %0, %1
%4:_(i32) = G_ZEXT %3(i1)
%5:_(i32) = G_ADD %2, %2
%6:_(i32) = G_OR %4, %1""")
        right = left.replace("G_UADDO", "G_USUBO").replace("G_ADD", "G_SUB").replace("G_OR", "G_XOR")
        a = self.compare(left, right, "--joint=2:2")
        self.assertFalse(a["gaps"])
        self.assertEqual(a["regions"][0], {"old": [2], "new": [2], "ports": [2, 3]})
        self.assertEqual([(p["old"], p["new"]) for p in a["ports"] if p.get("kind") == "joint"],
                         [([2, 0], [2, 0]), ([2, 1], [2, 1])])
        for side in ("old", "new"):
            self.assertCountEqual(a[side]["interfaces"], [["node", 4, 2], ["node", 4, 2],
                                                           ["node", 3, 3]])
        old, new, report = (self.root / name for name in ("before", "after", "report"))
        doc = json.loads(report.read_bytes())
        doc["pairs"][0]["analysis"]["ports"][3]["old"][1] = 0
        report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
        run("mir-check", "check-compare", old, new, report, ok=False)
        analysis = doc["pairs"][0]["analysis"]
        analysis["ports"][3]["old"][1] = 1
        analysis["new"]["interfaces"].remove(["node", 4, 2])
        report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
        run("mir-check", "check-compare", old, new, report, ok=False)
        dead = self.capture("dead", right.replace("G_SUB %2, %2", "G_SUB %0, %1"))
        result = self.diagnostic("mir", "compare", old, dead, "--joint=2:2")
        self.assertEqual(result["reason"], "unused joint")

    def test_reorder(self):
        lines = OLD.splitlines()
        lines[-2:] = reversed(lines[-2:])
        a = self.compare(fixture(OLD), fixture("\n".join(lines)))
        self.assertEqual(a["placement"], [[5, 6, "reordered"], [6, 5, "reordered"]])
        self.assertFalse(a["regions"])

    def test_rename(self):
        # Without an explicit declaration table LLVM allocates dense vreg
        # numbers in first-use order and erases this spelling difference.
        declarations = "".join(f"  - {{ id: {n}, class: _ }}\n" for n in range(10))
        old = fixture(OLD).replace("body:", f"registers:\n{declarations}body:")
        a = self.compare(old, old.replace("%2", "%9"))
        self.assertEqual(len(a["registerPairs"]), 1)
        self.assertFalse(a["regions"] or a["placement"] or a["gaps"])

    def test_literal(self):
        a = self.compare(fixture(OLD), fixture(OLD.replace("i32 1", "i32 7")))
        self.assertTrue(a["ports"])
        self.assertFalse(a["registerPairs"])

    def test_cse_and_clone(self):
        dup = fixture(OLD.replace("G_ADD %2, %4", "G_ADD %2, %3"))
        one = dup.replace("    %6:_(i32) = G_ADD %2, %3\n", "").replace("%6(i32)", "%5(i32)")
        a = self.compare(dup, one)
        self.assertEqual(a["regions"], [{"old": [5, 6], "new": [5], "ports": [0, 1]}])
        self.assertNotIn([6, 5], a["context"])
        self.root = self.root / "reverse"
        self.root.mkdir()
        a = self.compare(one, dup)
        self.assertEqual(a["regions"], [{"old": [5], "new": [5, 6], "ports": [0, 1]}])

    def test_results(self):
        old = fixture("%1:_(i64) = G_ZEXT %0\n%5:_(i32), %6:_(i32) = G_UNMERGE_VALUES %1")
        new = old.replace("COPY %5", "COPY %7").replace("COPY %6", "COPY %5").replace("COPY %7", "COPY %6")
        a = self.compare(old, new)
        self.assertEqual([(v["old"], v["new"]) for v in a["ports"]],
                         [([2, 0], [2, 1]), ([2, 1], [2, 0])])

    def test_overflow_binding(self):
        out = self.root / "overflow"
        doc = json.loads(run("gmir-native", "pass", REAL / "legalize-uaddo.mir",
                             "--pass", "legalizer", "--diff-only", "--output", out))
        functions = doc["runs"][0]["functions"]
        index = functions["test_uaddo_s64"]["index"]
        path = out / f"binding-{index}.json"
        rule = json.loads(path.read_text())
        self.assertEqual(rule["kind"], "Rule")
        ports = json.loads((out / "machine.json").read_text())["pairs"][index]["analysis"]["ports"]
        self.assertEqual([(p["old"], p["new"]) for p in ports],
                         [([2, 1], [5, 1]), ([2, 0], [6, 0])])
        self.assertEqual(rule["sourceMap"][0][2][2::2], [["n", 0, 0], ["n", 0, 1]])
        insts = rule["programs"][1]["insts"]
        low, flag, high, carry = [i for i in insts if i[3] in ("G_UADDO", "G_UADDE")]
        self.assertEqual([(i[3], i[1], i[5]) for i in (low, flag, high, carry)],
                         [("G_UADDO", 32, 0), ("G_UADDO", 1, 1),
                          ("G_UADDE", 32, 0), ("G_UADDE", 1, 1)])
        self.assertEqual(high[4], carry[4])
        self.assertEqual(high[4][2], ["read", 1, flag[2]])
        vec = functions["test_uaddo_v2s16"]["index"]
        dag = json.loads((out / f"binding-{vec}.json").read_text())["dag"]
        self.assertEqual([node[1:] for node in dag["nodes"] if node[0] == "G_UADDO"],
                         [[[16, 1], [["in", k, 16], ["in", k + 2, 16]]] for k in range(2)])
        self.assertEqual(len(dag["outputs"]), 4)
        replay = ("gmir-native", "replay", "--strict", "--evidence", out)
        self.assertEqual(json.loads(run(*replay))["libraryChecks"], 0)
        high[4][2][2] = low[2]
        path.write_text(json.dumps(rule, sort_keys=True, separators=(",", ":")) + "\n")
        self.assertEqual(self.diagnostic(*replay)["reason"], f"mismatched {path.name}")

    def test_unused_chain(self):
        right = single_output()
        left = right.replace("    %5:", """    %7:_(i32), %8:_(i1) = G_UADDO %0, %1
    %9:_(i32) = G_ZEXT %8(i1)
    %10:_(i32) = G_SUB %7, %9
    %5:""")
        a = self.compare(left, right)
        self.assertFalse(a["gaps"])
        self.assertEqual(a["old"]["owner"][4:7], ["unused"] * 3)
        # Older snapshots have no LLVM removal predicate.
        path = self.root / "before"
        events = list(unpack(path))
        facts = next(e["side"]["facts"] for e in events if "side" in e)
        for mi in facts["mi"]:
            del mi["wouldBeTriviallyDead"]
        reseal(path, events)
        run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v5"
        reseal(path, events)
        legacy = json.loads(run("mir", "compare", path, self.root / "after"))
        self.assertEqual(legacy["pairs"][0]["analysis"]["old"]["owner"][4:7], ["gap"] * 3)

    def test_unused_physical_source(self):
        right = single_output().replace("liveins: $w0", "liveins: $w0, $w2")
        left = right.replace("    %5:", """    %7:_(i32) = COPY $w2
    %8:_(i32) = G_ADD %7, %1
    $w3 = COPY %0(i32)
    %9:_(i32) = COPY $w3
    %5:""")
        a = self.compare(left, right)
        self.assertEqual(a["old"]["owner"][4:8], ["unused", "unused", "gap", "unused"])
        self.assertEqual(a["gaps"], [["old", 6, "unresolved"]])
        self.assertIn([7, 1, 6, 0, "W3"], a["old"]["dependencies"])

    def test_unused_physical_tuple(self):
        for name, functions in (("mask64", ("negative_and_test_incorrect_types",
                                            "negative_or_test_incorrect_types")),
                                ("urem", ("urem_v2s16_var_const4_build_vector_trunc",))):
            source = REAL / (name + ".run")
            path = self.root / "report"
            path.write_bytes(run("mir", "analyze", source))
            run("mir-check", "check", source, path)
            rows = {p["fn"]: p["analysis"] for p in json.loads(path.read_bytes())["pairs"]}
            self.assertFalse([gap for a in rows.values() for gap in a["gaps"]])
            for fn in functions:
                self.assertEqual(rows[fn]["old"]["owner"][1], "unused")

    def test_unused_effects(self):
        right = single_output()
        left = right.replace("    %5:", """    %7:_(i32), %8:_(i1) = G_UADDO %0, %1
    %9:_(i32) = G_ZEXT %8(i1)
    $w2 = COPY %9(i32)
    %10:_(i32) = G_UDIV %0, %1
    %5:""")
        a = self.compare(left, right)
        self.assertEqual(a["old"]["owner"][4:8], ["gap"] * 4)
        self.assertIn(["old", 7, "unpaired-event"], a["gaps"])
        report = self.root / "report"
        data = report.read_bytes()
        self.assertIn(b'"gap"', data)
        report.write_bytes(data.replace(b'"gap"', b'"unused"', 1))
        run("mir-check", "check-compare", self.root / "before", self.root / "after", report, ok=False)

    def test_unused_vector_extension(self):
        source = REAL / "mul-overflow.run"
        report = self.root / "report"
        report.write_bytes(run("mir", "analyze", source))
        run("mir-check", "check", source, report)
        rows = json.loads(report.read_bytes())["pairs"]
        self.assertEqual(len(rows), 10)
        self.assertFalse([gap for row in rows for gap in row["analysis"]["gaps"]])
        a = rows[8]["analysis"]
        self.assertEqual(a["old"]["owner"][11], "unused")
        self.assertIn([11, 1, 10, 1, ""], a["old"]["dependencies"])
        self.assertEqual(len(a["ports"]), 3)

    def test_shuffle_masks(self):
        text = fixture("""%1:_(<2 x i32>) = G_BUILD_VECTOR %0, %0
%2:_(<2 x i32>) = G_SHUFFLE_VECTOR %1, %1, shufflemask(3, undef)
%5:_(i32), %6:_(i32) = G_UNMERGE_VALUES %2""")
        analysis = self.compare(text, text.replace("(3, undef)", "(1, undef)"))
        self.assertTrue(analysis["regions"])
        path = self.root / "before"
        events = list(unpack(path))
        facts = next(e["side"]["facts"] for e in events if "side" in e)
        mask, = [op for mi in facts["mi"] for op in mi["operands"] if "shuffleMask" in op]
        self.assertEqual(mask["shuffleMask"], [3, -1])
        for bad in ([], [0, -2], ["1"], [1 << 31]):
            mask["shuffleMask"] = bad
            reseal(path, events)
            run("mir", "info", path, ok=False)
        del mask["shuffleMask"]
        mask["detail"] = "see-mir"
        reseal(path, events)
        run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v8"
        reseal(path, events)
        run("mir", "info", path)

    def test_aarch64_register_views(self):
        left, right = self.root / "a.mir", self.root / "b.mir"
        for reg, bits in (("b", 8), ("h", 16), ("s", 32), ("d", 64), ("q", 128)):
            out = self.root / reg
            text = f"""--- |
  target triple = "aarch64"
  define void @views() {{ ret void }}
...
---
name: views
body: |
  bb.0:
    liveins: $x2, ${reg}2
    %0:_(i{bits}) = COPY ${reg}2
    %1:_(i{bits}) = G_CONSTANT i{bits} 0
    %2:_(i{bits}) = G_ADD %0, %1
    ${reg}2 = COPY %2
    RET_ReallyLR implicit ${reg}2
...
"""
            left.write_text(text)
            right.write_text(text.replace("G_ADD", "G_SUB"))
            run("gmir-native", "diff", left, right, "--diff-only", "--output", out)
            rule = json.loads((out / "binding-0.json").read_text())
            self.assertEqual(rule["kind"], "Rule", rule)
            self.assertEqual(rule["exit"], reg.upper() + "2")
            self.assertEqual(rule["dag"]["inputs"], [bits, 64])
            self.assertEqual([p["width"] for p in rule["programs"]], [bits, bits])
        for alias in ("$b2", "$w2"):
            left.write_text(text.replace("liveins: $x2", f"liveins: {alias}, $x2"))
            diag = self.diagnostic("gmir-native", "diff", left, right, "--diff-only", status=0)
            self.assertEqual(diag["reason"], "unsupported or aliased AArch64 live-in")

    def test_aarch64_untracked_input_views(self):
        left, right = self.root / "a.mir", self.root / "b.mir"
        text = single_output().replace("tracksRegLiveness: true", "tracksRegLiveness: false")
        text = text.replace("%0:_(i32) = COPY $w0",
                            "%7:_(i64) = COPY $x0\n    %0:_(i32) = G_TRUNC %7")
        for name, declaration in (("partial", "liveins: $w0"), ("absent", "")):
            source = text.replace("liveins: $w0", declaration)
            left.write_text(source)
            right.write_text(source.replace("G_ADD", "G_SUB"))
            out = self.root / name
            run("gmir-native", "diff", left, right, "--diff-only", "--output", out)
            rule = json.loads((out / "binding-0.json").read_text())
            self.assertEqual(rule["dag"]["inputs"], [64])
        right.write_text(single_output().replace("tracksRegLiveness: true", "tracksRegLiveness: false"))
        diag = self.diagnostic("gmir-native", "diff", left, right, "--diff-only", status=0)
        self.assertEqual(diag["reason"], "unsupported or aliased AArch64 input")
        tracked = text.replace("tracksRegLiveness: false", "tracksRegLiveness: true")
        left.write_text(tracked)
        right.write_text(tracked.replace("G_ADD", "G_SUB"))
        out = self.root / "tracked"
        run("gmir-native", "diff", left, right, "--diff-only", "--output", out)
        rule = json.loads((out / "binding-0.json").read_text())
        self.assertEqual(rule["entry"], [["X0", 0]])
        self.assertEqual(rule["dag"]["inputs"], [64])
        # A subregister declaration does not justify an arbitrary wider view.
        narrow = tracked.replace("$w0", "$s0").replace("$x0", "$d0")
        left.write_text(narrow)
        right.write_text(left.read_text().replace("G_ADD", "G_SUB"))
        diag = self.diagnostic("gmir-native", "diff", left, right, "--diff-only", status=0)
        self.assertEqual(diag["reason"], "unbound input")

    def test_aarch64_preserved_return(self):
        left, right = self.root / "a.mir", self.root / "b.mir"
        text = single_output().replace("$w0 = COPY", "$s0 = COPY")
        left.write_text(text)
        right.write_text(text.replace("G_ADD", "G_SUB"))
        out = self.root / "out"
        run("gmir-native", "diff", left, right, "--diff-only", "--output", out)
        rule = json.loads((out / "binding-0.json").read_text())
        self.assertEqual(rule["exit"], "S0,W0")
        self.assertEqual(rule["dag"]["outputs"][-1], [["in", 0, 32]] * 2)
        for program in rule["programs"]:
            self.assertEqual(program["observations"], [[32, 1048577], [32, 1048576]])
        for returned in ("$w1", "$d0"):
            source = text.replace("implicit $w0", f"implicit {returned}")
            source = source.replace("tracksRegLiveness: true", "tracksRegLiveness: false")
            if returned == "$d0":
                source = source.replace("liveins: $w0", "liveins: $w0, $d0")
            left.write_text(source)
            right.write_text(source.replace("G_ADD", "G_SUB"))
            diag = self.diagnostic("gmir-native", "diff", left, right, "--diff-only", status=0)
            self.assertEqual(diag["reason"], "exit observation")

    def test_aarch64_output_contract(self):
        left, right = self.root / "a.mir", self.root / "b.mir"
        left.write_text(fixture(OLD))
        prefix = fixture(PAIRED).replace(", implicit $w1", "")
        right.write_text(prefix)
        diag = self.diagnostic("gmir-native", "diff", left, right, "--diff-only", status=0)
        self.assertEqual(diag["reason"], "incomplete coverage")

        # An X write clobbers the earlier W result even with no implicit X use.
        alias = prefix.replace("$w0 = COPY", "%7:_(i64) = G_ZEXT %6\n    $w0 = COPY")
        alias = alias.replace("$w1 = COPY %6(i32)", "$x0 = COPY %7")
        left.write_text(alias.replace("G_SUB", "G_ADD"))
        right.write_text(alias)
        diag = self.diagnostic("gmir-native", "diff", left, right, "--diff-only", status=0)
        self.assertEqual(diag["reason"], "overlapping output registers")

    def test_pointer_vector_facts(self):
        text = fixture("""%1:_(p0) = COPY $x2
%2:_(<2 x p0>) = G_BUILD_VECTOR %1, %1
%5:_(i32) = COPY %0
%6:_(i32) = COPY %0""").replace("liveins: $w0", "liveins: $w0, $x2")
        path = self.capture("vector", text)
        events = list(unpack(path))
        facts = next(e["side"]["facts"] for e in events if "side" in e)
        reg, = [r for r in facts["vregs"] if r["llt"] == "<2 x p0>"]
        info = reg["pointer"]
        self.assertEqual(info, {"addressSpace": 0, "width": 64, "layoutWidth": 64,
                                "indexWidth": 64, "integral": True, "lanes": 2})
        run("mir", "info", path)
        for key, value in (("lanes", 1), ("lanes", 3), ("addressSpace", 4)):
            reg["pointer"] = dict(info, **{key: value})
            reseal(path, events)
            run("mir", "info", path, ok=False)
        reg["pointer"] = info
        for entry in facts["vregs"]:
            if "pointer" in entry:
                del entry["pointer"]["indexWidth"]
        reseal(path, events)
        run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v11"
        reseal(path, events)
        run("mir", "info", path)
        del reg["pointer"]
        reseal(path, events)
        run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v10"
        reseal(path, events)
        run("mir", "info", path)

    def test_floating_immediate_formats(self):
        path = self.capture("floating", fixture("""%1:_(f16) = G_FCONSTANT half f0x3C00
%2:_(bf16) = G_FCONSTANT bfloat f0x3C00
%5:_(i32) = G_ZEXT %1
%6:_(i32) = G_ZEXT %2"""))
        events = list(unpack(path))
        facts = next(e["side"]["facts"] for e in events if "side" in e)
        half, bfloat = [mi["operands"][1] for mi in facts["mi"] if mi["mnemonic"] == "G_FCONSTANT"]
        self.assertEqual((half["bits"], bfloat["bits"]), ("3c00", "3c00"))
        self.assertEqual((half["fpFormat"], bfloat["fpFormat"]), ("half", "bfloat"))
        run("mir", "info", path)
        del half["fpFormat"]
        reseal(path, events)
        run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v13"
        reseal(path, events)
        run("mir", "info", path, ok=False)
        del bfloat["fpFormat"]
        reseal(path, events)
        run("mir", "info", path)

    def test_memory_types(self):
        text = fixture("""%1:_(p0) = COPY $x2
%2:_(<2 x i8>) = G_LOAD %1 :: (load (<2 x i8>))
%3:_(i16) = G_LOAD %1 :: (load (i16))
%5:_(i32) = G_ZEXT %3
%6:_(i32) = COPY %0""").replace("liveins: $w0", "liveins: $w0, $x2")
        path = self.capture("loads", text)
        events = list(unpack(path))
        facts = next(e["side"]["facts"] for e in events if "side" in e)
        self.assertEqual(facts["format"], "MachineSnapshot/v22")
        ptr, = [reg for reg in facts["vregs"] if reg["llt"] == "p0"]
        info = ptr["pointer"]
        self.assertEqual(info, {"addressSpace": 0, "width": 64, "layoutWidth": 64,
                                "indexWidth": 64, "integral": True})
        for key, value in (("addressSpace", 1), ("width", 0), ("layoutWidth", -1),
                           ("indexWidth", 0), ("indexWidth", 65), ("integral", 1), ("extra", False)):
            ptr["pointer"] = dict(info, **{key: value})
            reseal(path, events)
            run("mir", "info", path, ok=False)
        ptr["pointer"] = info
        facts["format"] = "MachineSnapshot/v9"
        reseal(path, events)
        run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v10"
        del ptr["pointer"]
        reseal(path, events)
        run("mir", "info", path, ok=False)
        for version in ("09", "0", "16", "10x"):
            facts["format"] = "MachineSnapshot/v" + version
            reseal(path, events)
            run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v9"
        reseal(path, events)
        run("mir", "info", path)
        self.assertIsNone(facts["amdgpu"])
        facts["format"] = "MachineSnapshot/v2"
        del facts["amdgpu"]
        reseal(path, events)
        run("mir", "info", path)
        memory = [m for mi in facts["mi"] for m in mi["memory"]]
        self.assertEqual([(m["bytes"], m["llt"]) for m in memory],
                         [("2", "<2 x i8>"), ("2", "i16")])
        for m in memory:
            del m["llt"]
        reseal(path, events)
        run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v1"
        reseal(path, events)
        run("mir", "info", path)

    def test_amdgpu_fp_mode(self):
        path = self.capture("fp-mode", """--- |
  target triple = "amdgpu11.00"
  define void @test() { ret void }
...
---
name: test
machineFunctionInfo:
  mode:
    ieee: false
    dx10-clamp: false
    fp32-input-denormals: false
    fp64-fp16-output-denormals: false
body: |
  bb.0:
    SI_RETURN
...
""")
        events = list(unpack(path))
        facts = next(e["side"]["facts"] for e in events if "side" in e)
        gpu = facts["amdgpu"]
        self.assertIs(gpu["ieee"], False)
        self.assertIs(gpu["dx10Clamp"], False)
        gpu["dx10Clamp"] = 0
        reseal(path, events)
        run("mir", "info", path, ok=False)
        del gpu["dx10Clamp"]
        reseal(path, events)
        run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v14"
        reseal(path, events)
        run("mir", "info", path)
        self.assertEqual([gpu["fp32Input"], gpu["fp32Output"],
                          gpu["fp64FP16Input"], gpu["fp64FP16Output"]],
                         ["preserve-sign", "ieee", "ieee", "preserve-sign"])
        for bad in ("", "flushed", 1):
            gpu["fp32Input"] = bad
            reseal(path, events)
            run("mir", "info", path, ok=False)
        for key in ("ieee", "fp32Input", "fp32Output", "fp64FP16Input", "fp64FP16Output"):
            del gpu[key]
        reseal(path, events)
        run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v12"
        reseal(path, events)
        run("mir", "info", path)

    def test_workitem_preload(self):
        path = self.capture("preload", """--- |
  target triple = "amdgpu6.00"
  define void @test() { ret void }
...
---
name: test
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $vgpr31
    %0:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.workitem.id.x)
    $vgpr1 = COPY %0(i32)
    SI_RETURN implicit $vgpr1
...
""")
        events = list(unpack(path))
        facts = next(e["side"]["facts"] for e in events if "side" in e)
        gpu = facts["amdgpu"]
        self.assertEqual(gpu["workitemX"], {"reg": "VGPR31", "max": 1023, "mask": 1023})
        self.assertIs(gpu.pop("wholeWave"), False)
        reseal(path, events)
        run("mir", "info", path, ok=False)
        self.assertIs(gpu.pop("initWholeWave"), False)
        facts["format"] = "MachineSnapshot/v4"
        reseal(path, events)
        run("mir", "info", path)
        del gpu["workitemX"]["mask"]
        reseal(path, events)
        run("mir", "info", path, ok=False)
        del gpu["workitemX"]
        reseal(path, events)
        run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v3"
        reseal(path, events)
        run("mir", "info", path)

    def test_intrinsic_identity(self):
        path = self.capture("intrinsic", fixture("""%5:_(i32) = G_INTRINSIC intrinsic(@llvm.bitreverse), %0(i32)
%6:_(i32) = COPY %0"""))
        events = list(unpack(path))
        facts = next(e["side"]["facts"] for e in events if "side" in e)
        arg = facts["mi"][1]["operands"][1]
        self.assertEqual(arg["intrinsic"], "llvm.bitreverse")
        self.assertGreater(arg["intrinsicID"], 0)
        del arg["intrinsic"]
        reseal(path, events)
        run("mir", "info", path, ok=False)

    def test_phi_backedge_constants(self):
        source = REAL / "known.run"
        report = self.root / "report"
        data = run("mir", "analyze", source)
        self.assertEqual(data, run("mir", "analyze", source, "--force-collisions"))
        report.write_bytes(data)
        run("mir-check", "check", source, report)
        rows = json.loads(data)["pairs"]
        self.assertEqual(len(rows), 2)
        self.assertEqual(rows[0]["fn"], "test_fminimum_phi_both_nnan")
        a = rows[0]["analysis"]
        self.assertFalse(a["gaps"])
        self.assertEqual(a["old"]["cfg"]["loops"], 1)
        self.assertEqual(a["old"]["cfg"]["phiReads"], 4)
        for phi, producer in ((4, 9), (5, 10)):
            self.assertIn([phi, phi], a["context"])
            for side in ("old", "new"):
                self.assertIn([phi, 3, producer, 0, ""], a[side]["dependencies"])
        self.assertEqual(a["regions"], [{"old": [12], "new": [12, 13], "ports": [0]}])

    def test_phi_legalization(self):
        source = REAL / "legal-phi.run"
        report = self.root / "report"
        data = run("mir", "analyze", source)
        self.assertEqual(data, run("mir", "analyze", source, "--force-collisions"))
        report.write_bytes(data)
        run("mir-check", "check", source, report)
        rows = {p["fn"]: p["analysis"] for p in json.loads(data)["pairs"]}
        self.assertEqual(len(rows), 16)
        for fn, a in rows.items():
            self.assertFalse(a["gaps"], fn)
            for side in ("old", "new"):
                for gap in a[side]["gaps"]:
                    kind = {"opaque": "choice", "effect": "effect-state-and-order"}[gap["kind"]]
                    self.assertIn([side, gap["node"], kind], a["obligations"], fn)
        self.assertEqual(rows["legalize_phi"]["old"]["owner"][13], "unused")
        loop = rows["legalize_phi_loop"]
        self.assertEqual(loop["regions"], [{"old": [3, 4, 5, 6, 8],
                                            "new": [2, 3, 5, 7, 8, 9, 12], "ports": [0, 1]}])
        self.assertEqual([p["consumers"] for p in loop["ports"]], [[7, 10], [9, 13]])
        self.assertIn({"class": "branch-guard", "port": 0, "old": ["i1", None, None],
                       "new": ["i32", None, None]}, loop["obligations"])
        self.assertIn(["new", 3, "choice"], loop["obligations"])
        self.assertIn({"class": "phi-transfer", "side": "new", "mi": 2, "bb": 1,
                       "incoming": [[0, 1, 1, 0], [1, 3, 9, 0]]}, loop["obligations"])
        cycle = rows["legalize_phi_cycle"]
        for side in ("old", "new"):
            self.assertIn({"class": "phi-transfer", "side": side, "mi": 2, "bb": 1,
                           "incoming": [[0, 1, 1, 0], [1, 3, 2, 0]]}, cycle["obligations"])
        split = rows["v4s64"]["obligations"]
        for side, loads in (("old", [3, 6]), ("new", [2, 5, 11, 14])):
            for load in loads:
                self.assertIn([side, load, "effect-state-and-order"], split)
        self.assertIn(["old", 2, "choice"], split)
        self.assertIn(["new", 6, "choice"], split)

        for change in ("width", "edge", "producer", "choice"):
            doc = json.loads(data)
            obligations = next(p["analysis"]["obligations"] for p in doc["pairs"]
                               if p["fn"] == "legalize_phi_loop")
            if change == "width":
                obligations[0]["new"][0] = "i1"
            elif change == "choice":
                obligations.remove(["new", 3, "choice"])
            else:
                transfer = next(o for o in obligations if isinstance(o, dict)
                                and o["class"] == "phi-transfer" and o["side"] == "new")
                transfer["incoming"][1][0 if change == "edge" else 2] = 0
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
            failure = self.diagnostic("mir-check", "check", source, report)
            self.assertEqual(failure["reason"], "region or coverage mismatch")

    def test_guard_destination(self):
        left = (ROOT / "tests/gmir/fixtures/24.0.0git/diamond/before.mir").read_text()
        right = left.replace("%5:_(i1)", "%5:_(i32)").replace("G_BRCOND %5(i1)", "G_BRCOND %5(i32)")
        a = self.compare(left, right)
        self.assertIn([6, 6], a["context"])
        self.assertEqual(a["ports"][0]["consumers"], [6, 6])
        swapped = right.replace("%5(i32), %bb.2\n    G_BR %bb.1", "%5(i32), %bb.1\n    G_BR %bb.2")
        self.root = self.root / "swapped"
        self.root.mkdir()
        b = self.compare(left, swapped)
        self.assertNotIn([6, 6], b["context"])
        self.assertIn(["new", 6, "unresolved"], b["gaps"])

    def test_swapped_guard_same_value(self):
        left = (ROOT / "tests/gmir/fixtures/24.0.0git/diamond/before.mir").read_text()
        right = left.replace("%5(i1), %bb.2\n    G_BR %bb.1", "%5(i1), %bb.1\n    G_BR %bb.2")
        a = self.compare(left, right)
        self.assertIn([5, 5], a["context"])
        self.assertEqual(a["ports"], [{"old": [5, 0], "new": [5, 0], "consumers": [6, 6],
                                       "operand": 0, "location": ""}])
        self.assertEqual(a["obligations"][0]["relation"], "complement")
        path = self.root / "report"
        doc = json.loads(path.read_bytes())
        doc["pairs"][0]["analysis"]["context"].remove([7, 7])
        path.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
        failure = self.diagnostic("mir-check", "check-compare", self.root / "before",
                                  self.root / "after", path)
        self.assertEqual(failure["reason"], "incomplete branch reversal")

    def test_propagate_extensions(self):
        source = REAL / "prop.run"
        report = self.root / "report"
        data = run("mir", "analyze", source)
        self.assertEqual(data, run("mir", "analyze", source, "--force-collisions"))
        report.write_bytes(data)
        run("mir-check", "check", source, report)
        rows = json.loads(data)["pairs"]
        self.assertEqual(len(rows), 9)
        debug = 0
        for row in rows:
            a = row["analysis"]
            self.assertFalse(a["gaps"], row["fn"])
            self.assertIn({"class": "branch-guard", "port": 0, "old": ["i1", None, None],
                           "new": ["i1", None, None], "relation": "complement",
                           "oldTargets": [1, 2], "newTargets": [2, 1]}, a["obligations"])
            for side in ("old", "new"):
                markers = [i for i, _, _, op in a[side]["events"] if op == "DBG_VALUE"]
                self.assertEqual(markers, [i for i, owner in enumerate(a[side]["owner"])
                                           if owner == "debug"])
                debug += len(markers)
        self.assertEqual(debug, 200)
        self.assertEqual(rows[0]["analysis"]["ports"][0]["consumers"], [10, 8])
        for change in ("relation", "newTargets", "debug"):
            doc = json.loads(data)
            a = doc["pairs"][0]["analysis"]
            if change == "debug":
                a["old"]["owner"][1] = "unused"
            else:
                del a["obligations"][0][change]
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
            failure = self.diagnostic("mir-check", "check", source, report)
            self.assertEqual(failure["reason"], "region or coverage mismatch")

    def test_debug_effects(self):
        frames = list(unpack(REAL / "prop.run"))
        facts = next(f["side"]["facts"] for f in frames if "side" in f)
        facts["mi"][1]["sideEffects"] = True
        facts["mi"][3]["operands"][1].update({"def": True, "defOrdinal": 0})
        path = self.root / "changed.run"
        reseal(path, frames)
        data = run("mir", "analyze", path)
        a = json.loads(data)["pairs"][0]["analysis"]
        self.assertIn(["old", 1, "unpaired-event"], a["gaps"])
        self.assertIn(["old", 1, "effect-state-and-order"], a["obligations"])
        self.assertIn(["old", 3, "unresolved"], a["gaps"])
        self.assertEqual(a["old"]["owner"][5], "debug")

    def test_selected_branches(self):
        report = self.root / "report"
        for name, count in (("inst", 8), ("select", 2)):
            source = REAL / (name + ".run")
            data = run("mir", "analyze", source)
            self.assertEqual(data, run("mir", "analyze", source, "--force-collisions"))
            report.write_bytes(data)
            run("mir-check", "check", source, report)
            rows = json.loads(data)["pairs"]
            self.assertEqual(len(rows), count)
            for row in rows:
                a = row["analysis"]
                port = a["ports"][0]
                route = a["obligations"][0]
                self.assertEqual(route["class"], "branch-route")
                self.assertEqual(route["old"][1], "G_BRCOND")
                self.assertEqual(port["consumers"], [route["old"][0], route["new"][0]])
                code, args = route["new"][1:]
                target = next(arg["block"] for arg in args if "block" in arg)
                self.assertEqual(target, route["old"][2][1]["block"])
                guard, = [o for o in a["obligations"] if o["class"] == "branch-guard"]
                self.assertEqual((guard["port"], guard["relation"]), (0, "same-destination"))
                if code == "TBNZW":
                    self.assertEqual(args[1]["imm"], "0")
                    self.assertEqual(guard["new"], [None, "GPR32", None])
                    self.assertEqual(port["newLocation"], "")
                    continue
                if name == "inst":
                    self.assertEqual(code, "S_CBRANCH_SCC1")
                    register, operand, result = "SCC", 1, [6, 0]
                else:
                    self.assertEqual((code, args[0]["imm"]), ("Bcc", "8"))
                    register, operand, result = "NZCV", 2, [1, 1]
                self.assertIn("physical-state", a["gaps"])
                self.assertEqual(guard["new"], register)
                self.assertTrue(args[operand]["implicit"])
                self.assertEqual(port["new"], result)
                self.assertEqual((port["newLocation"], port["newOperand"]), (register, operand))
        for field in ("newLocation", "newOperand", "new", "condition"):
            doc = json.loads(data)
            a = doc["pairs"][0]["analysis"]
            if field == "condition":
                a["obligations"][0]["new"][2][0]["imm"] = "9"
            else:
                a["ports"][0][field] = {"newLocation": "", "newOperand": 0, "new": [1, 0]}[field]
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
            failure = self.diagnostic("mir-check", "check", source, report)
            self.assertEqual(failure["reason"], "region or coverage mismatch")

    def test_unresolved_selected_branch(self):
        for change in ("destination", "effect", "missing"):
            frames = list(unpack(REAL / "select.run"))
            mi = [f["side"]["facts"]["mi"] for f in frames if "side" in f][1]
            if change == "destination":
                mi[2]["operands"][1]["block"] = 2
            elif change == "effect":
                mi[2]["sideEffects"] = True
            else:
                mi[1]["operands"][4]["units"] = []
            source = self.root / change
            reseal(source, frames)
            a = json.loads(run("mir", "analyze", source))["pairs"][0]["analysis"]
            self.assertNotIn([5, 2], a["context"])
            self.assertEqual(a["new"]["owner"][2], "gap")

    def test_phi_edge_order(self):
        left = (ROOT / "tests/gmir/fixtures/24.0.0git/diamond/before.mir").read_text()
        incoming = "%8(i32), %bb.1, %9(i32), %bb.2"
        right = left.replace(incoming, "%9(i32), %bb.2, %8(i32), %bb.1")
        a = self.compare(left, right)
        self.assertFalse(a["gaps"] or a["ports"] or a["regions"])
        for branch in (11, 13):
            self.assertIn([branch, branch], a["context"])
        self.assertIn([14, 3, 10, 0, ""], a["new"]["dependencies"])
        self.assertIn([14, 1, 12, 0, ""], a["new"]["dependencies"])
        report = self.root / "report"
        self.assertTrue(json.loads(report.read_bytes())["pairs"][0]["diff"]["edits"])

    def test_phi_changed_input(self):
        left = (ROOT / "tests/gmir/fixtures/24.0.0git/diamond/before.mir").read_text()
        right = left.replace("%8(i32), %bb.1, %9(i32), %bb.2", "%9(i32), %bb.2, %8(i32), %bb.1")
        report = self.root / "report"
        changed = right.replace("G_ADD %7, %0", "G_SUB %7, %0")
        a = self.compare(left, changed)
        self.assertFalse(a["gaps"])
        self.assertEqual(a["regions"], [{"old": [10], "new": [10], "ports": [0]}])
        port, = a["ports"]
        self.assertEqual(port["consumers"], [14, 14])
        self.assertEqual((port["predecessor"], port["operand"], port["newOperand"]), (1, 1, 3))
        original = report.read_bytes()
        for key, value in (("predecessor", 2), ("newOperand", 1), ("operand", 3)):
            doc = json.loads(original)
            doc["pairs"][0]["analysis"]["ports"][0][key] = value
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
            failure = self.diagnostic("mir-check", "check-compare", self.root / "before",
                                      self.root / "after", report)
            self.assertEqual(failure["reason"], "region or coverage mismatch")

    def test_phi_values_follow_edges(self):
        text = (ROOT / "tests/gmir/fixtures/24.0.0git/diamond/before.mir").read_text()
        left = text.replace("%8(i32), %bb.1, %9(i32), %bb.2", "%0(i32), %bb.1, %1(i32), %bb.2")
        right = left.replace("%0(i32), %bb.1, %1(i32), %bb.2", "%0(i32), %bb.2, %1(i32), %bb.1")
        a = self.compare(left, right)
        self.assertEqual([(p["predecessor"], p["old"], p["new"]) for p in a["ports"]],
                         [(1, [0, 0], [1, 0]), (2, [1, 0], [0, 0])])
        frames = list(unpack(self.root / "after"))
        facts = next(e["side"]["facts"] for e in frames if "side" in e)
        facts["mi"][14]["operands"][2]["block"] = 1
        reseal(self.root / "after", frames)
        report = self.root / "report"
        report.write_bytes(run("mir", "compare", self.root / "before", self.root / "after"))
        run("mir-check", "check-compare", self.root / "before", self.root / "after", report)
        a = json.loads(report.read_bytes())["pairs"][0]["analysis"]
        self.assertIn(["new", 14, "unresolved"], a["gaps"])
        self.assertNotIn([14, 14], a["context"])

    def test_memory_observations(self):
        report = self.root / "report"
        for name, fn in (("P2444", "load_constant_v3i32_align4"), ("P2491", "v2i8_arg")):
            source = REAL / (name + ".run")
            original = run("mir", "analyze", source)
            report.write_bytes(original)
            run("mir-check", "check", source, report)
            doc = json.loads(original)
            a = next(p["analysis"] for p in doc["pairs"] if p["fn"] == fn)
            self.assertFalse(a["gaps"])
            objects = [o for o in a["obligations"] if isinstance(o, dict)]
            if name == "P2444":
                access, exit_regs = objects
                self.assertEqual(access["class"], "memory-access")
                pointer = {"addressSpace": 4, "integral": True, "width": 64,
                           "layoutWidth": 64, "indexWidth": 64}
                self.assertEqual(access["old"]["address"], ["p4", None, None, pointer])
                self.assertEqual(access["new"]["address"], ["p4", None, "SGPR", pointer])
                self.assertEqual(exit_regs["class"], "exit-registers")
                for side in ("old", "new"):
                    self.assertEqual(exit_regs[side], [2, [[1, access[side]["value"]]]])
                    self.assertIn([side, 1, "effect-state-and-order"], a["obligations"])
                port, = a["ports"]
                self.assertEqual((port["consumers"], port["operand"]), ([1, 1], 1))
                exit_regs["new"][1].clear()
            else:
                pointer, load, store = objects
                self.assertEqual(pointer["new"]["memory"]["object"]["kind"], "pseudo")
                self.assertEqual(store["old"]["memory"]["object"]["kind"], "ir")
                for access, opcode in ((load, "G_LOAD"), (store, "G_STORE")):
                    self.assertEqual(access["old"]["opcode"], opcode)
                    self.assertEqual(access["old"]["value"][0], "<2 x i8>")
                    self.assertEqual(access["new"]["value"][0], "i32")
                    self.assertEqual(access["new"]["memory"]["llt"], "i16")
                    self.assertEqual(access["new"]["memory"]["bytes"], "2")
                load["new"]["memory"]["object"]["local"] += 1
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            run("mir-check", "check", source, report, ok=False)

    def test_partitioned_memory(self):
        report = self.root / "report"
        for name in ("P2444", "P2491"):
            source = REAL / (name + ".run")
            raw = run("mir", "analyze", source)
            report.write_bytes(raw)
            run("mir-check", "check", source, report)
            doc = json.loads(raw)
            cases = {p["fn"]: p["analysis"] for p in doc["pairs"]}
            if name == "P2444":
                self.assertEqual(len(doc["pairs"]), 80)
                self.assertTrue(all(not p["analysis"]["gaps"] for p in doc["pairs"]))
                a = cases["load_global_v16i32_non_uniform"]
                group, = a["ports"]
                self.assertEqual(group["kind"], "memory-group")
                self.assertEqual(group["old"][0]["memory"]["bytes"], "64")
                self.assertEqual([m["memory"]["offset"] for m in group["new"]],
                                 ["0", "16", "32", "48"])
                self.assertEqual(a["regions"], [
                    {"old": [1], "new": [1, 3, 4, 6, 7, 9, 10], "ports": [0]}])
                group["new"].reverse()
            else:
                a = cases["v3i16_arg"]
                self.assertFalse(a["gaps"])
                load, store = a["ports"]
                self.assertEqual(a["regions"], [
                    {"old": [6, 7], "new": [6, 8, 9, 11, 12, 13, 14, 15, 16, 17],
                     "ports": [0, 1]}])
                for port, opcode in ((load, "G_LOAD"), (store, "G_STORE")):
                    self.assertEqual(port["kind"], "memory-group")
                    self.assertEqual([m["opcode"] for m in port["new"]], [opcode] * 3)
                    for side in ("old", "new"):
                        for m in port[side]:
                            self.assertIn([side, m["mi"], "effect-state-and-order"],
                                          a["obligations"])
                for user, producer in ((13, 6), (15, 9), (17, 12)):
                    self.assertIn([user, 0, producer, 0, ""], a["new"]["dependencies"])
                store["new"].pop()
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            self.assertEqual(self.diagnostic("mir-check", "check", source, report)["reason"],
                             "region or coverage mismatch")

    def test_changed_load_range(self):
        source = REAL / "P2491.run"
        report = self.root / "report"
        raw = run("mir", "analyze", source)
        self.assertEqual(raw, run("mir", "analyze", source, "--force-collisions"))
        report.write_bytes(raw)
        run("mir-check", "check", source, report)
        doc = json.loads(raw)
        cases = {p["fn"]: p["analysis"] for p in doc["pairs"]}
        for name, port, old, new, pair in (
                ("v3i8_arg", 0, ["p4", "3"], ["p4", "4"], [6, 6]),
                ("byref_constant_32bit_i32_arg", 1, ["p6", "4"], ["p4", "4"], [7, 12])):
            a = cases[name]
            self.assertFalse(a["gaps"])
            self.assertNotIn(pair, a["context"])
            self.assertEqual(a["regions"][0]["ports"], [0, 1])
            group = a["ports"][port]
            self.assertEqual(group["kind"], "memory-group")
            for side, index in zip(("old", "new"), pair):
                access, = group[side]
                self.assertEqual(access["mi"], index)
                self.assertEqual(access["opcode"], "G_LOAD")
                self.assertEqual(a[side]["owner"][index], "region")
                self.assertIn([side, index, "effect-state-and-order"], a["obligations"])
            if name == "v3i8_arg":
                store = a["ports"][1]
                self.assertEqual([m["memory"]["bytes"] for m in store["new"]], ["2", "1"])
            else:
                self.assertEqual(group["new"][0]["memory"]["addressSpace"], 6)
                self.assertEqual(a["ports"][0]["consumers"], [8, 13])
            demand = {"class": "load-range", "port": port, "old": old, "new": new}
            a["obligations"].remove(demand)
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            self.assertEqual(self.diagnostic("mir-check", "check", source, report)["reason"],
                             "region or coverage mismatch")
            a["obligations"].append(demand)

    def test_constant_load_legalization(self):
        source = REAL / "loads.run"
        report = self.root / "report"
        data = run("mir", "analyze", source)
        self.assertEqual(data, run("mir", "analyze", source, "--force-collisions"))
        report.write_bytes(data)
        run("mir-check", "check", source, report)
        doc = json.loads(data)
        rows = {p["fn"]: p["analysis"] for p in doc["pairs"]}
        self.assertEqual(len(rows), 114)
        self.assertFalse([name for name, a in rows.items() if a["gaps"]])
        wide = rows["test_load_constant_s160_align4"]
        self.assertEqual(wide["ports"][0]["consumers"], [2, 8])
        self.assertEqual(wide["regions"], [{"old": [1], "new": [1, 3, 4, 5, 6, 7], "ports": [0, 1]}])
        for side, i in (("old", 2), ("new", 8)):
            self.assertIn([i, 0, i, "S_NOP"], wide[side]["events"])
            self.assertIn([side, i, "effect-state-and-order"], wide["obligations"])

        for align, last in ((1, 35), (4, 25)):
            a = rows[f"test_load_constant_v3s8_align{align}"]
            write, group = a["ports"]
            self.assertEqual(write["consumers"], [4, last])
            self.assertEqual(a["regions"][0]["ports"], [0, 1])
            self.assertIn(["old", 3, "choice"], a["obligations"])
            self.assertIn(["new", 16 if align == 1 else 6, "choice"], a["obligations"])
            self.assertEqual(group["kind"], "memory-group")
            if align == 1:
                self.assertEqual([(m["opcode"], m["memory"]["offset"]) for m in group["new"]],
                                 [("G_ZEXTLOAD", "0"), ("G_ZEXTLOAD", "1"), ("G_LOAD", "2")])
            else:
                self.assertIn({"class": "load-range", "port": 1, "old": ["p4", "3"],
                               "new": ["p4", "4"]}, a["obligations"])

        vector = rows["test_load_constant_v8s8_align8"]
        physical, = [o for o in vector["obligations"]
                     if isinstance(o, dict) and o["class"] == "physical-write"]
        self.assertEqual(physical["register"], "VGPR0_VGPR1")
        self.assertEqual(len(physical["units"]), 4)
        self.assertEqual((physical["old"][0], physical["new"][0]), ("<2 x s32>", "<2 x i32>"))
        self.assertEqual(vector["ports"][physical["port"]]["consumers"], [3, 2])
        physical["units"].pop()
        report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
        self.assertEqual(self.diagnostic("mir-check", "check", source, report)["reason"],
                         "region or coverage mismatch")

    def test_typed_writeback(self):
        def source(ty, dst="$w1", extra=""):
            return fixture(f"""%1:_(p0) = COPY $x2
%5:_({ty}) = G_LOAD %1 :: (load (i32))
%6:_(i32) = COPY %0""").replace("liveins: $w0", "liveins: $w0, $x2").split(
                "    $w0 = COPY")[0] + f"    {dst} = COPY %5({ty})\n{extra}...\n"

        a = self.compare(source("i32"), source("s32"))
        self.assertFalse(a["gaps"])
        self.assertIn([2, 2], a["context"])
        port, = a["ports"]
        self.assertEqual((port["old"], port["new"], port["consumers"]), ([2, 0], [2, 0], [4, 4]))
        write, = [o for o in a["obligations"] if isinstance(o, dict) and o["class"] == "physical-write"]
        self.assertEqual((write["register"], write["old"][0], write["new"][0]), ("W1", "i32", "s32"))
        for i, changed in enumerate((source("s32", "$w2"), source("s32", extra="    $x1 = COPY %1(p0)\n"))):
            a = self.compare(source("i32"), changed, suffix=str(i))
            self.assertIn(["old", 4, "unresolved"], a["gaps"])
            self.assertNotIn([4, 4], a["context"])
            path = self.root / "report"
            doc = json.loads(path.read_bytes())
            doc["pairs"][0]["analysis"]["context"].append([4, 4])
            path.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            error = self.diagnostic("mir-check", "check-compare", self.root / f"before{i}",
                                    self.root / f"after{i}", path)
            self.assertEqual(error["reason"], "context shape")

    def test_inline_asm(self):
        source = REAL / "P2483.run"
        data = run("mir", "analyze", source)
        self.assertEqual(data, run("mir", "analyze", source, "--force-collisions"))
        doc = json.loads(data)
        pairs = {p["fn"]: p["analysis"] for p in doc["pairs"]}
        self.assertEqual(len(pairs), 32)
        self.assertFalse({k: v["gaps"] for k, v in pairs.items() if v["gaps"]})

        def assembly(name):
            a = pairs[name]
            self.assertFalse(a["gaps"])
            event, = [o for o in a["obligations"] if isinstance(o, dict)
                      and o["class"] == "inline-assembly"]
            for side in ("old", "new"):
                self.assertIn([side, event[side][0], "effect-state-and-order"], a["obligations"])
            return event["old"][1]

        self.assertEqual(bytes.fromhex(assembly("test_boolean_imm_ext")[0]["symbolHex"]),
                         b"#TEST 42 + ${0:c} - .\n\t")
        self.assertEqual(assembly("test_immediate_constraint_sym")[3]["globalHex"], b"var".hex())
        self.assertEqual(assembly("test_simple_register_clobber")[3]["phys"], "X10")
        self.assertEqual(assembly("test_multiple_registers_output")[5]["defOrdinal"], 1)
        name = "test_anyext_input_with_matching_constraint"
        ops = assembly(name)
        self.assertEqual((ops[3]["tiedTo"], ops[5]["tiedTo"]), (5, 3))
        self.assertEqual([p["consumers"] for p in pairs[name]["ports"]], [[2, 1], [7, 4]])
        report = self.root / "report"
        ops[3]["tiedTo"] = 4
        report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
        run("mir-check", "check", source, report, ok=False)

    def test_call_frame(self):
        source = REAL / "P2483.run"
        name = "test_multiple_register_outputs_same"
        doc = json.loads(run("mir", "analyze", source))
        a = next(p["analysis"] for p in doc["pairs"] if p["fn"] == name)
        frame, = [o for o in a["obligations"] if isinstance(o, dict) and o["class"] == "call-frame"]
        self.assertEqual((frame["side"], frame["setup"], frame["call"], frame["destroy"]),
                         ("new", 3, 6, 7))
        self.assertEqual(bytes.fromhex(frame["operands"][0]["symbolHex"]), b"__addsf3")
        self.assertTrue(frame["operands"][1]["preserved"])
        self.assertEqual(a["regions"][0]["new"], list(range(9)))
        for i in (3, 6, 7):
            self.assertIn(["new", i, "effect-state-and-order"], a["obligations"])
            self.assertIn({"kind": "effect", "node": i}, a["new"]["gaps"])

        report = self.root / "report"
        for key, changed in (("destroy", 6), ("setup", 4), ("operands", [])):
            original = frame[key]
            frame[key] = changed
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            run("mir-check", "check", source, report, ok=False)
            frame[key] = original
        a["regions"][0]["new"].remove(7)
        report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
        run("mir-check", "check", source, report, ok=False)

        frames = list(unpack(source))
        facts = next(e["side"]["facts"] for e in frames if e.get("fn") == name
                     and "side" in e and len(e["side"]["facts"]["mi"]) == 11)
        path = self.root / "bad-frame"
        setup, destroy = facts["callFrameSetup"], facts["callFrameDestroy"]
        facts["callFrameDestroy"] = setup
        reseal(path, frames)
        run("mir", "info", path, ok=False)
        facts["callFrameSetup"], facts["callFrameDestroy"] = destroy, setup
        reseal(path, frames)
        rows = json.loads(run("mir", "analyze", path))["pairs"]
        a = next(p["analysis"] for p in rows if p["fn"] == name)
        for i in (3, 7):
            self.assertIn(["new", i, "unpaired-event"], a["gaps"])

    def test_call_frame_tail(self):
        source = REAL / "libcall.run"
        data = run("mir", "analyze", source)
        report = self.root / "report"
        report.write_bytes(data)
        run("mir-check", "check", source, report)
        pairs = {p["fn"]: p["analysis"] for p in json.loads(data)["pairs"]}
        self.assertEqual(len(pairs), 4)
        normal = pairs["fadd_disable_tail_calls"]
        self.assertFalse(normal["gaps"])
        frame, = [o for o in normal["obligations"] if isinstance(o, dict) and o["class"] == "call-frame"]
        self.assertEqual(bytes.fromhex(frame["operands"][0]["symbolHex"]), b"__addtf3")
        self.assertEqual(normal["regions"][0]["new"], [2, 3, 4, 5, 6, 7])
        # A void call has no result to pull its effects into the region.
        copy = pairs["memcpy_disable_tail_calls"]
        self.assertIn(["old", 3, "unpaired-event"], copy["gaps"])
        for i in (3, 7, 8):
            self.assertIn(["new", i, "unpaired-event"], copy["gaps"])
            self.assertIn(["new", i, "effect-state-and-order"], copy["obligations"])
        for name in ("fadd_tail", "memcpy_tail"):
            self.assertTrue(any(g[-1] == "unpaired-event" for g in pairs[name]["gaps"]))
            self.assertFalse(any(o["class"] == "call-frame" for o in pairs[name]["obligations"]
                                 if isinstance(o, dict)))

    def test_inline_asm_identity(self):
        text = """--- |
  target triple = "riscv32"
  @a = external global i32
  @b = external global i32
  define void @test() { ret void }
...
---
name: test
body: |
  bb.0:
    INLINEASM &"first", sideeffect mayload attdialect, imm, @a
    INLINEASM &"second", sideeffect attdialect
    PseudoRET
...
"""
        self.assertFalse(self.compare(text, text)["gaps"])
        for i, changed in enumerate((text.replace("first", "other"), text.replace(", @a", ", @b"),
                                     text.replace(", @a", ", @a + 4"),
                                     text.replace("first", "second").replace("second\", sideeffect att", "first\", sideeffect att"))):
            a = self.compare(text, changed, suffix=str(i))
            self.assertIn(["old", 0, "unpaired-event"], a["gaps"])
            self.assertNotIn([1, 1], a["context"])

        path = self.root / "legacy"
        frames = list(unpack(self.root / "before"))
        facts = next(e["side"]["facts"] for e in frames if "side" in e)
        template = facts["mi"][0]["operands"][0]
        template["symbolHex"] = "xyz"
        reseal(path, frames)
        run("mir", "info", path, ok=False)
        facts["format"] = "MachineSnapshot/v7"
        for mi in facts["mi"]:
            for op in mi["operands"]:
                if "symbolHex" in op or "globalHex" in op:
                    for key in ("symbolHex", "globalHex", "addressSpace", "offset"):
                        op.pop(key, None)
                    op["detail"] = "see-mir"
        reseal(path, frames)
        a = json.loads(run("mir", "compare", path, path))["pairs"][0]["analysis"]
        self.assertIn(["old", 0, "unpaired-event"], a["gaps"])

    def test_implicit_consumer(self):
        old = """--- |
  target triple = "amdgpu8.03"
  define void @test() { ret void }
...
---
name: test
body: |
  bb.0:
    %0:_(i32) = G_CONSTANT i32 2
    %1:_(i32) = G_ADD %0, %0
    S_NOP 0, implicit %1(i32)
...
"""
        new = old.replace("G_ADD", "G_SUB")
        a = self.compare(old, new)
        self.assertEqual(a["ports"][0]["consumers"], [2, 2])
        self.assertIn(["new", 2, "effect-state-and-order"], a["obligations"])
        for i, change in enumerate(("S_NOP 1, implicit %1(i32)", "S_NOP 0, implicit %1(i32), implicit %0(i32)",
                                    "S_NOP 0, implicit %1(i32), implicit-def $scc")):
            a = self.compare(old, new.replace("S_NOP 0, implicit %1(i32)", change), suffix=str(i))
            self.assertIn(["new", 2, "unpaired-event"], a["gaps"])
            self.assertNotIn([2, 2], a["context"])

    def test_load_range_controls(self):
        def read(mmo):
            return fixture(f"""%1:_(p0) = COPY $x2
%5:_(i32) = G_LOAD %1 :: ({mmo})
%6:_(i32) = COPY %0""").replace("liveins: $w0", "liveins: $w0, $x2")

        wide = read("load (i32), align 4")
        narrow = read("load (i16), align 4")
        for left, right, sizes in ((wide, narrow, ["4", "2"]), (narrow, wide, ["2", "4"])):
            a = self.compare(left, right, suffix=sizes[0])
            self.assertNotIn([2, 2], a["context"])
            self.assertIn({"class": "load-range", "port": 1, "old": ["p0", sizes[0]],
                           "new": ["p0", sizes[1]]}, a["obligations"])
        for i, mmo in enumerate(("volatile load (i16), align 4", "load acquire (i16), align 4",
                                 "load (i16), align 2", "load (i16) from unknown-address + 4, align 4")):
            with self.subTest(mmo=mmo):
                a = self.compare(wide, read(mmo), suffix=f"changed{i}")
                self.assertFalse(any(p.get("kind") == "memory-group" for p in a["ports"]))
                self.assertIn(["new", 2, "effect-state-and-order"], a["obligations"])

    def test_split_addresses(self):
        def loads(body):
            return fixture(f"""%1:_(p0) = COPY $x2
%2:_(p0) = COPY $x3
{body}
%5:_(i32) = COPY %0
%6:_(i32) = COPY %0""").replace("liveins: $w0", "liveins: $w0, $x2, $x3")

        wide = loads("%3:_(i64) = G_LOAD %1 :: (load (i64), align 8)")
        pieces = loads("""%3:_(i32) = G_LOAD %1 :: (load (i32), align 8)
%7:_(i64) = G_CONSTANT i64 4
%8:_(p0) = G_PTR_ADD %1, %7
%4:_(i32) = G_LOAD %8 :: (load (i32) from unknown-address + 4, align 4)""")
        a = self.compare(wide, pieces)
        self.assertFalse(a["gaps"])
        group, = a["ports"]
        self.assertEqual(group["kind"], "memory-group")
        left, right, report = (self.root / name for name in ("before", "after", "report"))
        data = run("mir", "compare", right, left)
        report.write_bytes(data)
        run("mir-check", "check-compare", right, left, report)
        reverse, = json.loads(data)["pairs"][0]["analysis"]["ports"]
        self.assertEqual((reverse["new"], reverse["old"]), (group["old"], group["new"]))
        for i, (before, after) in enumerate((
                ("i64 4", "i64 5"), ("G_PTR_ADD %1", "G_PTR_ADD %2"),
                ("+ 4", "+ 8"), ("align 4", "align 1"), ("load (i32) from", "volatile load (i32) from"),
                ("load (i32) from", "load acquire (i32) from"),
                ("%4:_(i32)", "G_STORE %0, %1 :: (store (i32))\n    %4:_(i32)"))):
            with self.subTest(after=after):
                other = self.capture(f"other{i}", pieces.replace(before, after))
                data = run("mir", "compare", left, other)
                report.write_bytes(data)
                run("mir-check", "check-compare", left, other, report)
                a = json.loads(data)["pairs"][0]["analysis"]
                self.assertIn(["old", 3, "unpaired-event"], a["gaps"])
                self.assertNotIn(group, a["ports"])
        exhausted = json.loads(run("mir", "compare", left, right, "--budget=0"))
        self.assertEqual(exhausted["pairs"][0]["analysis"]["ports"], [])

    def test_load_observations(self):
        def load(ptr, mmo="load (i32)"):
            return fixture(f"""%1:_(p0) = COPY $x2
%2:_(p0) = COPY $x3
%5:_(i32) = G_LOAD %{ptr} :: ({mmo})
%6:_(i32) = COPY %0""").replace("liveins: $w0", "liveins: $w0, $x2, $x3")

        a = self.compare(load(1), load(2))
        port, = a["ports"]
        self.assertEqual((port["consumers"], port["operand"]), ([3, 3], 1))
        self.assertEqual((port["old"], port["new"]), ([1, 0], [2, 0]))
        left, report = self.root / "before", self.root / "report"
        for i, mmo in enumerate(("load (i16)", "load (i32), align 1", "volatile load (i32)",
                                 "load acquire (i32)")):
            with self.subTest(mmo=mmo):
                right = self.capture(f"changed{i}", load(1, mmo))
                report.write_bytes(run("mir", "compare", left, right))
                run("mir-check", "check-compare", left, right, report)
                doc = json.loads(report.read_bytes())
                a = doc["pairs"][0]["analysis"]
                self.assertIn(["new", 3, "effect-state-and-order"], a["obligations"])
                self.assertNotIn([3, 3], a["context"])
                a["context"].append([3, 3])
                report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
                error = self.diagnostic("mir-check", "check-compare", left, right, report)
                self.assertEqual(error["reason"], "context shape")

    def test_store_observations(self):
        for name, functions, stores in (("shifts", ("combine_ashr2", "combine_shl"), [6, 4]),
                                        ("regbank-and", ("replaceRegWith_requires_copy",), [5, 5])):
            source = REAL / (name + ".run")
            report = self.root / "report"
            report.write_bytes(run("mir", "analyze", source))
            run("mir-check", "check", source, report)
            doc = json.loads(report.read_bytes())
            rows = {p["fn"]: p["analysis"] for p in doc["pairs"]}
            for fn in functions:
                a = rows[fn]
                self.assertFalse(a["gaps"])
                self.assertIn(stores, a["context"])
                self.assertEqual(len(a["regions"]), 1)
                port, = a["ports"]
                self.assertEqual((port["consumers"], port["operand"]), (stores, 0))
                for side, store in zip(("old", "new"), stores):
                    self.assertIn([side, store, "effect-state-and-order"], a["obligations"])
                    self.assertIn([store, 0, store, "G_STORE"], a[side]["events"])
            a["obligations"].remove(["old", stores[0], "effect-state-and-order"])
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
            run("mir-check", "check", source, report, ok=False)

    def test_return_choice(self):
        source = REAL / "shift-chain.run"
        report = self.root / "report"
        report.write_bytes(run("mir", "analyze", source))
        run("mir-check", "check", source, report)
        doc = json.loads(report.read_bytes())
        a = next(p["analysis"] for p in doc["pairs"] if p["fn"] == "ushlsat_i55")
        self.assertFalse(a["gaps"])
        self.assertIn([12, 10], a["context"])
        for side, index in (("old", 12), ("new", 10)):
            self.assertIn([side, index, "undef-return-address", 0, "SGPR30_SGPR31"], a["obligations"])
            self.assertEqual([d[4] for d in a[side]["dependencies"] if d[0] == index],
                             ["VGPR0", "VGPR1"])
        a["obligations"].pop()
        report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
        run("mir-check", "check", source, report, ok=False)

    def test_store_address(self):
        def store(ptr, mode=""):
            return fixture(f"""%1:_(p0) = COPY $x2
%2:_(p0) = COPY $x3
G_STORE %0, %{ptr} :: ({mode}store (s32))
%5:_(i32) = COPY %0
%6:_(i32) = COPY %0""").replace("liveins: $w0", "liveins: $w0, $x2, $x3")

        a = self.compare(store(1), store(2))
        port, = a["ports"]
        self.assertEqual((port["consumers"], port["operand"]), ([3, 3], 1))
        self.assertEqual((port["old"], port["new"]), ([1, 0], [2, 0]))
        volatile = self.capture("volatile", store(1, "volatile "))
        report = self.root / "report"
        for left in (self.root / "before", volatile):
            report.write_bytes(run("mir", "compare", left, volatile))
            run("mir-check", "check-compare", left, volatile, report)
            doc = json.loads(report.read_bytes())
            a = doc["pairs"][0]["analysis"]
            self.assertIn(["new", 3, "unpaired-event"], a["gaps"])
            a["context"].append([3, 3])
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
            error = self.diagnostic("mir-check", "check-compare", left, volatile, report)
            self.assertEqual(error["reason"], "context shape")

    def test_selected_addresses(self):
        report = self.root / "report"
        for name in ("fold", "m3", "flags"):
            source = REAL / (name + ".run")
            data = run("mir", "analyze", source)
            self.assertEqual(data, run("mir", "analyze", source, "--force-collisions"))
            report.write_bytes(data)
            run("mir-check", "check", source, report)
            doc = json.loads(data)
            rows = {p["fn"]: p["analysis"] for p in doc["pairs"]}
            for a in rows.values():
                for port in a["ports"]:
                    if port.get("kind") != "memory-group":
                        continue
                    for side in ("old", "new"):
                        access, = port[side]
                        i = access["mi"]
                        self.assertEqual(a[side]["owner"][i], "region")
                        self.assertIn([side, i, "effect-state-and-order"], a["obligations"])
            if name == "fold":
                self.assertEqual(len(rows), 8)
                for fn, a in rows.items():
                    self.assertFalse(a["gaps"], fn)
                    self.assertEqual(len(a["ports"]), 4 if fn == "add_imm" else 2)
                    self.assertEqual(len(a["regions"]), 1)
                a = rows["add_imm"]
                for side, offsets in (("old", [400, 1, 4000, -4]), ("new", [416, 17, 4016, 12])):
                    ops = [p[side][0] for p in a["ports"]]
                    self.assertEqual([op["load"] for op in ops], [True, True, False, False])
                    self.assertEqual([int(op["addressMode"]["offset"]) for op in ops], offsets)
                    self.assertEqual([op["addressMode"]["unit"] for op in ops], [4, 1, 4, 1])
                    self.assertEqual(ops[0]["operands"][2]["imm"], str(offsets[0] // 4))
                a = rows["sxtw_scaled"]
                self.assertEqual(a["regions"], [{"old": [2, 3, 5], "new": [2, 3, 5, 6],
                                                  "ports": [0, 1]}])
                for op in a["ports"]:
                    self.assertEqual(op["old"][0]["index"][1], "GPR64common")
                    self.assertEqual(op["new"][0]["index"][1], "GPR32")
                    self.assertFalse(op["old"][0]["addressMode"]["sign"])
                    self.assertTrue(op["new"][0]["addressMode"]["sign"])
                for fn in ("add_sxtw", "add_uxtw", "add_lsl_scaled", "add_lsl_unscaled"):
                    for port in rows[fn]["ports"]:
                        mode = port["new"][0]["addressMode"]
                        self.assertEqual(mode["sign"], fn == "add_sxtw")
                        self.assertEqual(mode["bytes"], 4)
                        self.assertTrue(mode["scale"])
                mode["scale"] = False
            elif name == "m3":
                a = rows["no_madd_mul_multi_use"]
                self.assertFalse(a["gaps"])
                store = a["ports"][0]["old"][0]
                self.assertEqual(store["opcode"], "STRWui")
                self.assertIsNone(store["memory"])
                self.assertEqual(store["addressMode"]["bytes"], 4)
                store["memory"] = {}
            else:
                a = rows["test_erased"]
                self.assertEqual(a["gaps"], ["physical-state"])
                load, store = [p["old"][0] for p in a["ports"] if p.get("kind") == "memory-group"]
                self.assertEqual((load["opcode"], store["opcode"]), ("MOV64rm", "MOV64mr"))
                self.assertEqual(load["addressMode"]["base"], 1)
                self.assertEqual(store["addressMode"], dict(base=0, value=5, offset="0", unit=1, bytes=8))
                self.assertIn([8, 0, 1, 0, ""], a["old"]["dependencies"])
                self.assertIn([8, 5, 7, 0, ""], a["old"]["dependencies"])
                store["addressMode"]["value"] = 0
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            run("mir-check", "check", source, report, ok=False)

    def test_address_capture_validation(self):
        path = self.root / "changed"
        for name, opcode, key, value in (("fold", "LDRSui", "offset", "100"),
                                         ("fold", "LDRSroX", "scale", False),
                                         ("flags", "MOV64mr", "base", 5)):
            events = list(unpack(REAL / (name + ".run")))
            mi = next(m for e in events if "side" in e for m in e["side"]["facts"]["mi"]
                      if m["mnemonic"] == opcode)
            mi["addressMode"][key] = value
            reseal(path, events)
            run("mir", "info", path, ok=False)
        events = list(unpack(REAL / "m3.run"))
        for event in events:
            if "side" in event:
                facts = event["side"]["facts"]
                facts["format"] = "MachineSnapshot/v6"
                for mi in facts["mi"]:
                    mi.pop("addressMode", None)
        reseal(path, events)
        legacy = json.loads(run("mir", "analyze", path))["pairs"][3]["analysis"]
        self.assertIn(["old", 5, "unpaired-event"], legacy["gaps"])

    def test_selected_effect_order(self):
        def selected(load, store):
            return """--- |
  target triple = "aarch64"
  define void @test() { ret void }
...
---
name: test
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $x0, $w1
    %0:gpr64sp = COPY $x0
    %1:gpr32 = COPY $w1
    """ + load + "\n    " + store + """
    RET_ReallyLR
...
"""
        load, store = "%2:gpr32 = LDRWui %0, 1", "STRWui %1, %0, 2"
        left = self.capture("original", selected(load, store))
        for name, body in (("reversed", selected(store, load)),
                           ("volatile", selected(load, store + " :: (volatile store (i32))")),
                           ("narrow", selected(load, "STRHHui %1, %0, 2"))):
            right = self.capture(name, body)
            a = json.loads(run("mir", "compare", left, right))["pairs"][0]["analysis"]
            self.assertFalse(a["ports"])
            for side in ("old", "new"):
                for i in (2, 3):
                    self.assertIn([side, i, "unpaired-event"], a["gaps"])
                    self.assertIn([side, i, "effect-state-and-order"], a["obligations"])

    def test_effect_reorder(self):
        lines = ["%1:_(p0) = COPY $x2", "G_STORE %0, %1 :: (store (s32))",
                 "%5:_(i32) = G_LOAD %1 :: (load (s32))", "%6:_(i32) = COPY %0"]
        def text(items):
            return fixture("\n".join(items)).replace("liveins: $w0", "liveins: $w0, $x2")
        a = self.compare(text(lines), text([lines[0], lines[2], lines[1], lines[3]]))
        self.assertTrue(any(g[-1] == "unpaired-event" for g in a["gaps"]))
        self.assertEqual(len([o for o in a["obligations"] if o[-1] == "effect-state-and-order"]), 4)

    def test_budget(self):
        a = self.compare(fixture(OLD), fixture(SHARED), "--budget=0")
        self.assertTrue(a["search"]["exhausted"])
        self.assertIn("search-budget", a["gaps"])
        self.assertFalse(a["context"])
        self.assertTrue(a["gaps"])

    def test_real(self):
        expected = dict(i8=2, binop=12, fentry=1, cc=1, m3=9, slow=9, sink=1, fold=8,
                        flags=6, cse=1, undef=1, exit=1, exec=1)
        for name, count in expected.items():
            with self.subTest(name=name):
                source = REAL / (name + ".run")
                report = self.root / "report"
                report.write_bytes(run("mir", "analyze", source))
                run("mir-check", "check", source, report)
                rows = json.loads(report.read_bytes())["pairs"]
                self.assertEqual(len(rows), count)
                a = rows[0]["analysis"]
                if name == "m3":
                    self.assertEqual(a["regions"], [{"new": [3, 4], "old": [3, 4], "ports": [0]}])
                elif name == "i8":
                    a = rows[1]["analysis"]
                    self.assertEqual(a["regions"], [{"new": [2, 4], "old": [2, 3, 4, 5], "ports": [0]}])
                    self.assertEqual(a["new"]["owner"][3], "constant")
                elif name == "sink":
                    self.assertIn([1, 2, "cross-block-candidate"], a["placement"])
                    self.assertGreater(a["old"]["cfg"]["phiReads"], 0)
                elif name == "flags":
                    self.assertIn("EFLAGS", [q.get("location") for q in a["ports"]])
                elif name == "exit":
                    self.assertIn("non-ssa", a["new"]["gaps"])
                elif name == "exec":
                    self.assertTrue(a["gaps"] or a["new"]["gaps"])
        self.assertEqual(json.loads(run("mir", "info", REAL / "file.run"))["imports"], 9)

    def test_finalized_bundle(self):
        source = REAL / "bundle.run"
        path = self.root / "report"
        path.write_bytes(run("mir", "analyze", source))
        run("mir-check", "check", source, path)
        report = json.loads(path.read_bytes())
        self.assertEqual(len(report["pairs"]), 6)
        after = {p["fn"]: p["analysis"]["new"] for p in report["pairs"]}
        self.assertEqual(after["test_dead_redef"]["dependencies"],
                         [[2, 1, 1, 0, "VGPR1"], [3, 1, 2, 0, "VGPR0"]])
        self.assertEqual(after["test_overlap"]["dependencies"],
                         [[2, 2, 1, 0, "VGPR1_VGPR2"]])
        deps = after["test_tied"]["dependencies"]
        self.assertEqual(deps, [[2, 1, 1, 0, ""], [2, 2, 1, 0, ""]])
        self.assertEqual(after["test_tied"]["owner"], ["gap"] * 3)
        deps[0][2] = 0
        path.write_text(json.dumps(report, sort_keys=True, separators=(",", ":")))
        run("mir-check", "check", source, path, ok=False)

        for mutation, reason in (("disconnect", "broken bundle"),
                                 ("separate", "multiple definitions in SSA"),
                                 ("opcode", "multiple definitions in SSA"),
                                 ("explicit", "multiple definitions in SSA"),
                                 ("internal", "invalid internal bundle read")):
            with self.subTest(mutation=mutation):
                events = list(unpack(source))
                facts = next(e["side"]["facts"] for e in events
                             if e["phase"] == "exit" and e["fn"] == "test_tied" and "side" in e)
                self.assertEqual(sorted(facts["vregs"][0]["defs"]), [[0, 0], [1, 0]])
                header, copy, user = facts["mi"]
                self.assertTrue(user["operands"][1]["internal"])
                if mutation == "disconnect":
                    copy["bundlePred"] = False
                elif mutation == "separate":
                    copy["bundleSucc"] = user["bundlePred"] = False
                elif mutation == "opcode":
                    header["opcode"] = copy["opcode"]
                elif mutation == "explicit":
                    header["operands"][0]["implicit"] = False
                else:
                    copy["operands"][1].update(internal=True, readsReg=False)
                reseal(path, events)
                error = self.diagnostic("mir", "analyze", path)
                self.assertEqual((error["function"], error["reason"]), ("test_tied", reason))

    def test_dominance_diagnostic(self):
        source = self.capture("cycle", fixture(OLD.replace("G_ADD %0", "G_ADD %2")))
        error = self.diagnostic("mir", "compare", source, source)
        self.assertEqual((error["reason"], error["function"]), ("dominance", "test"))
        self.assertEqual((error["mi"], error["opcode"], error["operand"]), (2, "G_ADD", 1))
        self.assertEqual((error["producer"], error["producerOpcode"], error["producerOperand"]),
                         (2, "G_ADD", 0))

        # A load through a pointer defined later in the block is invalid
        # even when the combiner happens to remove the premature read.
        body = "%1:_(i32) = G_ZEXTLOAD %2(p0) :: (load (i16))\n%2:_(p0) = G_INTTOPTR %0"
        text = fixture(body + "\n%5:_(i32) = COPY %1\n%6:_(i32) = COPY %0")
        source = self.capture("forward", text)
        error = self.diagnostic("mir", "compare", source, source)
        self.assertEqual((error["reason"], error["opcode"], error["producerOpcode"]),
                         ("dominance", "G_ZEXTLOAD", "G_INTTOPTR"))

    def test_module_capture(self):
        source = REAL / "P2143.run"
        info = json.loads(run("mir", "info", source))
        self.assertEqual(info["format"], "MachineReport/v2")
        self.assertFalse(info["missing"] or info["pairs"])
        self.assertEqual([m["id"] for m in info["modules"]], ["machine-outliner"])
        self.assertEqual(run("mir", "events", source), run("mir", "events", REAL / "P2143.trace"))
        before, after = [json.loads(run("mir", "module", source, "0", side))
                         for side in ("old", "new")]
        caller, outlined = "lr_not_live_in", "OUTLINED_FUNCTION_0"
        self.assertEqual(before["order"], [caller])
        self.assertEqual(after["order"], [caller, outlined])
        functions = after["functions"]
        self.assertEqual(functions[caller]["number"], functions[outlined]["number"])
        self.assertIn("BL", functions[caller]["mir"])
        self.assertTrue(functions[outlined]["facts"]["mi"])
        path = self.root / "report"
        path.write_bytes(run("mir", "analyze", source))
        run("mir-check", "check", source, path)
        data = json.loads(path.read_bytes())
        edits = data["modules"][0]["diff"]["edits"]
        insertion = next(e for e in edits if e["path"] == ["functions", outlined])
        self.assertEqual(insertion["op"], "insert")
        edits.remove(insertion)
        path.write_text(json.dumps(data, sort_keys=True, separators=(",", ":")))
        run("mir-check", "check", source, path, ok=False)
        frames = list(unpack(source))
        module = next(e["module"] for e in frames if e["phase"] == "module-exit")
        module["functions"][outlined]["facts"]["mi"][0]["pos"] += 1
        reseal(path, frames)
        error = self.diagnostic("mir", "analyze", path)
        self.assertEqual(error["function"], outlined)
        self.assertEqual(error["reason"], "MI position")
        for mutation in ("order", "payload", "selector", "nest"):
            frames = list(unpack(source))
            exit_frame = next(e for e in frames if e["phase"] == "module-exit")
            if mutation == "order":
                exit_frame["module"]["order"][1] = caller
            elif mutation == "payload":
                del exit_frame["module"]
            elif mutation == "selector":
                frames[0]["passes"] += ",renamed"
                exit_frame["id"] = "renamed"
            else:
                exit_frame["phase"] = "module-enter"
            reseal(path, frames)
            run("mir", "info", path, ok=False)

    def test_new_pm_module_capture(self):
        source = REAL / "debug-phi.run"
        info = json.loads(run("mir", "info", source))
        self.assertEqual(info["missing"], [])
        module, = info["modules"]
        self.assertEqual((module["pm"], module["canon"]), ("new", "mir-debugify"))
        for side in ("old", "new"):
            snapshot = json.loads(run("mir", "module", source, "0", side))
            self.assertEqual(snapshot["order"], ["legalize_phi"])
            text = snapshot["functions"]["legalize_phi"]["mir"]
            self.assertEqual("DBG_VALUE" in text, side == "new")
        strip = json.loads(run("mir", "info", REAL / "strip-debug.run"))
        self.assertEqual([(m["canon"], m["occurrence"]) for m in strip["modules"]],
                         [("mir-strip-debug", 0), ("mir-debugify", 0), ("mir-strip-debug", 1)])
        for mutation in ("payload", "selector", "number", "order", "occurrence"):
            frames = list(unpack(source))
            end = next(e for e in frames if e["phase"] == "exit" and "module" in e)
            if mutation == "payload":
                del end["module"]
            elif mutation == "selector":
                frames[0]["passes"] = "debugify"
            elif mutation == "order":
                end["module"]["order"].clear()
            else:
                end[mutation] += 1
            bad = self.root / mutation
            reseal(bad, frames)
            run("mir", "info", bad, ok=False)

    def test_debugify_replay(self):
        out = self.root / "debugify"
        result = json.loads(run("gmir-native", "pass", REAL / "phi-mir-debugify.mir", "--output", out))
        self.assertEqual(result["counts"], {"UNSUPPORTED": 2})
        self.assertEqual([r["modules"][0]["pm"] for r in result["runs"]], ["legacy", "new"])
        replay = ("gmir-native", "replay", "--strict", "--evidence", out)
        self.assertEqual(json.loads(run(*replay))["status"], "ACCEPTED")
        path = out / "run-1" / "input.run"
        frames = list(unpack(path))
        end = next(e for e in frames if e["phase"] == "exit" and "module" in e)
        end["module"]["functions"]["legalize_phi"]["mir"] += " "
        reseal(path, frames)
        self.assertEqual(self.diagnostic(*replay)["reason"], "endpoint replay mismatch")

    def test_module_replay(self):
        source = REAL / "machine-outliner-create-lr-livein.mir"
        args = ("pass", source, "--pass", "machine-outliner")
        diff = json.loads(run("gmir-native", *args, "--diff-only"))
        self.assertEqual(diff["counts"], {"GMIR_CHANGE": 1})
        out = self.root / "evidence"
        result = subprocess.run([BIN / "gmir-native", *args, "--output", out, "--strict-ci"],
                                capture_output=True, timeout=90, env=dict(os.environ, PATH="/missing"))
        self.assertEqual(result.returncode, 3, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["counts"], {"UNSUPPORTED": 1})
        self.assertFalse(report["runs"][0]["functions"])
        self.assertEqual(report["runs"][0]["modules"][0]["new"][-1], "OUTLINED_FUNCTION_0")
        replay = ("gmir-native", "replay", "--strict", "--evidence", out)
        self.assertEqual(json.loads(run(*replay))["status"], "ACCEPTED")
        frames = list(unpack(out / "input.run"))
        after = next(e["module"] for e in frames if e["phase"] == "module-exit")
        after["functions"]["OUTLINED_FUNCTION_0"]["mir"] += " "
        reseal(out / "input.run", frames)
        self.assertEqual(self.diagnostic(*replay)["reason"], "endpoint replay mismatch")

    def test_event_accounting(self):
        for name in ("i8", "binop"):
            full = json.loads(run("mir", "events", REAL / (name + ".run")))
            self.assertEqual(full, json.loads(run("mir", "events", REAL / (name + ".trace"))))
            self.assertEqual({r["pm"] for r in full}, {"legacy"} if name == "i8" else {"new"})
        doc = json.loads(run("mir", "info", REAL / "P2400.run"))
        self.assertFalse(doc["missing"])
        self.assertEqual(len(doc["pairs"]), 24)
        for fn in {p["fn"] for p in doc["pairs"]}:
            rows = [p for p in doc["pairs"] if p["fn"] == fn]
            self.assertEqual([p["occurrence"] for p in rows], [0, 0, 1])
            self.assertEqual(len({p["invocation"] for p in rows}), 3)
        self.assertEqual(len(json.loads(run("mir","info", REAL / "P2444.run"))["pairs"]), 80)
        path = self.root / "double"
        run("mir-llc", "-mtriple=aarch64", "-global-isel", REAL / "legalize-i8.ll", "-o", "-",
            MIR_CAPTURE=str(path), MIR_PASSES="legalizer,legalizer")
        doc = json.loads(run("mir", "info", path))
        self.assertEqual(len(doc["pairs"]), 2)
        self.assertEqual(doc["missing"], ["legalizer"])

    def test_file_diff_replay(self):
        source = REAL / "legalize-i8.ll"
        out = self.root / "proof"
        report = json.loads(run("gmir-native", "pass", source, "--pass", "legalizer",
                                "--file-diff", "--diff-only", "--output", out))
        self.assertEqual(report["counts"], {"GMIR_CHANGE": 2})
        self.assertEqual(report["libraryChecks"], 0)
        self.assertEqual(json.loads((out / "request.json").read_bytes())["format"], "CaptureRequest/v5")
        delta = out / "delta.json"
        before, after = out / "input.mir", out / "right.mir"
        self.assertEqual(delta.read_bytes(), run("mir", "diff-mir", before, after))
        self.assertEqual(run("mir-check", "apply-mir", before, delta), after.read_bytes())
        self.assertEqual(report["runs"][0]["fileDiff"], {
            "byteExact": True, "pass": "legalizer",
            "inputSHA256": hashlib.sha256(source.read_bytes()).hexdigest(),
            "sha256": hashlib.sha256(delta.read_bytes()).hexdigest(),
        })
        replay = ("gmir-native", "replay", "--strict", "--evidence", out)
        self.assertEqual(json.loads(run(*replay))["status"], "ACCEPTED")
        for path in (before, after, delta, out / "input.ll", out / "request.json"):
            with self.subTest(path=path):
                original = path.read_bytes()
                if path.name == "request.json":
                    path.write_bytes(original.replace(b"Request/v5", b"Request/v4"))
                else:
                    path.write_bytes(original + b"\n")
                run(*replay, ok=False)
                path.write_bytes(original)

        args = ("gmir-native", "diff", before, after, "--delta", delta, "--diff-only")
        supplied = json.loads(run(*args))
        self.assertEqual(supplied["counts"], report["counts"])
        self.assertNotIn("inputSHA256", supplied["runs"][0]["fileDiff"])
        delta.write_bytes(run("mir", "diff-mir", before, before))
        self.assertIn("reconstructed MIR differs", self.diagnostic(*args)["reason"])
        delta.write_text("{}")
        run(*args, ok=False)

    def test_file_diff_requires_lean(self):
        source = ROOT / "mir-infra/tests/file-diff.ll"
        result = self.diagnostic("gmir-native", "pass", source, "--pass", "legalizer", "--file-diff")
        self.assertEqual((result["code"], result["function"], result["claim"]),
                         ("LEAN_BRIDGE", "chain", "claim-0.lean"))
        self.assertIn("python3", result["reason"])

    def test_file_diff_rejects_conflicting_options(self):
        args = ("gmir-native", "pass", REAL / "legalize-i8.ll", "--pass", "legalizer",
                "--file-diff", "--diff-only")
        for flag in ("-stop-before=legalizer", "--stop-after=legalizer"):
            error = self.diagnostic(*args, "--run", "llc -global-isel " + flag + " %s")
            self.assertIn("selects both pass stops", error["reason"])
        error = self.diagnostic(*args, "--run", "llc -mtriple=aarch64 -global-isel=0 %s")
        self.assertIn("missing pass at LLVM stops", error["reason"])
        run(*args, "--delta", "delta.json", ok=False)
        run("gmir-native", "pass", REAL / "legalize-uaddo.mir", "--pass", "legalizer",
            "--file-diff", "--diff-only", ok=False)

    def test_ir_info(self):
        def parse(mode, text):
            return json.loads(subprocess.check_output([BIN / "gmir-native", "ir-info", mode],
                                                      input=text.encode(), timeout=10))

        header = ('source_filename="a.ll" target triple="aarch64" target datalayout="E" '
                  r'target /* comment */ datalayout="e-\6964:64"')
        self.assertEqual(parse("header", header + " define future IR"),
                         {"triple": "aarch64", "layout": "e-i64:64"})
        self.assertIn("error", parse("header", 'target triple="aarch64\\00"'))
        self.assertEqual(parse("layout", "e-p:32:32-p0:64:32:64"), {"littleEndian": True, "p0": [32, 64]})
        self.assertIsNone(parse("layout", "e-E")["littleEndian"])
        for layout in ("e-p:64:64:64:32", "e-po:64:64", "e-p:64:64-p0:32:32", "e-i64:7"):
            with self.subTest(layout=layout):
                self.assertIsNone(parse("layout", layout)["p0"])

        source = r'define i64 @"f\3Bv"(i64 %x, i32 %y) { ret i64 %x }'
        other = 'define { i8, i8 } @g() #0 { ret { i8, i8 } zeroinitializer }'
        self.assertEqual(parse("definitions", other + " /* } */ " + source)["definitions"],
                         [["g", None], ["f;v", source]])
        self.assertIn("error", parse("definitions", source + source.replace(r"\3B", ";")))
        self.assertIn("error", parse("definitions", source[:-1] + other))
        request = dict(triple="aarch64", layout="e-i64:64", definition=source,
                       live=[["$w1", "i32"], ["$x0", "i64"]], outputs=[["$x0", "i64"]],
                       boundary="RET_ReallyLR implicit $x0")
        self.assertEqual(parse("reference", json.dumps(request)), {"reference": "ret %in1\n"})
        for change in (dict(live=request["live"][:1]), dict(live=[["$w0", "i32"], ["$x0", "i64"]]),
                       dict(outputs=[["$x1", "i64"]]), dict(boundary="RET_ReallyLR implicit $x1"),
                       dict(layout="e-p:64:64:64:32"), dict(triple="riscv64"),
                       dict(definition=source.replace("ret i64 %x", "ret i64 %y"))):
            with self.subTest(change=change):
                self.assertIn("error", parse("reference", json.dumps(request | change)))

    def test_riscv_select(self):
        def parse(mode, text):
            return json.loads(subprocess.check_output([BIN / "gmir-native", "ir-info", mode],
                                                      input=text.encode(), timeout=10))

        mask, ty = "<vscale x 4 x i1>", "<vscale x 4 x float>"
        ir = (f'define {ty} @"mux"({mask} %m, {ty} %x, {ty} %y) {{\n'
              f'%r = select /* operands */ {mask} %m, {ty} %y, {ty} %x\nret {ty} %r\n}}')
        data = "<vscale x 4 x f32>"
        lines = ["bb.1:", f"%1:_({mask}) = COPY $v0", f"%2:_({data}) = COPY $v8m2",
                 f"%3:_({data}) = COPY $v10m2", f"%4:_({data}) = G_SELECT %1, %3, %2",
                 f"$v8m2 = COPY %4({data})", "PseudoRET implicit $v8m2"]

        def project(source, target=lines):
            return parse("riscv-select", json.dumps(dict(definition=source, lines=target)))

        self.assertTrue(parse("has-vector-select", ir)["found"])
        self.assertFalse(parse("has-vector-select", '; %r = select <vscale x 4 x i1>')["found"])
        pair = project(ir)
        self.assertEqual(pair["info"]["arguments"], ["$v0", "$v8m2", "$v10m2"])
        self.assertNotIn("unchanged", pair["info"])
        self.assertNotIn("f32", pair["rewrite"])
        self.assertEqual(pair["rewrite"].count("G_SELECT %in0, %in1, %in2"), 2)
        for before, after in (("select ", "select nnan "), ("define ", "define fastcc "),
                              (" %m,", " noundef %m,"), (" %r\n}", " %x\n}"),
                              (" %y,", " poison,"), ("float", "bfloat")):
            with self.subTest(after=after):
                self.assertIn("error", project(ir.replace(before, after)))
        self.assertIn("error", project(ir, [s.replace("G_SELECT", "G_ADD") for s in lines]))

    def test_text_mir(self):
        def parse(mode, text, triple="aarch64"):
            return json.loads(subprocess.check_output([BIN / "gmir-native", "mir-text", mode, triple],
                                                      input=text.encode(), timeout=10))

        block = """bb.0:
%arg:_(i32) = COPY $w1
%0:_(i32) = COPY $w0
%in0:_(i32) = G_SUB %arg, %0
$w1 = COPY %0(i32)
$w0 = COPY %in0(i32)"""
        ret = "RET_ReallyLR implicit $w0, implicit $w1"
        result = parse("block", block + "\n" + ret)
        self.assertEqual(result["inputs"], "inputs %in0:_(i32), %in1:_(i32)\n")
        self.assertEqual(result["body"], "%vin0:_(i32) = G_SUB %in1, %in0\nret %vin0, %in0\n")
        self.assertEqual(result["outputs"], [["$w0", "i32"], ["$w1", "i32"]])
        self.assertEqual(parse("fixture", block), dict(result, boundary=None))
        for bad in (block, block.split("\n$")[0] + "\n" + ret,
                    block.replace("%arg:", "%0:") + "\n" + ret,
                    block + "\n" + ret.replace("$w1", "$w0"),
                    block + "\n" + ret.replace("$w1", "$w2")):
            with self.subTest(bad=bad):
                self.assertIn("error", parse("block", bad))

        seed = """%a:_(<vscale x 2 x i64>) = G_IMPLICIT_DEF
%b:_(i64) = G_CONSTANT i64 -7
%c:_(i64) = G_CONSTANT i64 0
%d:_(<vscale x 2 x i64>) = G_INSERT_VECTOR_ELT %a, %b(i64), %c(i64)
%e:_(i64) = G_EXTRACT_VECTOR_ELT %d(<vscale x 2 x i64>), %c(i64)"""
        self.assertEqual(parse("splat", seed)["lines"], ["%e:_(i64) = G_CONSTANT i64 -7"])
        self.assertIn("vector index", parse("splat", seed, "amdgcn")["error"])
        for reg in "abcd":
            with self.subTest(reg=reg):
                self.assertIn("error", parse("splat", seed + "\n%r:_(i64) = COPY %" + reg))

        mask = """%lower:_(<2 x i32>) = G_ICMP intpred(eq), %x, %y
%z:_(<2 x i32>) = G_SELECT %lower(<2 x i32>), %x, %y"""
        self.assertEqual(parse("lower", mask)["lines"], [
            "%lower_0:_(<2 x i1>) = G_ICMP intpred(eq), %x, %y",
            "%lower:_(<2 x i32>) = G_SEXT %lower_0",
            "%lower_2:_(<2 x i1>) = G_TRUNC %lower(<2 x i32>)",
            "%z:_(<2 x i32>) = G_SELECT %lower_2, %x, %y"])
        self.assertEqual(parse("lower", mask, "amdgcn")["lines"], mask.splitlines())

    def test_text_float_constants(self):
        def parse(value):
            line = "%f:_(f32) = G_FCONSTANT float " + value
            return json.loads(subprocess.check_output([BIN / "gmir-native", "mir-text", "lower", ""],
                                                      input=line.encode(), timeout=10))

        for value, bits in (("-0.0", "80000000"), ("+snan(0x1)", "7f800001"),
                            ("1.000000059604644775390625", "3f800000"),
                            ("0x1.0p-149", "00000001"), ("f0x7fc01234", "7fc01234")):
            with self.subTest(value=value):
                self.assertEqual(parse(value)["lines"], ["%f:_(f32) = G_CONSTANT i32 0x" + bits])
        for value in ("+nan(0x400000)", "+snan(0x0)", "0x3ff0000000000001", "0x7ff8000000000001",
                      "1.0e9999", "1.0e-9999", "1.0 garbage", "f0x123"):
            with self.subTest(value=value):
                self.assertIn("error", parse(value))

    def test_guarded_mir(self):
        def parse(mode, text):
            return json.loads(subprocess.check_output([BIN / "gmir-native", "mir-text", mode, "aarch64"],
                                                      input=text.encode(), timeout=10))

        entry = ["bb.0:", "%c:_(i1) = COPY $w0", "%x:_(i32) = COPY $w1"]
        exit_block = ["$w0 = COPY %x(i32)", "RET_ReallyLR implicit $w0"]
        base = entry + ["G_BRCOND %c(i1), %bb.2", "bb.1:", "G_BR %bb.2", "bb.2:"] + exit_block

        def compare(head, fixture=True, forward=True):
            request = dict(base=base, head=head, fixture=fixture, forward=forward, layout="e")
            return parse("compare", json.dumps(request))

        inferred = [line.replace("%c(i1)", "%c") for line in base]
        self.assertTrue(compare(inferred)["skip"])
        self.assertFalse(compare(inferred, fixture=False)["skip"])
        self.assertFalse(compare(inferred, forward=False)["skip"])
        renumbered = compare([line.replace("bb.2", "bb.3") for line in base])
        self.assertTrue(renumbered["boundary"]["unchanged"])
        self.assertFalse(renumbered["skip"])
        self.assertIn("G_SELECT", renumbered["obligation"])
        self.assertIn("inconsistent CFG operand type", compare(base[:-2] + ["$w0 = COPY %x(i8)", exit_block[1]])["error"])

        def chain(count, branch):
            lines = entry.copy()
            for i in range(1, count):
                if branch:
                    lines.append(f"G_BRCOND %c, %bb.{i}")
                lines.append(f"bb.{i}:")
            return parse("cfg", "\n".join(lines + exit_block))

        self.assertIn("lines", chain(64, False))
        self.assertEqual(chain(65, False)["error"], "CFG block limit")
        self.assertIn("lines", chain(7, True))
        self.assertEqual(chain(8, True)["error"], "CFG path expansion limit")

    def test_vscale_projection(self):
        block = ["bb.0:", "%scale:_(i8) = G_VSCALE i8 255", "%r:_(i8) = G_VSCALE i8 -128",
                 "%out:_(i8) = G_SUB %scale, %r", "$w0 = COPY %out(i8)"]
        module = 'define void @f() #1 { ret void }\nattributes #1 = { vscale_range(1,16) }'

        def project(head, ir=module):
            return self.mir_text("vscale", json.dumps(dict(base=block, head=head, modules=[ir], name="f")))

        result = project(block)
        self.assertEqual(result["info"]["inputs"], ["$vscale_input"])
        self.assertEqual(result["info"]["vscaleRange"], [1, 16])
        self.assertEqual(result["rewrite"].count("pre %in0 defined"), 1)
        self.assertEqual(result["rewrite"].count("G_AND %in0, i8 15"), 2)
        self.assertEqual(result["rewrite"].count("G_MUL %vscale_val,"), 4)
        for old, new in (("255", "256"), ("-128", "-129"), ("G_VSCALE", "nuw G_VSCALE"),
                         ("G_VSCALE i8", "G_VSCALE i32"), ("$w0", "$vscale_input")):
            with self.subTest(new=new):
                self.assertIn("error", project([line.replace(old, new) for line in block]))
        for bad in ("0", "1,0", "1,3", "1,256", "1,4294967297", "1,8) vscale_range(1,16"):
            with self.subTest(bad=bad):
                self.assertIn("error", project(block, module.replace("1,16", bad)))
        duplicate = module.replace("() #1", "() #1 #2") + "\nattributes #2 = { vscale_range(1,8) }"
        self.assertIn("error", project(block, duplicate))

    def test_slice_projection(self):
        def project(base, head, original=True):
            request = dict(base=["bb.0:", *base], head=["bb.0:", *head],
                           little=None, fixture=True, original=original)
            return json.loads(subprocess.check_output([BIN / "gmir-native", "mir-text", "project", ""],
                                                      input=json.dumps(request).encode(), timeout=10))

        first = ["%x:_(i32) = COPY $w0", "%v:_(i32) = G_ADD %x, i32 1", "$w0 = COPY %v(i32)"]
        renamed = [line.replace("%x", "%input").replace("%v", "%result") for line in first]
        result = project(first, renamed)
        self.assertTrue(result["info"]["unchanged"])
        self.assertEqual(result["inputs"], "inputs %in0:_(i32)\n")
        self.assertEqual(result["dst"], "%vresult:_(i32) = G_ADD %in0, i32 1\nret %vresult\n")
        for op in ("nsw G_ADD", "G_SUB"):
            changed = [line.replace("G_ADD", op) for line in renamed]
            self.assertNotIn("unchanged", project(first, changed)["info"])
        for op in ("G_FREEZE %x", "G_ANYEXT %x", "G_IMPLICIT_DEF"):
            ty = "i64" if "ANYEXT" in op else "i32"
            choice = [first[0], f"%v:_({ty}) = {op}", f"$x0 = COPY %v({ty})"]
            self.assertNotIn("unchanged", project(choice, choice)["info"])
        for bad in ("%a:_(i32) = G_SDIV %x, i32 0", "%a:_(i32) = G_UNKNOWN %x",
                    "%x:_(i32) = COPY $w1", "%a:_(i32) = COPY %x(i8)"):
            self.assertIn("error", project(first, [first[0], bad, *first[1:]]))

        def port(name):
            return [first[0].replace("$w0", name), *first[1:]]

        for old, new in (("$w0", "$x0"), ("$vgpr2_vgpr3", "$vgpr3"), ("$sgpr1_lo16", "$sgpr1_hi16"),
                         ("$exec", "$exec_hi"), ("$src_shared_base", "$src_shared_base_lo"),
                         ("$foo", "$bar"), ("$s0", "$d1")):
            with self.subTest(old=old, new=new):
                self.assertEqual(project(port(old), port(new))["error"], "overlapping live-in registers")
        for old, new in (("$w0", "$x1"), ("$sgpr0", "$vgpr0"), ("$d0", "$d1"), ("$foo", "$foo")):
            with self.subTest(old=old, new=new):
                self.assertEqual(project(port(old), port(new))["info"]["inputs"], sorted({old, new}))

    def test_memory_slices(self):
        def parse(mode, text):
            return json.loads(subprocess.check_output([BIN / "gmir-native", "mir-text", mode, ""],
                                                      input=text.encode(), timeout=10))

        load = "%x:_(s32) = G_SEXTLOAD %p(p0) :: (load (i16), align 4)"
        store = "G_STORE %x(s32), %p(p0) :: (store (s8), align 1)"
        edits = dict(base=[load, store], head=[load, store.replace("align 1", "align 2")])
        self.assertEqual(parse("memory-changes", json.dumps(edits))["changes"],
                         [dict(line=2, base="(store (s8), align 1)", head="(store (s8), align 2)")])
        edits["head"][0] = load.replace("SEXT", "ZEXT")
        self.assertEqual(parse("memory-changes", json.dumps(edits)), {})
        lines = parse("accesses", "%loaded0:_(s8) = COPY $w0\n" + load + "\n" + store)["lines"]
        self.assertEqual(lines[1:], [
            "%loaded_1:_(i16) = G_LOAD %p(p0) :: (load (i16), align 4)",
            "%x:_(s32) = G_SEXT %loaded_1(i16)",
            "%loaded_2:_(s8) = G_TRUNC %x(s32)",
            "G_STORE %loaded_2(s8), %p(p0) :: (store (s8), align 1)"])
        self.assertIn("error", parse("accesses", load.replace("i16", "i32")))
        request = dict(lines=["%p:_(p0) = COPY $x0", lines[1]], live={"load1": ["%loaded_1", "i16"]},
                       body="ret %loaded_1\n", little=False, store=False)
        result = parse("bytes", json.dumps(request))
        self.assertEqual(result["bytes"], [[0, ["$x0", 4]], [1, ["$x0", 1]]])
        self.assertIn("G_ZEXT %byte1\n", result["body"])
        self.assertEqual(sorted(result["live"]), ["byte0", "byte1"])
        request["little"] = True
        self.assertTrue(parse("bytes", json.dumps(request))["body"].startswith("%byte0ext:_(i16) = G_ZEXT %byte0\n"))
        request["lines"].append(lines[1].replace("%loaded_1", "%other"))
        self.assertIn("overlapping", parse("bytes", json.dumps(request))["error"])

    def test_shared_mir_types(self):
        def parse(mode, triple="", text=""):
            return json.loads(subprocess.check_output([BIN / "gmir-native", "mir-text", mode, triple],
                                                      input=text.encode(), timeout=10))

        for target, width in (("arm64_32-apple-watchos", 64), ("aarch64_be", 64),
                              ("amdgpu9.0a", 32), ("r600", 32), ("amdgpu-unknown", 32),
                              ("amdgpuInvalid", None), ("riscv64", None)):
            with self.subTest(target=target):
                self.assertEqual(parse("index-width", target)["width"], width)
        for literal, bits in (("bfloat 0xR7F81", 0x7f81), ("half 0xH7C01", 0x7c01),
                              ("bfloat 1.00390625", 0x3f80), ("double -0.0", 1 << 63)):
            with self.subTest(literal=literal):
                self.assertEqual(int(parse("constant", text=literal)["bits"], 16), bits)
        for bad in ("bfloat 0xH7C01", "half 0xR7F81", "bfloat +nan(0x40)", "float 1.0 garbage"):
            with self.subTest(bad=bad):
                self.assertIn("error", parse("constant", text=bad))
        # The partial text slice has no bfloat lowering.
        self.assertIn("error", parse("lower", text="%v:_(bf16) = G_FCONSTANT bfloat 1.0"))

    def test_run_text(self):
        def parse(mode, text):
            return json.loads(subprocess.check_output([BIN / "gmir-native", "run-text", mode],
                                                      input=text.encode(), timeout=10))

        malformed = 'llc "-global-isel %s'
        command = 'not --crash llc  --global-isel="true" <%s | FileCheck %s'
        text = ("\ufeff; RUN: " + malformed + "\r\n# RUN: llc %s | FileCheck %s -global-isel\n"
                "# RUN: not --crash llc \\\n# RUN: --global-isel=\"true\" <%s | FileCheck %s")
        self.assertEqual(parse("ir", text)["lines"], [malformed, command])
        self.assertIn("error", parse("llc", malformed))
        self.assertEqual(parse("llc", command),
                         {"negative": True, "tokens": ["not", "--crash", "llc", "--global-isel=true", "<", "%s"]})
        self.assertEqual(parse("filecheck", command)["tokens"], ["FileCheck", "%s"])
        mir = "llc '-passes=legalizer' %s"
        self.assertEqual(parse("expectation", "# RUN: " + mir)["lines"], [mir])
        self.assertEqual(parse("replay", "# RUN: " + mir)["lines"], [])
        # The lines of lit, see _parseKeywords in llvm/utils/lit/lit/TestRunner.py. The text before the keyword has no meaning.
        for text, lines in (
                (";; RUN: a\n// RUN: b\n## RUN:c\nRUN: d\n; NOT-RUN: e\n; text RUN: f RUN: g", ["a", "b", "c", "d", "e", "f RUN: g"]),
                # A backslash joins the next RUN line, also after other lines. lit adds no space.
                ("; RUN: a -b=\\ \t\n; text\n; REQUIRES: x\n;; RUN:c \\\n// RUN:  d", ["a -b=c   d"]),
                # lit gives no result for a file with an open backslash. Here it stays, and no such command is complete.
                ("; RUN: a \\", ["a \\"]),
                ("; RUN: a \\\n; DEFINE: %{x} = y\n; RUN: b", ["a \\", "b"]),
                # The first keyword of a line owns the complete line.
                ("; DEFINE: %{x} = RUN: a\n; REDEFINE: %{x} = RUN: b\n; RUN: c REQUIRES: d", ["c REQUIRES: d"]),
                ("; RUN: a\n; END. text\n; RUN: b\n; END. \n; RUN: c", ["a", "b"]),
                # Only a line feed ends a line.
                ("; RUN: a\r; RUN: b\r\n; run: c\n; RUN : d\n; RUN:", ["a\r; RUN: b", ""])):
            with self.subTest(text=text):
                self.assertEqual(parse("all", text)["lines"], lines)

    def test_run_options(self):
        def parse(mode, *args, arch=""):
            return json.loads(run("gmir-native", "run-options", mode, arch, "llc", *args, "%s"))

        stage = "aarch64-prelegalizer-combiner"
        wrapped = f"require<libcall-lowering-info>,function(machine-function({stage}))"
        direct = parse("expectation", "--passes", stage, arch="aarch64")
        self.assertTrue(direct["canReplay"])
        endpoint = parse("expectation", "--passes", wrapped, arch="aarch64")
        self.assertEqual(endpoint["flags"], direct["flags"])
        self.assertFalse(endpoint["canReplay"])
        self.assertIn("error", parse("expectation", "-passes=" + wrapped, "-mtriple=amdgcn"))
        self.assertIn("error", parse("replay", "-passes=" + wrapped, arch="aarch64"))
        self.assertIn("error", parse("ir", "-global-isel", "-mtriple=aarch64", "-mtriple=amdgcn"))
        self.assertIn("error", parse("ir", "-global-isel", "-load=plugin"))

    def test_expectation_pipeline(self):
        def parse(embedded, layout, *args, stage="legalizer"):
            return json.loads(run("gmir-native", "run-options", "pipeline", embedded, layout,
                                  "llc", "-run-pass=" + stage, *args, "%s"))

        arm = "-mtriple=arm64-apple-macosx13.0"
        self.assertEqual(parse("aarch64-apple-macosx", "e-p:32:32-p0:64:64", arm),
                         {"triple": arm.split("=")[1], "layout": "e-p:32:32-p0:64:64",
                          "banked": False, "msa": False})
        self.assertIn("error", parse("aarch64-apple-macosx14.0", "e", arm))
        self.assertIn("error", parse("aarch64_be", "E", arm))
        for layout in ("e-p:64:64:64:32", "e-i32:7", "e-E", "p:64:64", "e-po:64:64"):
            with self.subTest(layout=layout):
                self.assertIn("error", parse("aarch64", layout, arm))
        self.assertIn("error", parse("riscv64", "e", "-target-abi=ilp32"))
        self.assertIn("error", parse("aarch64", "e", arm, stage="legalizer,instruction-select"))
        self.assertIn("error", parse("aarch64", "e", arm, "-mattr=-neon", stage="instruction-select"))
        mips = ["-mtriple=mipsel", "-mcpu", "mips32r5", "-mattr", "+msa,+nan2008,+fp64"]
        plan = parse("", "e", *mips, stage="instruction-select")
        self.assertTrue(plan["banked"] and plan["msa"])
        self.assertIn("error", parse("", "e", *mips, "-mattr=-msa", stage="instruction-select"))

    def test_filecheck_options(self):
        def parse(*flags):
            return json.loads(run("gmir-native", "run-options", "filecheck", "", "FileCheck", "%s", *flags))

        self.assertEqual(parse()["prefixes"], ["CHECK"])
        args = parse("--check-prefixes", "A,B", "-check-prefix=C", "-D$reg=x", "--enable-var-scope",
                     "--dump-input-context=4294967295", "--strict-whitespace=false")
        self.assertEqual(args["prefixes"], ["A", "B", "C"])
        self.assertEqual(args["presets"], {"$reg": "x"})
        self.assertTrue(args["switches"]["enable-var-scope"])
        self.assertFalse(args["switches"]["strict-whitespace"])
        for flags in (("--check-prefix=RUN",), ("--check-prefixes=A,A",), ("-Dreg=x", "-Dreg=y"),
                      ("--strict-whitespace",), ("--dump-input-context=4294967296",),
                      ("--color=false", "-color"), ("--check-prefix", "--unknown")):
            with self.subTest(flags=flags):
                self.assertIn("error", parse(*flags))

    def test_run_boundaries(self):
        def query(mode, arch, *args):
            return json.loads(run("gmir-native", "run-options", mode, arch, *args))

        path = "llvm/lib/Target/AMDGPU/AMDGPURegBankLegalizeRules.cpp"
        hints = query("hints", "", path, "llvm/lib/CodeGen/MachineCombiner.cpp", path)["hints"]
        self.assertEqual(query("cuts", "amdgcn", "", *hints)["cuts"],
                         ["amdgpu-reg-bank-select", "after-amdgpu-reg-bank-select",
                          "after-amdgpu-reg-bank-legalize"])
        self.assertEqual(query("cuts", "aarch64", "", *hints)["cuts"], ["reg-bank-select"])
        self.assertIn("error", query("cuts", "aarch64", "-stop-after=si-memory-legalizer"))
        self.assertIn("error", query("pass", "amdgcn", "aarch64-prelegalizer-combiner"))
        self.assertEqual(query("cuts", "amdgcn", "-stop-after=instruction-select")["cuts"],
                         ["amdgpu-reg-bank-select"])

    @staticmethod
    def mir_text(mode, text):
        output = subprocess.check_output([BIN / "gmir-native", "mir-text", mode, ""],
                                         input=text.encode(), timeout=10)
        return json.loads(output)

    def test_capture_names(self):
        text = 'name: "f-1"\n  bb.0.loop (ir-block.1):\n  %0 = COPY %"a_b.$0"\n'
        self.assertEqual(self.mir_text("capture-names", text), {})
        for bad in ("name: 'f g'\n", "name\n: f g\n", 'define void @"f\ng"()', "  bb.0.f g:", "name: é"):
            with self.subTest(bad=bad):
                self.assertIn("unsafe", self.mir_text("capture-names", bad))

    def test_dump_frames(self):
        def frame(position, key, value, name="f"):
            return (f"; *** IR Dump {position} {key} on {name} ***\n"
                    f"# Machine code for function {name}: IsSSA\n  {value}\n"
                    f"# End machine code for function {name}.\n")

        def select(log, passes, occurrence=0):
            return self.mir_text("pairs", json.dumps(dict(log=log, function="f", passes=passes, occurrence=occurrence)))

        before = frame("Before", "A", "old")
        after = frame("After", "A", "new")
        log = before + after
        rows = self.mir_text("frames", log)["frames"]
        self.assertEqual([r["position"] for r in rows], ["Before", "After"])
        self.assertEqual(rows[0]["text"], before[before.index("\n"):])
        pair, = self.mir_text("pairs", json.dumps(dict(frames=rows)))["pairs"]
        self.assertEqual((pair["indices"], pair["function"]), ([0, 1], "f"))
        second = log.replace("new", "changed")
        result = select(log + second, ["A"], 1)
        self.assertEqual(result["checks"], dict(indices=[2, 3], frames=2, passes=["A"], occurrence=1, scope="pass"))
        self.assertIn("changed", result["after"])
        pipeline = log + frame("Before", "B", "new") + frame("After", "B", "final")
        result = select(pipeline, ["A", "B"])
        self.assertEqual(result["checks"]["indices"], [0, 1, 2, 3])
        self.assertIn("final", result["after"])
        for bad in (-1, True, 0.0):
            self.assertEqual(select(log, ["A"], bad)["checks"]["reason"], "invalid occurrence")
        gap = "; *** IR Dump Before IRPass on f ***\n; IR only\n"
        self.assertEqual(select(before + gap + after, ["A"])["checks"]["reason"],
                         "non-adjacent or incompatible dump frames")
        self.assertEqual(select(log + gap + pipeline[len(log):], ["A", "B"])["checks"]["reason"],
                         "interleaved pipeline")
        for tail in (before.split(": IsSSA")[0], after.replace(" on f ", " on g ")):
            self.assertEqual(select(log + tail, ["A"])["checks"]["reason"], "incomplete dump frame")

    def test_mir_documents(self):
        prefix = "\ufeff--- |\n  ; module\n...\n---\n"
        text = (prefix + "? name\n: 'f''s #1' # comment\nisSSA: &v YES\nlegalized: *v\n"
                "body: |2-\n  bb.0:\n\n    RET\n...\n")
        self.assertEqual(self.mir_text("documents", text)["documents"],
                         [dict(begin=4, end=12, name="f's #1", flags=dict(isSSA="true", legalized="true"),
                               body=[9, 11])])
        self.assertEqual(self.mir_text("scalar", r'"f\u0023\x31" # name'), dict(value="f#1"))
        for bad in ("isSSA: &v yes\nother: [&v false]", "isSSA: true\n" + r'"is\x53SA": false',
                    "body: |3\n  bb.0:", "body: >", "name: f\n...\n---\nname: f",
                    "isSSA: &v yes\n...\n---\nselected: *v", r'name: "f\n"'):
            with self.subTest(bad=bad):
                self.assertIn("error", self.mir_text("documents", prefix + bad))

        left = prefix + "name: f\nlegalized: false\nbody: |\n  bb.0:\n...\n"
        right = left.replace("false", "true")
        first = ("; *** IR Dump Before LegalizerPass on f ***\n# Machine code for function f: IsSSA\n"
                 "  bb.0:\n# End machine code for function f.\n")
        log = first + first.replace("Before", "After").replace("IsSSA", "IsSSA, Legalized")

        def same(after, trace):
            request = dict(before=left, after=after, log=trace, passes=["LegalizerPass"])
            return self.mir_text("unchanged", json.dumps(request))["same"]

        self.assertEqual(same(right, log), ["f"])
        self.assertEqual(same(right.replace("module", "other"), log), [])
        self.assertEqual(same(right.replace("body:", "stack: []\nbody:"), log), [])
        self.assertEqual(same(right, log + log), [])
        self.assertEqual(same(right, log.replace(", Legalized", "")), [])
        self.assertEqual(same(left, first + first.replace("Before", "After")), ["f"])

    def test_machine_printer(self):
        def render(mode, body, props):
            request = dict(mode=mode, blocks=[dict(start=0)], body=body, properties=props)
            return self.mir_text("printer", json.dumps(request))

        reg = dict(register="%0", definition=True, classOrBank="vgpr_32")
        definition = dict(text="%0:vgpr_32 = COPY $vgpr0", opcode="COPY", operands=[reg])
        quoted = '"π; %0 /* keep */", `%0;keep`'
        use = dict(text=f'TARGET_OP %0.sub0, {quoted}, %0, %0:sgpr_32', opcode="TARGET_OP")
        expanded = f'TARGET_OP %0.sub0:vgpr_32, {quoted}, %0:vgpr_32, %0:sgpr_32'
        body = [dict(text="bb.0:"), definition, use]
        self.assertEqual(render("selected", body, {})["lines"], ["bb.0:", definition["text"], expanded])
        self.assertEqual(render("witness", body, {})["lines"][-1], [expanded, []])
        self.assertEqual(render("instructions", [dict(use, text=use["text"] + " ; comment")], {})["lines"],
                         [[0], [use["text"]]])
        props = {"registers": [{"id": "0", "class": "sgpr_32"}]}
        self.assertIn("error", render("witness", body, props))
        self.assertIn("error", render("selected", body, props))
        mask = dict(text="KILL csr_64, csr_32", registerMasks=["csr_64", "csr_32"])
        line, digests = render("witness", [mask], {})["lines"][0]
        self.assertEqual(line, "KILL <regmask>, <regmask>")
        self.assertEqual(len(digests), 2)
        self.assertNotEqual(*digests)
        self.assertIn("error", render("witness", [dict(mask, text="KILL csr_unknown")], {}))

    def test_capture_sections(self):
        def compare(before, after):
            return self.mir_text("sections", json.dumps(dict(before=before, after=after)))

        first = "---\nname: 'f'\nstack:\n  - { id: 0 }\nframeInfo:\n  stackSize: 8\nbody: |\n  bb.0:\n"
        second = "---\nname: g\nliveins: []\nconstants: []\nbody: |\n  bb.0:\n"
        before = first + second
        self.assertEqual(compare(before, before.replace("bb.0", "bb.1")), dict(changes={}))
        after = second + first.replace("id: 0", "id: 1").replace("stackSize: 8", "stackSize: 16")
        self.assertEqual(compare(before, after), dict(changes=dict(f=["frameInfo", "stack"])))
        for pair in ((before, first), (first, before)):
            self.assertEqual(compare(*pair), dict(changes=dict(g=["constants", "liveins"])))
        self.assertEqual(compare(before, first + first), dict(unavailable=True))
        self.assertEqual(compare(first, first + "stack: []\n"), dict(unavailable=True))
        self.assertEqual(self.mir_text("sections", "{}"), dict(unavailable=True))
        stack = "---\nname: f\nstack:\n- { id: 0 }\n# comment\n- { id: 1 }\n"
        self.assertEqual(compare(stack, stack.replace("id: 1", "id: 2")), dict(changes=dict(f=["stack"])))

    def test_embedded_modules(self):
        for marker, expected in (("|", "a\n"), ("|2-", "a"), ("|+2", "a\n\n")):
            text = f"\ufeff--- {marker} # comment\n  a\n\n...\n"
            self.assertEqual(self.mir_text("pr-modules", text), dict(modules=[expected]))
            strict = self.mir_text("modules", text)
            if marker == "|":
                self.assertEqual(strict, dict(modules=["a\n\n"]))
            else:
                self.assertIn("error", strict)
        for bad in ("--- >\n  a", "--- |2\n a", "--- |\n  a\n  \tb", "--- |\n\n..."):
            self.assertIn("error", self.mir_text("pr-modules", bad))

    def test_debug_snapshot(self):
        module = "--- |\n  # Machine code for function hidden: IsSSA\n...\n"
        frame = "# Machine code for function f: IsSSA\nbb.0:\n  RET\n# End machine code for function f.\n"
        self.assertEqual(self.mir_text("snapshot", module), dict(names=[]))
        self.assertEqual(self.mir_text("snapshot", module + frame), dict(names=["f"]))
        self.assertEqual(self.mir_text("machine-lines", module + frame)["lines"], ["--- |", "...", *frame.split("\n")])
        for bad in (frame + frame, frame + module, frame.replace("f.", "g."),
                    frame.replace("bb.0:", "*** IR Dump Before X ***\nbb.0:"),
                    "---\nname: f\nbody: |\n  bb.0:\n  # End machine code for function f.\n"):
            self.assertEqual(self.mir_text("snapshot", bad), dict(error="ambiguous machine dump"))

    def test_snapshot_stages(self):
        def stages(cut, *flags, forward=True, banked=False):
            request = dict(cut=cut, forward=forward, banked=banked, properties=flags)
            output = subprocess.check_output([BIN / "gmir-native", "mir-text", "stages", ""],
                                             input=json.dumps(request).encode(), timeout=10)
            return json.loads(output)["stages"]

        generic = dict(isSSA=True, failedISel=False, legalized=False, regBankSelected=False, selected=False)
        legal = dict(generic, legalized=True)
        bank = dict(legal, regBankSelected=True)
        selected = dict(bank, selected=True)
        self.assertEqual(stages("dump", generic, legal, bank, selected), [0, 1, 2, 3])
        self.assertEqual(stages("dump", {}, dict(generic, isSSA=1), dict(generic, regBankSelected=True),
                                dict(bank, failedISel=True), dict(legal, selected=True)), [None] * 5)
        self.assertEqual(stages("after-amdgpu-reg-bank-select", legal, bank, selected), [None, 2, None])
        self.assertEqual(stages("-passes=legalizer,combiner", generic, legal), [None, 1])
        self.assertEqual(stages("-run-pass=instruction-select", bank, selected), [None, 3])
        self.assertEqual(stages("dump", {}, generic, bank, forward=False), [0, 0, None])
        self.assertEqual(stages("dump", {}, bank, forward=False, banked=True), [None, 2])
        self.assertEqual(stages("after-instruction-select", bank, selected, forward=False), [None, 3])
        self.assertEqual(stages("after-localizer", generic, legal, forward=False), [0, None])
        self.assertEqual(stages("after-legalizer", generic, legal, forward=False), [None, 1])

    def test_snapshot_profiles(self):
        def parse(arch, *args):
            return json.loads(run("gmir-native", "run-options", "snapshot-mir", arch,
                                  "llc", *args, "%s", "-o", "-"))

        flags = ["--passes", "require<live-intervals>,two-address-instruction", "-verify-each"]
        self.assertEqual(parse("", *flags), {"needsTriple": True})
        self.assertEqual(parse("amdgcn", *flags)["flags"], flags)
        self.assertIn("error", parse("amdgcn", *flags, "-verify-each"))
        self.assertIn("error", parse("amdgcn", *flags, "-mtriple=arm"))
        self.assertIn("error", parse("amdgcn", *flags, "-load=plugin"))
        self.assertIn("error", parse("amdgcn", "-passes=" + flags[1] + " verify-each"))

    def test_input_kind(self):
        # The kind comes from the content. A replay has no other source, because the evidence states the name of a file.
        body = "body: |\n  bb.0:\n"
        define = "define void @f() {\n  ret void\n}\n"
        for text, kind, mir in (
                ("# RUN: llc %s\n---\nname: f\n" + body + "...\n", "mir", True),
                ("name: f\n" + body, "mir", True),
                ("\ufeffname: f\n" + body, "mir", True),
                # LLVM reads a YAML stream, so the key `name` has many forms and can be at each position.
                ("tracksRegLiveness: true\nname: f\n" + body, "mir", True),
                ('"name": f\n' + body, "mir", True),
                ("name : f\n" + body, "mir", True),
                ('{name: f, body: "bb.0:\\n"}\n', "mir", True),
                ("%YAML 1.2\n---\nname: f\n" + body, "mir", True),
                # LLVM skips an empty document.
                ("---\n...\n---\nname: f\n" + body, "mir", True),
                ("--- |\n  " + define.replace("\n", "\n  ") + "\n...\n", "mir", True),
                ("; RUN: llc %s\n" + define, "ir", False),
                # A label in a function is not a key.
                ("; name: f\n" + define.replace("  ret", "name:\n  ret"), "ir", False),
                ('target triple = "aarch64"\n', "ir", False),
                ("@name = global i32 0\n", "ir", False),
                ("", "empty", True), ("# RUN: llc %s\n", "empty", True), ("; RUN: llc %s\n", "empty", False),
                # LLVM needs a name, so it accepts neither text.
                ("tracksRegLiveness: true\n" + body, "neither", True), ("some text\n", "neither", True)):
            with self.subTest(text=text):
                result = subprocess.check_output([BIN / "gmir-native", "run-text", "kind"], input=text.encode(), timeout=10)
                self.assertEqual(json.loads(result), dict(kind=kind, readAsMIR=mir))

    def test_pass_run_discovery(self):
        path = self.root / "runs.mir"
        source = Path(__file__).with_name("expectation.mir").read_text()
        line, body = source.split("\n", 1)
        command = line.removeprefix("# RUN: ").replace("regbankselect", "reg-bank-select")
        commands = [command, command.replace("llc ", "llc\t"), command]
        path.write_text("".join(f"# RUN: {cmd}\n" for cmd in commands) + body, encoding="utf-8-sig")
        out = self.root / "evidence"
        result = json.loads(run("gmir-native", "pass", path, "--diff-only", "--output", out))
        self.assertEqual(len(result["runs"]), len(commands))
        for index, cmd in enumerate(commands):
            request = out / f"run-{index}" / "request.json"
            self.assertEqual(json.loads(request.read_bytes())["run"], cmd)
        run("gmir-native", "replay", "--strict", "--evidence", out)
        request = out / "run-1" / "request.json"
        request.write_bytes(request.read_bytes().replace(b"llc\\t", b"llc "))
        run("gmir-native", "replay", "--strict", "--evidence", out, ok=False)

    def test_remark_capture(self):
        base = "llc -mtriple=aarch64 -global-isel %s -o - "
        for index, redirect in enumerate(("2> %t", "2>%t", "2> %t.err", "2>&1")):
            out = self.root / str(index)
            command = base + "-pass-remarks-missed='gisel*' " + redirect + " | FileCheck %s"
            run("gmir-native", "pass", REAL / "legalize-i8.ll", "--pass", "legalizer",
                "--run", command, "--diff-only", "--output", out)
            self.assertEqual(json.loads((out / "request.json").read_bytes())["run"], command)
            header = next(unpack(out / "input.run"))
            self.assertEqual(header["argv"], ["-mtriple=aarch64", "-global-isel",
                                             "-pass-remarks-missed=gisel*", "input.ll", "-o", "-"])
            run("gmir-native", "replay", "--strict", "--evidence", out)
        for bad in ("2> file", "2>%t/extra", "2> %t 2>&1", "2>", "-pass-remarks-missed='.*'",
                    "-pass-remarks-missed='gisel*", "-pass-remarks-missed=gisel*;echo"):
            error = self.diagnostic("gmir-native", "pass", REAL / "legalize-i8.ll",
                                    "--pass", "legalizer", "--run", base + bad, "--diff-only")
            self.assertEqual(error["code"], "INVALID_REQUEST")

    def test_legalizer_properties(self):
        # Reduced from AMDGPU/GlobalISel/legalize-sextload-global.mir.
        path = self.root / "loads.mir"
        path.write_text("""# RUN: llc -mtriple=amdgpu8.03-amd-amdhsa -run-pass=legalizer -global-isel-abort=2 -o - %s
---
name: scalar
body: |
  bb.0:
    liveins: $vgpr0_vgpr1
    %0:_(p1) = COPY $vgpr0_vgpr1
    %1:_(i64) = G_SEXTLOAD %0 :: (load (s8), addrspace 1)
    $vgpr0_vgpr1 = COPY %1
...
---
name: failed
body: |
  bb.0:
    liveins: $vgpr0_vgpr1
    %0:_(p1) = COPY $vgpr0_vgpr1
    %1:_(<2 x i32>) = G_SEXTLOAD %0 :: (load (<2 x s16>), addrspace 1)
    $vgpr0_vgpr1 = COPY %1
...
""")
        out = self.root / "evidence"
        run("gmir-native", "pass", path, "--pass", "legalizer", "--diff-only", "--output", out)
        sides = [frame["side"]["facts"] for frame in unpack(out / "input.run") if "side" in frame]
        self.assertIn("NoPHIs", sides[0]["properties"])
        self.assertNotIn("NoPHIs", sides[1]["properties"])
        self.assertIn("FailedISel", sides[3]["properties"])
        self.assertEqual(json.loads((out / "binding-0.json").read_bytes())["kind"], "Memory")
        self.assertEqual(json.loads((out / "binding-1.json").read_bytes())["kind"], "UNSUPPORTED")
        run("gmir-native", "replay", "--strict", "--evidence", out)

    def test_no_phis_transition(self):
        left, right = self.root / "old.mir", self.root / "new.mir"
        source = single_output()
        right.write_text(source.replace("body:", "legalized: true\nnoPhis: false\nbody:"))
        for legalized, no_phis, kind in (("false", "false", "NO_GMIR_CHANGE"),
                                         ("false", "true", "Rule"), ("true", "true", "Rule")):
            left.write_text(source.replace("body:", f"legalized: {legalized}\nnoPhis: {no_phis}\nbody:"))
            out = self.root / f"{legalized}-{no_phis}"
            run("gmir-native", "diff", left, right, "--forward", "--diff-only", "--output", out)
            self.assertEqual(json.loads((out / "binding-0.json").read_bytes())["kind"], kind)
            run("gmir-native", "replay", "--strict", "--evidence", out)

    def test_register_bank_selection(self):
        # Reduced from AMDGPU/GlobalISel/regbankselect-smin.mir.
        source = """--- |
  target triple = "amdgpu9.00"
  define void @min() { ret void }
...
---
name: min
legalized: true
body: |
  bb.0:
    liveins: $sgpr0, $vgpr0
    %0:_(s32) = COPY $sgpr0
    %1:_(s32) = COPY $vgpr0
    %2:_(s32) = G_SMIN %0, %1
    $vgpr0 = COPY %2
...
"""
        target = (source.replace("body:", "regBankSelected: true\nbody:")
                  .replace("%0:_", "%0:sgpr").replace(":_", ":vgpr"))
        left, right = self.root / "before.mir", self.root / "after.mir"
        for i, (before, after, reason) in enumerate((
            (source, target, None),
            (source, target.replace("%1:vgpr", "%1:sgpr"), "lane-varying input to scalar bank"),
            (source, target.replace("%2:vgpr", "%2:sgpr"), "lane-varying input to scalar bank"),
            (source.replace("$vgpr0 = COPY", "$sgpr0 = COPY"),
             target.replace("$vgpr0 = COPY", "$sgpr0 = COPY"),
             "the uniform register SGPR0 gets a value that can be different in each lane: it depends on VGPR0"),
            (target, source, "the two sides have different machine function properties"),
            (source.replace("legalized: true", "legalized: false"), target, "the two sides have different machine function properties"),
        )):
            with self.subTest(case=i):
                left.write_text(before)
                right.write_text(after)
                out = self.root / str(i)
                run("gmir-native", "diff", left, right, "--forward", "--diff-only", "--output", out)
                binding = json.loads((out / "binding-0.json").read_bytes())
                if reason:
                    self.assertEqual(binding, {"kind": "UNSUPPORTED", "reason": reason})
                else:
                    self.assertEqual(binding["kind"], "Rule")
                    self.assertEqual(binding["exit"], "VGPR0")
                    self.assertEqual(binding["entry"], [["SGPR0", 0], ["VGPR0", 1]])
                    run("gmir-native", "replay", "--strict", "--evidence", out)

        left.write_text(source)
        right.write_text(target.replace("%2:vgpr", "%2:_"))
        error = self.diagnostic("gmir-native", "diff", left, right, "--forward", "--diff-only")
        self.assertIn("Generic virtual register must have a bank", error["stderr"])

    def test_combiner_selectors(self):
        option = "-aarch64prelegalizercombiner-"
        out = self.root / "copy"
        result = json.loads(run("gmir-native", "pass", REAL / "prelegalizercombiner-copy-prop-disabled.mir",
                                "--diff-only", "--output", out))
        self.assertEqual(result["counts"], {"GMIR_CHANGE": 3, "NO_GMIR_CHANGE": 2})
        runs = result["runs"]
        self.assertEqual([r["unchangedFunctions"] for r in runs], [[], ["test_copy"], ["test_copy"], [], []])
        for row, suffix in zip(runs[1:], ("disable-rule=19", "disable-rule=*",
                                         "disable-rule=*,!19", "only-enable-rule=19"), strict=True):
            self.assertIn(option + suffix, row["native"]["argv"])
        run("gmir-native", "replay", "--strict", "--evidence", out)

        path = REAL / "prelegalizer-combiner-addo-zero.mir"
        out = self.root / "add"
        result = json.loads(run("gmir-native", "pass", path, "--diff-only", "--output", out))
        self.assertIn(option + "only-enable-rule=310,311", result["runs"][0]["native"]["argv"])
        request = out / "request.json"
        self.assertIn('"match_addos_saddo,match_addos_uaddo"', json.loads(request.read_text())["run"])
        replay = ("gmir-native", "replay", "--strict", "--evidence", out)
        run(*replay)
        request.write_text(request.read_text().replace("match_addos_saddo", "copy_prop"))
        run(*replay, ok=False)
        base = "llc -run-pass=aarch64-prelegalizer-combiner %s "
        for suffix in ("only-enable-rule=not_a_rule", "only-enable-rule=19",
                       "only-enable-rule=copy_prop,", "only-enable-rule=!copy_prop",
                       "disable-rule='copy_prop", "disable-rule=*,!!copy_prop",
                       "disable-rule=copy_prop;echo", "disable-rule=@file",
                       "only-enable-rule=copy_prop*"):
            error = self.diagnostic("gmir-native", "pass", path, "--run", base + option + suffix,
                                    "--diff-only")
            self.assertEqual(error["code"], "INVALID_REQUEST")
        wrong = "-aarch64postlegalizercombiner-only-enable-rule=copy_prop"
        error = self.diagnostic("gmir-native", "pass", path, "--run", base + wrong, "--diff-only")
        self.assertEqual(error["code"], "INVALID_REQUEST")

    def test_riscv_combiner_pass_managers(self):
        path = self.root / "copy.mir"
        path.write_text("""---
name: propagate
body: |
  bb.0:
    liveins: $x10
    %0:_(s64) = COPY $x10
    %1:_(s64) = COPY %0
    $x10 = COPY %1(s64)
    PseudoRET implicit $x10
...
""")
        option = "-riscvprelegalizercombiner-only-enable-rule"
        for manager, stage, other in (("-run-pass", "prelegalizer", "pre-legalizer"),
                                      ("-passes", "pre-legalizer", "prelegalizer")):
            pipeline = f"{manager}=riscv-{stage}-combiner"
            command = f"llc -{option} copy_prop {pipeline} -mtriple riscv64 %s -o -"
            out = self.root / manager
            result = json.loads(run("gmir-native", "pass", path, "--run", command,
                                    "--diff-only", "--output", out))
            self.assertEqual(result["counts"], {"GMIR_CHANGE": 1})
            self.assertEqual(result["runs"][0]["native"]["argv"][:2], [option + "=19", pipeline])
            run("gmir-native", "replay", "--strict", "--evidence", out)
            for bad in (command.replace(pipeline, f"{manager}=riscv-{other}-combiner"),
                        command.replace("riscv64", "aarch64"),
                        command + " -mtriple=riscv32"):
                error = self.diagnostic("gmir-native", "pass", path, "--run", bad, "--diff-only")
                self.assertEqual(error["code"], "INVALID_REQUEST")

    def test_amdgpu_combiner_filter_scope(self):
        pipeline = "-run-pass=amdgpu-postlegalizer-combiner"
        target = "-mtriple=amdgcn"
        option = "-amdgpupostlegalizercombiner-only-enable-rule="
        pair = "simplify_demanded_bits,intrinsic_demanded_bits"

        def check(mode, rule, arch=target):
            return json.loads(run("gmir-native", "check-combiner", mode, pipeline, arch, option + rule))

        for mode in ("import", "expectation"):
            self.assertEqual(check(mode, pair), "")
            self.assertTrue(check(mode, pair, "amdgcn"))
            self.assertTrue(check(mode, pair, "-mtriple=aarch64"))
            self.assertTrue(check(mode, "copy_prop", "-mtriple=aarch64"))
            for bad in ("anonymous_55861", "358", "intrinsic_demanded_bits"):
                self.assertTrue(check(mode, bad))
        self.assertTrue(check("replay", pair))
        path = self.root / "expectation.mir"
        template = Path(__file__).with_name("expectation.mir").read_text()
        selector = f'--{option[1:-1]} "{pair}"'
        path.write_text(template.replace("-run-pass=regbankselect", f"{selector} {pipeline}"))
        out = self.root / "endpoint"
        result = json.loads(run("gmir-native", "verify", "--mir-checks", path, "--diff-only", "--output", out))
        self.assertEqual(result["runs"][0]["fileCheck"], "passed")
        for side in ("input.run", "right.run"):
            argv = next(unpack(out / side))["argv"]
            self.assertIn("-run-pass=none", argv)
            self.assertFalse(any("combiner" in arg for arg in argv))
        run("gmir-native", "replay", "--strict", "--evidence", out)
        error = self.diagnostic("gmir-native", "pass", path, "--diff-only")
        self.assertEqual(error["code"], "INVALID_REQUEST")

    def test_pipeline_selectors(self):
        out = self.root / "lower"
        result = json.loads(run("gmir-native", "pass", REAL / "postlegalizer-lowering-shuf-to-ins.mir",
                                "--diff-only", "--output", out))
        self.assertEqual(result["counts"], {"GMIR_CHANGE": 18})
        for row in result["runs"]:
            self.assertIn("-aarch64postlegalizerlowering-only-enable-rule=7", row["native"]["argv"])
        run("gmir-native", "replay", "--strict", "--evidence", out)

        source = REAL / "combine-ctlz-cttz-zero-poison-disable-rule.ll"
        out = self.root / "pipeline"
        result = json.loads(run("gmir-native", "pass", source, "--pass", "amdgpu-prelegalizer-combiner",
                                "--diff-only", "--output", out))
        self.assertEqual(result["counts"], {"NO_GMIR_CHANGE": 5})
        for stage in ("pre", "post"):
            self.assertIn(f"-amdgpu{stage}legalizercombiner-disable-rule=321,322",
                          result["runs"][0]["native"]["argv"])
        run("gmir-native", "replay", "--strict", "--evidence", out)
        result = json.loads(run("gmir-native", "review", source, "--base-llc", "/bin/false",
                                "--head-llc", "/bin/false", "--diff-only"))
        self.assertEqual(result["counts"], {"UNSUPPORTED": 1})
        self.assertEqual(result["review"]["skipped"][0]["reason"], "unsupported combiner rule or pass")

    def test_quoted_machine_pipeline(self):
        path = self.root / "bank.mir"
        path.write_text("""---
name: transfer
legalized: true
body: |
  bb.0:
    liveins: $sgpr0
    %0:_(i32) = COPY $sgpr0
    %1:_(i64) = G_ANYEXT %0
...
""")
        passes = "amdgpu-reg-bank-select,amdgpu-reg-bank-legalize"
        base = "llc -mtriple=amdgpu8.03 -run-pass"
        cases = (
            ("-run-pass", f'="{passes}"', ["-regbankselect-fast", "-amdgpu-enable-delay-alu=0"]),
            ("-run-pass", f"\t'{passes}'", ["-regbankselect-greedy", "-amdgpu-enable-delay-alu=1"]),
            ("-passes", f"='{passes}'", ["-verify-each", "-amdgpu-mfma-vgpr-form=0"]),
        )
        for index, (key, option, flags) in enumerate(cases):
            out = self.root / str(index)
            command = f"llc -mtriple=amdgpu8.03 {key}{option} {' '.join(flags)} -o - %s | FileCheck %s"
            result = json.loads(run("gmir-native", "pass", path, "--run", command,
                                    "--diff-only", "--output", out))
            self.assertEqual(json.loads((out / "request.json").read_bytes())["run"], command)
            header = result["runs"][0]["native"]
            self.assertEqual(header["passes"], passes)
            self.assertEqual(header["argv"], ["-mtriple=amdgpu8.03", key + "=" + passes, *flags,
                                             "input.mir", "-o", "-"])
            pairs = json.loads((out / "machine.json").read_bytes())["pairs"]
            self.assertEqual([p["canon"] for p in pairs], passes.split(","))
            self.assertEqual({p["pm"] for p in pairs}, {"new" if key == "-passes" else "legacy"})
            self.assertFalse((out / "old.mir").exists())
            self.assertFalse((out / "new.mir").exists())
            self.assertEqual([p["fn"] for p in pairs], ["transfer", "transfer"])
            self.assertEqual(result["summary"]["discovered"], 2)
            run("gmir-native", "replay", "--strict", "--evidence", out)
            req = out / "request.json"
            req.write_text(req.read_text().replace(passes, passes.split(",")[0], 1))
            run("gmir-native", "replay", "--strict", "--evidence", out, ok=False)
        for suffix in ('="legalizer', "='legalizer\"", "='legalizer;echo'", '=""',
                       '="legalizer" -run-pass=legalizer', '="instruction-select"',
                       '=legalizer -regbankselect-fast=1', '=legalizer -amdgpu-mfma-vgpr-form=2',
                       '=legalizer -amdgpu-enable-delay-alu=2'):
            error = self.diagnostic("gmir-native", "pass", path, "--pass", "legalizer",
                                    "--run", base + suffix + " %s", "--diff-only")
            self.assertEqual(error["code"], "INVALID_REQUEST")

    def test_missing_or_bad_selector(self):
        for option in ["no-such-pass", "legalizer,legalizer"]:
            run("gmir-native", "pass", REAL / "legalize-i8.ll", "--pass", option, "--diff-only", ok=False)
        run("gmir-native", "pass", REAL / "legalize-i8.ll", "--pass", "legalizer", "--diff-only",
            "--run", "llc -global-isel -o unwanted %s", ok=False)
        run("gmir-native", "pass", REAL / "legalize-i8.ll", "--capture", "paired", ok=False)

    def test_resealed_events(self):
        src = REAL / "i8.run"
        out = self.root / "modified.run"
        events = list(unpack(src))
        reseal(out, events)
        self.assertEqual(src.read_bytes(), out.read_bytes())
        begin = next(i for i, e in enumerate(events) if "side" in e)
        end = next(i for i, e in enumerate(events) if e["phase"] == "exit" and "side" in e)
        for k, field, value in [(begin, "occurrence", 2), (begin, "parent", 99),
                                (end, "fn", "other"), (end, "pm", "new"),
                                (end, "invocation", 1), (end, "number", 999)]:
            with self.subTest(field=field):
                changed = events.copy()
                changed[k] = dict(events[k], **{field: value})
                reseal(out, changed)
                run("mir", "info", out, ok=False)
        for middle in ([], [events[begin]] * 2, [events[end], events[begin]]):
            reseal(out, events[:begin] + middle + events[begin+1:])
            run("mir", "info", out, ok=False)

    def test_resealed_snapshot(self):
        out = self.root / "evidence"
        run("gmir-native", "pass", REAL / "legalize-i8.ll", "--pass", "legalizer", "--diff-only",
            "--output", out)
        path = out / "input.run"
        events = list(unpack(path))
        side = next(x["side"] for x in events if "side" in x)
        side["facts"]["mi"][0]["flags"] ^= 1
        reseal(path, events)
        # Self-consistent structural analysis cannot attest the source.
        report = out / "machine.json"
        report.write_bytes(run("mir", "analyze", path))
        run("mir-check", "check", path, report)
        check = subprocess.run([BIN / "gmir-native", "replay", "--strict", "--evidence", out],
                               capture_output=True, timeout=90)
        self.assertNotEqual(check.returncode, 0)
        self.assertIn(b"endpoint replay mismatch", check.stderr)

    def test_single_read_list(self):
        left, right = self.root / "a.mir", self.root / "b.mir"
        split = "%1:_(i64) = G_ZEXT %0\n%5:_(i32), %6:_(i32) = G_UNMERGE_VALUES %1"
        for path, result in ((left, "%5"), (right, "%6")):
            path.write_text(fixture(split).replace("    $w1 = COPY %6(i32)\n", "")
                            .replace(", implicit $w1", "").replace("COPY %5", "COPY " + result))
        out = self.root / "out"
        run("gmir-native", "diff", left, right, "--diff-only", "--output", out)
        binding = json.loads((out / "binding-0.json").read_text())
        for program in binding["programs"]:
            parts = [inst for inst in program["insts"] if inst[3] == "G_UNMERGE_VALUES"]
            self.assertEqual([inst[4:] for inst in parts],
                             [[[["read", 64, 1]], slot] for slot in (0, 1)])
        run("gmir-native", "replay", "--strict", "--evidence", out)

    def test_import_identity(self):
        left, right = self.root / "a.mir", self.root / "b.mir"
        left.write_text(fixture(OLD))
        right.write_text(left.read_text())
        for k in range(2):
            with self.subTest(explicit=k):
                if k:
                    right.write_text(left.read_text().replace('  target triple',
                                     '  source_filename = "other.ll"\n  target triple'))
                out = self.root / f"out{k}"
                result = json.loads(run("gmir-native", "diff", left, right, "--diff-only",
                                        "--output", out))
                self.assertEqual(result["counts"],
                                 {"GMIR_CHANGE" if k else "NO_GMIR_CHANGE": 1})
                run("gmir-native", "replay", "--strict", "--evidence", out)

    def test_strict_evidence(self):
        out = self.root / "evidence"
        args = ["replay", "--strict", "--evidence", out]
        run("gmir-native", "pass", REAL / "legalize-i8.ll", "--pass", "legalizer", "--diff-only",
            "--output", out)
        run("gmir-native", *args)
        for name in ("request.json", "input.ll", "input.run", "machine.json", "binding-1.json",
                     "report.json", "new.mir"):
            with self.subTest(name=name):
                file = out / name
                data = file.read_bytes()
                file.write_bytes(data[:-2])
                run("gmir-native", *args, ok=False)
                file.write_bytes(data)
        extra = out / "extra.json"
        extra.write_text("{}")
        run("gmir-native", *args, ok=False)
        extra.unlink()
        extra.symlink_to(out / "report.json")
        run("gmir-native", *args, ok=False)
        extra.unlink()
        run("gmir-native", *args)

    def test_mir_file_layout(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        prefix = b"--- |\r\n  ; IR\r\n...\r\n"
        anon = b"---\r\nname: ''\r\n...\r\n"
        named = b"---\r\nname: '#0'\r\n...\r\n"
        old.write_bytes(prefix + anon * 2 + named)
        new.write_bytes(prefix + named + anon + anon[:-5] + b"body: |\r\n  bb.0:\r\n...")
        empty = self.root / "module.mir"
        empty.write_bytes(prefix)
        for a, b in ((old, new), (new, old), (new, new), (empty, new), (new, empty)):
            data = run("mir", "diff-mir", a, b)
            delta.write_bytes(data)
            edits = json.loads(data)["edits"]
            if a == b:
                self.assertEqual(edits, [])
            elif empty in (a, b):
                self.assertIn(["functions", "##0"], [e["path"] for e in edits])
            else:
                self.assertIn(["functions", "#1", "body"], [e["path"] for e in edits])
                self.assertFalse(any("name" in e["path"] for e in edits))
            self.assertEqual(run("mir-check", "apply-mir", a, delta), b.read_bytes())

    def test_mir_empty_documents(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        # LLVM skips empty documents even before the optional IR module.
        old.write_text("# preamble\n...\n" + fixture(OLD))
        new.write_text("---\n...\n" + fixture(PAIRED).replace("...\n---", "...\n---\n...\n---"))
        delta.write_bytes(run("mir", "diff-mir", old, new))
        self.assertEqual(run("mir-check", "apply-mir", old, delta), new.read_bytes())
        new.write_text("---\n[invalid]\n...\n" + fixture(PAIRED))
        error = self.diagnostic("mir", "diff-mir", old, new)
        self.assertEqual(error["reason"], "expected a machine function mapping")

    def test_mir_file_fields(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        old.write_text(fixture(OLD))
        new.write_text(fixture(OLD).replace("tracksRegLiveness: true", "tracksRegLiveness: false")
                       .replace("G_ADD", "G_SUB", 1).replace("  define", "  ; comment\n  define"))
        delta.write_bytes(run("mir", "diff-mir", old, new))
        paths = [e["path"] for e in json.loads(delta.read_bytes())["edits"]]
        self.assertEqual([p for p in paths if p[0] == "functions"],
                         [["functions", "test", "body", 5],
                          ["functions", "test", "tracksRegLiveness", 0]])
        self.assertIn(["prefix", 2], paths)
        wanted = new.read_bytes()
        new.unlink()
        self.assertEqual(run("mir-check", "apply-mir", old, delta), wanted)
        error = self.diagnostic("mir-check", "check-mir", old, delta, new)
        self.assertEqual((error["stage"], error["side"]), ("check-mir", "new"))

    def test_mir_file_endpoint(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        old.write_text(fixture(OLD))
        new.write_text(fixture(PAIRED))
        delta.write_bytes(run("mir", "diff-mir", old, new))
        run("mir-check", "check-mir", old, delta, new)
        wanted = new.read_bytes()
        for other in (wanted.replace(b"G_SUB", b"G_ADD"), wanted[:-1], wanted + b"\n"):
            new.write_bytes(other)
            error = self.diagnostic("mir-check", "check-mir", old, delta, new)
            self.assertEqual(error["code"], "MIR_ENDPOINT_MISMATCH")
            i = next((j for j, (x, y) in enumerate(zip(wanted, other)) if x != y),
                     min(len(wanted), len(other)))
            self.assertEqual((error["offset"], error["line"]), (i, other[:i].count(b"\n") + 1))
            if len(other) == len(wanted):
                self.assertEqual((error["function"], error["field"], error["block"]),
                                 ("test", "body", "bb.0"))
            self.assertEqual(error["expectedByte"], other[i] if i < len(other) else None)
            self.assertEqual(error["rebuiltByte"], wanted[i] if i < len(wanted) else None)

    def test_mir_file_mismatch_paths(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        for newline in (b"\n", b"\r\n"):
            data = fixture(OLD).encode().replace(b"\n", newline)
            old.write_bytes(data)
            delta.write_bytes(run("mir", "diff-mir", old, old))
            for token, path in ((b"--- |", ["prefix", 0]),
                                (b"  target", ["prefix", 1]),
                                (b"name:", ["functions", "test", "name", 0]),
                                (b"body:", ["functions", "test", "body", 0]),
                                (b"  bb.0", ["functions", "test", "body", 1]),
                                (b"G_ADD", ["functions", "test", "body", 5]),
                                (b"...", ["order", 0, 2])):
                start = data.rindex(token) if token == b"..." else data.index(token)
                for suffix in (b"", b"X" + data[start+1:]):
                    with self.subTest(newline=newline, token=token, truncated=not suffix):
                        new.write_bytes(data[:start] + suffix)
                        error = self.diagnostic("mir-check", "check-mir", old, delta, new)
                        self.assertEqual(error["offset"], start)
                        self.assertEqual(error["rebuiltPath"], path)
                        if token in (b"--- |", b"..."):
                            self.assertIsNone(error["field"])
                            self.assertNotIn("path", error)
            new.write_bytes(data + b"extra")
            error = self.diagnostic("mir-check", "check-mir", old, delta, new)
            self.assertIsNone(error["rebuiltPath"])

    def test_mir_file_error_context(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        old.write_text(fixture(OLD))
        delta.write_bytes(run("mir", "diff-mir", old, old))
        for token, field, block in ((b"true", "tracksRegLiveness", None),
                                    (b"G_ADD", "body", "bb.0")):
            for bad in (b"wrong", b"\xff"):
                new.write_bytes(old.read_bytes().replace(token, bad, 1))
                if bad == b"\xff":
                    error = self.diagnostic("mir", "diff-mir", old, new)
                else:
                    error = self.diagnostic("mir-check", "check-mir", old, delta, new)
                self.assertEqual(error["offset"], old.read_bytes().index(token))
                self.assertEqual((error["function"], error["field"], error.get("block")),
                                 ("test", field, block))

    def test_mir_file_damaged_header(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        original = fixture(OLD).encode()
        old.write_bytes(original)
        delta.write_bytes(run("mir", "diff-mir", old, old))
        for key in (b"tracksRegLiveness", b"body"):
            for token, field in ((key + b" ", key.decode()), (key + b"\xff", None),
                                 (key[:-1] + b"\xff:", None)):
                with self.subTest(token=token):
                    new.write_bytes(original.replace(key + b":", token))
                    errors = [self.diagnostic("mir-check", "check-mir", old, delta, new)]
                    if field is None:
                        errors.append(self.diagnostic("mir", "diff-mir", old, new))
                    for error in errors:
                        self.assertEqual((error["function"], error["field"]), ("test", field))
                        self.assertEqual(error.get("path"),
                                         ["functions", "test", field, 0] if field else None)
                        self.assertNotIn("block", error)

    def test_mir_file_yaml_lookahead(self):
        old, new = self.root / "old.mir", self.root / "new.mir"
        old.write_text(fixture(OLD))
        for newline in (b"\n", b"\r\n"):
            for value in (b"true", b"[]", b"\n  - { id: 0 }", b"\n  stackSize: 0"):
                for broken in (b"@body:", b"[body:", b"*body:", b'"body:', b" body:", b"\tbody:"):
                    with self.subTest(newline=newline, value=value, broken=broken):
                        text = (b"---\nname: f\nfield: " + value + b"\n # note\n"
                                + broken + b" |\n  bb.0:\n...\n")
                        new.write_bytes(text.replace(b"\n", newline))
                        error = self.diagnostic("mir", "diff-mir", old, new)
                        self.assertEqual((error["code"], error["function"]), ("INVALID_MIR_FILE", "f"))
                        self.assertIsNone(error["field"])
                        self.assertNotIn("fieldOffset", error)
                        self.assertNotIn("fieldLine", error)
                        self.assertNotIn("path", error)

            for value in (b"]", b"}", b"[", b"{", b"\n  - { id: ["):
                with self.subTest(newline=newline, value=value):
                    text = b"---\nname: f\nregisters: " + value + b"\nliveins: []\n...\n"
                    new.write_bytes(text.replace(b"\n", newline))
                    error = self.diagnostic("mir", "diff-mir", old, new)
                    self.assertEqual(error["path"], ["functions", "f", "registers"])
                    self.assertEqual(error["fieldLine"], 3)

    def test_mir_file_name_lookahead(self):
        old, new = self.root / "old.mir", self.root / "new.mir"
        old.write_text(fixture(OLD))
        for scalar, name in (("main", "main"), ("''", "#1"), ("'#0'", "##0"),
                             (r'"two\nlines"', "two\nlines")):
            for broken in (" alignment:", "  alignment:", "\tvalues:", "@values:", "[values:"):
                with self.subTest(scalar=scalar, broken=broken):
                    text = f"---\nname: ''\n...\n---\nname: {scalar}\n{broken} 4\n...\n"
                    new.write_bytes(text.replace("\n", "\r\n").encode())
                    error = self.diagnostic("mir", "diff-mir", old, new)
                    self.assertEqual((error["code"], error["function"]), ("INVALID_MIR_FILE", name))
                    self.assertEqual((error["line"], error["sourceLine"]), (6, broken + " 4"))
                    self.assertIsNone(error["field"])
                    self.assertNotIn("fieldOffset", error)
                    self.assertNotIn("path", error)

    def test_mir_file_quoted_names(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        for scalar, name in ((r'"\x01-[MyFunction Name:]"', "\x01-[MyFunction Name:]"),
                             ("'it''s a function' # comment", "it's a function"),
                             ("'#0'", "##0"),
                             (r'"two\nlines"', "two\nlines")):
            with self.subTest(scalar=scalar):
                text = fixture(OLD).replace("name: test", "name: " + scalar)
                old.write_text(text)
                new.write_text(text.replace("G_ADD", "G_SUB", 1))
                data = run("mir", "diff-mir", old, new)
                delta.write_bytes(data)
                path = json.loads(data)["edits"][0]["path"]
                self.assertEqual(path[1], name)
                error = self.diagnostic("mir-check", "check-mir", old, delta, old)
                self.assertEqual(error["path"], path)
                self.assertEqual((error["function"], error["field"]), (name, "body"))
                new.write_bytes(text.encode().replace(b"G_ADD", b"\xff", 1))
                error = self.diagnostic("mir", "diff-mir", old, new)
                self.assertEqual(error["function"], name)
                self.assertEqual(error["path"], path)

        # A second error in the name must not obscure the original failure.
        new.write_bytes(b'---\nname: "unterminated\nbody: |\n  \xff\n')
        error = self.diagnostic("mir", "diff-mir", old, new)
        self.assertEqual((error["reason"], error["line"]), ("invalid UTF-8", 4))
        self.assertIsNone(error["function"])

    def test_mir_file_usage(self):
        for command, args in (("diff-mir", ["old"]), ("apply-mir", []),
                              ("check-mir", ["old", "delta"])):
            error = self.diagnostic("mir" if command == "diff-mir" else "mir-check",
                                    command, *args)
            self.assertEqual((error["code"], error["command"]), ("INVALID_ARGUMENTS", command))
            self.assertIn(command, error["reason"])

    @unittest.skipUnless(Path("/dev/full").exists(), "requires a failing output device")
    def test_mir_file_write_failure(self):
        old, delta = self.root / "old.mir", self.root / "delta"
        old.write_text(fixture(OLD))
        delta.write_bytes(run("mir", "diff-mir", old, old))
        with open("/dev/full", "wb") as full:
            for tool, cmd, other, side in (("mir", "diff-mir", old, "delta"),
                                           ("mir-check", "apply-mir", delta, "rebuilt")):
                error = self.diagnostic(tool, cmd, old, other, stdout=full)
                self.assertEqual((error["code"], error["command"], error["side"]),
                                 ("OUTPUT_IO", cmd, side))

    def test_mir_file_invalid_layout(self):
        old, delta = self.root / "old.mir", self.root / "delta"
        old.write_text("---\nname: f\nbody: |\n  bb.0:\n...\n")
        # Use the generic differ to produce valid edits and matching digests
        # for an invalid reconstructed MIR layout.
        fields = {"name": ["name: f\n"], "body": ["body: |\n", "  bb.0:\n"]}
        doc = {"format": "MIRFile/v1", "prefix": ["---\n"], "functions": {"f": fields},
               "order": [["f", ["name", "body"], "...\n"]]}
        before, after = self.root / "before", self.root / "after"
        before.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
        for body, index, reason in ((["body: |\n", None], 1, "expected MIR line"),
                                    (["body: |\n  bb.0:\n"], 0, "inconsistent MIR file layout")):
            fields["body"] = body
            after.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            delta.write_bytes(run("mir", "diff", before, after))
            error = self.diagnostic("mir-check", "apply-mir", old, delta)
            self.assertEqual((error["code"], error["side"], error["reason"]),
                             ("INVALID_MIR_LAYOUT", "rebuilt", reason))
            self.assertEqual(error["path"], ["functions", "f", "body", index])

    def test_mir_file_diagnostics(self):
        old, new = self.root / "old.mir", self.root / "new.mir"
        old.write_text(fixture(OLD))
        error = self.diagnostic("mir", "diff-mir", old, new)
        self.assertEqual((error["code"], error["side"]), ("MIR_FILE_IO", "new"))
        self.assertEqual(error["command"], "diff-mir")
        for key in ("function", "field", "offset", "line", "column"):
            self.assertIsNone(error[key])
        for text, line, col, reason in (
                (b"---\nname: f\n'body': |\n  x\nbody: |\n", 5, 1, "duplicate MIR field"),
                (b"---\nname: f\n...\n---\nname: f\n", 5, 1, "duplicate machine function"),
                (b"---\nbody: |\n  x\n", 2, 1, "missing machine function name"),
                (b'---\nname: "\\uD800"\n', 2, 1, "invalid UTF-8 in function name"),
                (b"---\nname   f\nbody: |\n  bb.0:\n", 2, 1, "missing ':'"),
                (b"---\nname: f\nregisters\n", 3, 1, "missing ':'"),
                (b"---\nname: f\nbody: []\n", 3, 1, "expected a scalar MIR body"),
                (b"---\nname: f\nregisters: [\n", 3, 13, "closing ]"),
                (b"---\nname: f\nbody: \xff\n", 3, 7, "invalid UTF-8")):
            with self.subTest(text=text):
                new.write_bytes(text)
                error = self.diagnostic("mir", "diff-mir", old, new)
                self.assertEqual((error["file"], error["side"]), (str(new), "new"))
                self.assertEqual((error["line"], error["column"]), (line, col))
                self.assertEqual(error["offset"], sum(map(len, text.splitlines(True)[:line-1])) + col-1)
                self.assertIn(reason, error["reason"])
                if line == 5:
                    self.assertEqual(error["function"], "f")
                    self.assertEqual(error["sourceLine"], text.splitlines()[4].decode())

    def test_mir_file_json_locations(self):
        old, delta = self.root / "old.mir", self.root / "delta"
        old.write_text(fixture(OLD))
        error = self.diagnostic("mir-check", "apply-mir", old, delta)
        self.assertEqual((error["code"], error["side"]), ("JSON_FILE_IO", "delta"))
        for content, offset in ((b'{"a":\n[', 7), (b'{"a": 2}', 5),
                                (b'{"a":\n?}', 6), (b'{}]', 2), (b'[' * 97, 96),
                                (b'{} ?', 3), (b'{"a":"\xff"}', 6), (b' ', 1),
                                (b'{"a":true,}', 10), (b'{"a" 0}', 5),
                                (b'{"a":\n?', 6), (b'{"a":trueX,', 9),
                                (b'{"a":', 5), (b'{"a":1', 6),
                                (b'{"a":"hi', 8), (b'{"a":"\\z"', 7),
                                (b'{"a":\n\n', 7), (b'{"a":[\r\n', 8),
                                (b'{"a":"\\u1\\u2"}', 9),
                                (b'{"a":"\\u0x00"}', 9), (b'{"a":"\\u12', 10)):
            with self.subTest(content=content):
                delta.write_bytes(content)
                error = self.diagnostic("mir-check", "apply-mir", old, delta)
                self.assertEqual((error["code"], error["file"], error["side"]),
                                 ("INVALID_JSON", str(delta), "delta"))
                self.assertEqual(error["offset"], offset, error)
                prefix = content[:offset]
                self.assertEqual((error["line"], error["column"]),
                                 (prefix.count(b"\n") + 1, offset - prefix.rfind(b"\n")))

    def test_mir_file_edit_bytes(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        old.write_bytes(fixture(OLD).replace("G_ADD", "G_ADD ; café", 1).encode())
        new.write_text(fixture(PAIRED))
        doc = json.loads(run("mir", "diff-mir", old, new))
        edit = doc["edits"][0]
        actual = edit["old"]
        self.assertIn("café", actual)
        for expected in ("", actual[:-1], actual + "x", actual.replace("é", "è")):
            with self.subTest(expected=expected):
                edit["old"] = expected
                delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":"),
                                            ensure_ascii=False))
                error = self.diagnostic("mir-check", "apply-mir", old, delta)
                self.assertEqual((error["edit"], error["path"]), (0, edit["path"]))
                a, b = expected.encode(), actual.encode()
                i = next((j for j, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                self.assertEqual(error["valueOffset"], i)
                start = old.read_bytes().index(b)
                prefix = old.read_bytes()[:start + i]
                self.assertEqual(error["oldOffset"], len(prefix))
                self.assertEqual((error["oldLine"], error["oldColumn"]),
                                 (prefix.count(b"\n") + 1, len(prefix) - prefix.rfind(b"\n")))
                self.assertEqual(error["expectedByte"], a[i] if i < len(a) else None)
                self.assertEqual(error["actualByte"], b[i] if i < len(b) else None)

    def test_mir_file_old_location(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        old.write_bytes(b"--- |\r\n  ; old\r\n...\r\n---\r\nname: f\r\n...\r\n# old\r\n")
        new.write_bytes(old.read_bytes().replace(b"old", b"new"))
        data = run("mir", "diff-mir", old, new)
        for path, line, column in ((["prefix", 1], 2, 5), (["order", 0, 2], 7, 3)):
            with self.subTest(path=path):
                doc = json.loads(data)
                edit = next(e for e in doc["edits"] if e["path"] == path)
                edit["old"] = edit["old"].replace("old", "bad")
                delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
                error = self.diagnostic("mir-check", "check-mir", old, delta, new)
                self.assertEqual((error["oldLine"], error["oldColumn"]), (line, column))
                self.assertEqual(old.read_bytes()[error["oldOffset"]:][:3], b"old")

    def test_mir_file_old_digest(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        text = fixture(OLD).replace("\n", "\r\n")
        for drop in (False, True):
            old.write_bytes(text.encode())
            new.write_bytes((text.split("---\r\nname:")[0] if drop else
                             text.replace("G_ADD", "G_SUB", 1)).encode())
            data = run("mir", "diff-mir", old, new)
            delta.write_bytes(data)
            old.write_bytes(text.replace("G_ADD", "G_AND", 1).encode())
            new.unlink()
            error = self.diagnostic("mir-check", "check-mir", old, delta, new)
            self.assertEqual(error["reason"], "old digest")
            self.assertEqual(error["op"], "drop" if drop else "replace")
            self.assertEqual(error.get("valuePath", error["path"]), ["functions", "test", "body", 5])
            self.assertEqual(error["oldOffset"], old.read_bytes().index(b"ND"))
            self.assertEqual((error["expectedByte"], error["actualByte"]), (ord("D"), ord("N")))
            self.assertNotIn("newFileError", error)

        # Neither the missing path nor an untouched IR line gives us a
        # conflicting old value. Malformed edits must not mask the digest.
        old.write_bytes(text.replace("aarch64", "x86_64").encode())
        doc = json.loads(data)
        for path in (["functions", "missing"], ["order", -1], ["functions", 0], None):
            doc["edits"][0]["path"] = path
            delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            error = self.diagnostic("mir-check", "apply-mir", old, delta)
            self.assertEqual(error["reason"], "old digest")
            self.assertNotIn("edit", error)
            self.assertNotIn("oldOffset", error)

    def test_mir_file_absent_old_path(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        text = fixture(OLD)
        old.write_text(text)
        new.write_text(text.replace("    RET_ReallyLR", "    RET"))
        delta.write_bytes(run("mir", "diff-mir", old, new))
        path = json.loads(delta.read_bytes())["edits"][0]["path"]
        for cut, depth in (("    RET_", 4), ("body:", 3), ("---\nname:", 2)):
            with self.subTest(cut=cut):
                old.write_text(text.split(cut)[0] + ("...\n" if depth > 2 else ""))
                error = self.diagnostic("mir-check", "apply-mir", old, delta)
                self.assertEqual(error["reason"], "old digest")
                self.assertEqual(error["missingOldPath"], path[:depth])
                self.assertEqual(error["function"], "test")
                self.assertEqual(error["field"], "body" if depth > 2 else None)
                self.assertNotIn("edit", error)
                self.assertNotIn("oldOffset", error)

    def test_mir_file_path_errors(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        old.write_text(fixture(OLD))
        new.write_text(fixture(PAIRED))
        data = run("mir", "diff-mir", old, new)
        for path, op, reason, component, size in (
                (["missing", "test", "body", 1], "insert", "missing parent", 0, None),
                (["functions", "test", "missing", 1], "insert", "missing parent", 2, None),
                (["functions", "test", "missing"], "drop", "missing key", 2, None),
                (["functions", "test", "body"], "insert", "overwrite", 2, None),
                (["functions", 3, "body", 1], "insert", "index on non-array", 1, None),
                (["functions", "test", -1], "replace", "expected u32", 2, None),
                (["order", 0, 1, "0"], "drop", "key on non-object", 3, 3),
                (["order", 0, 1, "0", 1], "drop", "key on non-object", 3, 3),
                (["order", 0, 0, 0], "insert", "index on non-array", 3, None),
                (["order", None, 1], "drop", "expected u32", 1, 1),
                (["prefix", 2**32], "insert", "expected u32", 1, 5),
                (["order", 2, 1], "replace", "parent index out of range", 1, 1),
                (["order", 0, 1, 6], "insert", "non-tail insert", 3, 3),
                (["order", 0, 1, 0], "drop", "non-tail drop", 3, 3),
                (["prefix", 9], "replace", "array index out of range", 1, 5)):
            with self.subTest(path=path):
                doc = json.loads(data)
                doc["edits"][0] = dict(path=path, op=op, old="name")
                delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
                error = self.diagnostic("mir-check", "apply-mir", old, delta)
                self.assertEqual((error["reason"], error["path"]), (reason, path))
                self.assertEqual((error["pathIndex"], error.get("arraySize")), (component, size))

    def test_mir_file_dropped_function(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        old.write_text(fixture(OLD))
        new.write_text(fixture(OLD).split("---\nname:")[0])
        data = run("mir", "diff-mir", old, new)
        for change in ("line", "missing", "extra"):
            with self.subTest(change=change):
                doc = json.loads(data)
                edit = doc["edits"][0]
                self.assertEqual(edit["path"], ["functions", "test"])
                body = edit["old"]["body"]
                index = len(body)
                if change == "line":
                    index = 5
                    body[index] = body[index].replace("G_ADD", "G_SUB")
                elif change == "missing":
                    body.pop()
                    index -= 1
                else:
                    body.append("extra")
                delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
                error = self.diagnostic("mir-check", "apply-mir", old, delta)
                self.assertEqual((error["path"], error["op"]), (edit["path"], "drop"))
                self.assertEqual(error["valuePath"], edit["path"] + ["body", index])
                self.assertEqual(error["field"], "body")
                if change == "line":
                    self.assertEqual(error["valueOffset"], body[index].index("SUB"))
                    self.assertEqual(error["oldOffset"], old.read_bytes().index(b"ADD"))
                else:
                    self.assertNotIn("valueOffset", error)
                    self.assertNotIn("oldOffset", error)

    def test_mir_file_reconstruction_digest(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        old.write_text(fixture(OLD))
        new.write_text(fixture(PAIRED))
        doc = json.loads(run("mir", "diff-mir", old, new))
        edit = doc["edits"].pop(0)
        delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
        error = self.diagnostic("mir-check", "check-mir", old, delta, new)
        self.assertEqual(error["path"], edit["path"])
        self.assertNotIn("edit", error)
        self.assertEqual(error["newOffset"], new.read_bytes().index(b"-1"))
        for path, code in ((self.root / "absent", "MIR_FILE_IO"), (delta, "INVALID_MIR_FILE"),
                           (old, None)):
            with self.subTest(path=path):
                error = self.diagnostic("mir-check", "check-mir", old, delta, path)
                self.assertEqual((error["code"], error["reason"]),
                                 ("INVALID_DELTA", "reconstruction digest"))
                self.assertEqual(error["expectedDigest"], doc["after"])
                self.assertNotIn("edit", error)
                self.assertNotIn("path", error)
                if code:
                    self.assertEqual(error["newFileError"]["code"], code)
                    self.assertEqual(error["newFileError"]["file"], str(path))
                else:
                    self.assertEqual(error["newDigest"], doc["before"])

        doc["edits"][:0] = [edit, dict(edit, old=edit["new"], new=edit["old"])]
        delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
        error = self.diagnostic("mir-check", "check-mir", old, delta, new)
        self.assertEqual((error["edit"], error["path"]), (1, edit["path"]))

    def test_mir_file_missing_insertion(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        text = fixture(OLD)
        new.write_text(text.replace("body: |", "regBankSelected: true\nbody: |"))
        for before, key, path in (
                (text, b"regBankSelected:", ["functions", "test", "regBankSelected"]),
                (text.split("---\nname:")[0], b"name:", ["functions", "test"])):
            with self.subTest(path=path):
                old.write_text(before)
                doc = json.loads(run("mir", "diff-mir", old, new))
                self.assertEqual(doc["edits"].pop(0)["path"], path)
                delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
                error = self.diagnostic("mir-check", "check-mir", old, delta, new)
                self.assertEqual(error["path"], path)
                self.assertNotIn("edit", error)
                prefix = new.read_bytes().split(key)[0]
                self.assertEqual(error["newOffset"], len(prefix))
                self.assertEqual((error["newLine"], error["newColumn"]), (prefix.count(b"\n") + 1, 1))
                self.assertNotIn("expectedByte", error)
                self.assertNotIn("actualByte", error)

    def test_mir_file_inserted_function(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        old.write_text(fixture(OLD).split("---\nname:")[0])
        new.write_text(fixture(OLD))
        doc = json.loads(run("mir", "diff-mir", old, new))
        edit = doc["edits"][0]
        body = edit["new"]["body"]
        body[5] = body[5].replace("G_ADD", "G_SUB")
        delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
        error = self.diagnostic("mir-check", "check-mir", old, delta, new)
        self.assertEqual((error["edit"], error["op"], error["path"]), (0, "insert", edit["path"]))
        self.assertEqual(error["valuePath"], ["functions", "test", "body", 5])
        self.assertEqual(error["field"], "body")
        self.assertEqual(error["newOffset"], new.read_bytes().index(b"ADD"))
        self.assertEqual((error["expectedByte"], error["actualByte"]), (ord("A"), ord("S")))

    def test_mir_file_delta(self):
        old, new, delta = (self.root / n for n in ("old.mir", "new.mir", "delta"))
        old.write_text(fixture(OLD))
        new.write_text(fixture(PAIRED))
        data = run("mir", "diff-mir", old, new)
        self.assertEqual(data, run("mir", "diff-mir", old, new))
        for content, reason in ((b"[]", "expected delta object"),
                                (b"{}", "missing format"),
                                (b'{"format":0}', "expected string for format"),
                                (b'{"format":"MachineDiff/v1"}', "missing before")):
            delta.write_bytes(content)
            error = self.diagnostic("mir-check", "apply-mir", old, delta)
            self.assertEqual((error["code"], error["reason"]), ("INVALID_DELTA", reason))
        for replacement, reason in (
                (None, "expected edit object"),
                ({"path": None}, "expected array for path"),
                ({"path": []}, "empty path"),
                ({"path": ["order", 300, 0]}, "parent index out of range"),
                ({"path": ["functions", 0, "body"]}, "index on non-array"),
                ({"path": ["functions", "test", "body", 300], "op": "drop"},
                 "array index out of range")):
            doc = json.loads(data)
            doc["edits"][0] = replacement
            delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            error = self.diagnostic("mir-check", "apply-mir", old, delta)
            self.assertEqual((error["edit"], error["reason"]), (0, reason))
        for key, value, reason in (("old", "wrong", "unexpected array value"),
                                   ("op", "move", "invalid edit operation"),
                                   ("path", ["functions", "missing", "body"], "missing parent"),
                                   ("path", ["functions", "test", "body", True], "expected u32")):
            doc = json.loads(data)
            edit = doc["edits"][1]
            edit[key] = value
            delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            error = self.diagnostic("mir-check", "apply-mir", old, delta)
            self.assertEqual((error["edit"], error["op"], error["path"]), (1, edit["op"], edit["path"]))
            self.assertEqual((error["code"], error["reason"]), ("INVALID_DELTA", reason))
            self.assertEqual((error["side"], error["function"], error["field"]),
                             ("delta", edit["path"][1], "body"))
        for change in ("duplicate", "reorder", "redundant"):
            doc = json.loads(data)
            edits = doc["edits"]
            if change == "duplicate":
                edits.insert(1, edits[0])
            elif change == "reorder":
                edits[0], edits[1] = edits[1], edits[0]
            else:
                edits.insert(0, dict(edits[0], new=edits[0]["old"]))
            delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            error = self.diagnostic("mir-check", "apply-mir", old, delta)
            self.assertEqual(error["edit"], 1 if change == "duplicate" else 0)
            if change == "duplicate":
                # The actual value comes from an earlier edit, not the old file.
                self.assertNotIn("oldOffset", error)
            else:
                self.assertEqual(error["reason"], "noncanonical delta")
                self.assertEqual(error["expectedPath"], json.loads(data)["edits"][0]["path"])
                self.assertEqual(error["expectedOp"], "replace")
                self.assertEqual(error["deltaPath"], ["edits", 0, "path", 3] if change == "reorder"
                                 else ["edits", 0, "new"])
        doc = json.loads(data)
        doc["edits"].pop()
        delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
        error = self.diagnostic("mir-check", "apply-mir", old, delta)
        self.assertEqual(error["reason"], "reconstruction digest")
        self.assertNotIn("edit", error)
        delta.write_bytes(data)
        error = self.diagnostic("mir-check", "apply-mir", new, delta)
        self.assertEqual(error["reason"], "old digest")
        self.assertEqual(error["expectedDigest"], doc["before"])
        self.assertEqual(error["actualDigest"], doc["after"])
        doc = json.loads(data)
        doc["edits"][0]["extra"] = True
        delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
        error = self.diagnostic("mir-check", "check-mir", old, delta, new)
        self.assertEqual(error["reason"], "noncanonical delta")
        self.assertEqual(error["edit"], 0)
        self.assertEqual(error["deltaPath"], ["edits", 0, "extra"])
        doc = json.loads(data)
        last = doc["edits"][-1]
        doc["edits"].append(dict(last, old=last["new"]))
        delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
        error = self.diagnostic("mir-check", "apply-mir", old, delta)
        self.assertEqual(error["deltaPath"], ["edits", len(doc["edits"]) - 1])
        self.assertNotIn("expectedPath", error)
        self.assertNotIn("expectedOp", error)
        doc = json.loads(data)
        doc["extra"] = True
        delta.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
        error = self.diagnostic("mir-check", "apply-mir", old, delta)
        self.assertEqual(error["reason"], "unexpected delta field")
        self.assertEqual(error["deltaPath"], ["extra"])

    def test_report_delta(self):
        source = REAL / "i8.run"
        report = self.root / "machine.json"
        original = run("mir", "analyze", source)
        report.write_bytes(original)
        run("mir-check", "check", source, report)
        doc = json.loads(original)
        self.assertEqual(doc["format"], "MachineReport/v4")
        old, new, delta = (self.root / name for name in ("old", "new", "delta"))
        for i, row in enumerate(doc["pairs"]):
            old.write_bytes(run("mir", "side", source, str(i), "old"))
            new.write_bytes(run("mir", "side", source, str(i), "new"))
            self.assertEqual((row["old"], row["new"]), (row["diff"]["before"], row["diff"]["after"]))
            delta.write_text(json.dumps(row["diff"], sort_keys=True, separators=(",", ":")))
            self.assertEqual(run("mir-check", "apply", old, delta), new.read_bytes())
        for change, reason in (("version", "machine report version"), ("omit", "reconstruction digest"),
                               ("forged", "endpoint mismatch")):
            doc = json.loads(original)
            row = doc["pairs"][1]
            if change == "version":
                doc["format"] = "MachineReport/v3"
            elif change == "omit":
                edits = row["diff"]["edits"]
                edits.remove(next(e for e in edits if e["path"] == ["mir"]))
            else:
                # Even a valid delta with a fresh digest must match the frozen endpoint.
                forged = json.loads(new.read_bytes())
                forged["module"] += "; changed\n"
                new.write_text(json.dumps(forged, sort_keys=True, separators=(",", ":")))
                row["diff"] = json.loads(run("mir", "diff", old, new))
                row["new"] = row["diff"]["after"]
            report.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")))
            self.assertEqual(self.diagnostic("mir-check", "check", source, report)["reason"], reason)

    def test_import_delta(self):
        self.compare(fixture(OLD), fixture(SHARED))
        row, = json.loads((self.root / "report").read_bytes())["pairs"]
        self.assertEqual({e["path"][0] for e in row["diff"]["edits"]}, {"facts", "mir", "module"})
        old, delta = self.root / "old", self.root / "delta"
        old.write_bytes(run("mir", "side", self.root / "before", "0", "import"))
        delta.write_text(json.dumps(row["diff"], sort_keys=True, separators=(",", ":")))
        self.assertEqual(run("mir-check", "apply", old, delta),
                         run("mir", "side", self.root / "after", "0", "import"))

    def test_round_trip(self):
        old, new, delta = (self.root / n for n in ("old", "new", "delta"))
        old.write_bytes(run("mir", "side", REAL / "i8.run", "1", "old"))
        new.write_bytes(run("mir", "side", REAL / "i8.run", "1", "new"))
        delta.write_bytes(run("mir", "diff", old, new))
        self.assertEqual(run("mir-check", "apply", old, delta), new.read_bytes())
        run("mir-check", "apply", new, delta, ok=False)
        run("mir-check", "analyze", REAL / "i8.run", ok=False)

    def test_reject(self):
        source = REAL / "i8.run"
        data = run("mir", "analyze", source)
        report = self.root / "bad"
        for text, replacement in [(b'"ports":[0]', b'"ports":[]'), (b'"operand":1', b'"operand":9'),
                                  (b'"context"', b'"ignored"'), (b'"op":"replace"', b'"op":"garbage"'),
                                  (b'"constant"', b'"context"')]:
            changed = data.replace(text, replacement, 1)
            self.assertNotEqual(data, changed)
            report.write_bytes(changed)
            run("mir-check", "check", source, report, ok=False)
        for bad in (source.read_bytes()[:-1], source.read_bytes()+b"\0", b"\xff"*4):
            report.write_bytes(bad)
            run("mir", "info", report, ok=False)


if __name__ == "__main__":
    unittest.main()
