"""End-to-end tests for LLVM printer imports and conditional rewrites."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
if __package__:
    from .complete_domain import complete
else:
    from complete_domain import complete

if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import COMMAND_LIMIT, real_library_check
else:
    from library_isolation import COMMAND_LIMIT, real_library_check

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/gmir"
EX = ROOT / "examples"
MIR = EX / "value-tracking.mir"
CTLZ = EX / "ctlz-nonzero.mir"
REPORT = """name: @test
  %5:_ KnownBits:???????????????????????????????? SignBits:1 IsKnownNeverZero:1
name: @test
  %5:_ FPClasses:(all) SignBitKnown:?
"""


def dump(body, *, name="f", after="Pass"):
    """One machine function in the log of the new pass manager."""
    return (f"; *** IR Dump After {after} on {name} ***\n# Machine code for function {name}: IsSSA, TracksLiveness\n{body}"
            f"# End machine code for function {name}.\n\n")


@real_library_check
class Analysis(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "input.mir"
        self.row = self.path.with_suffix(".json")

    def cli(self, *args, code=0, raw=False):
        run = subprocess.run([BIN, *args], text=True, capture_output=True, timeout=COMMAND_LIMIT)
        self.assertEqual(run.returncode, code, (run.stdout, run.stderr))
        return run.stdout if raw else json.loads(run.stdout if code != 1 else run.stderr)

    def evaluate(self, value):
        self.row.write_text(json.dumps({"%x": value}))
        return self.cli("eval", self.path, "--inputs", self.row)

    def test_printer_import(self):
        self.path.write_text(REPORT)
        data = self.cli("analyze", MIR, self.path)["functions"]["test"]
        self.assertEqual(data["registers"]["%7"]["assertion"], "align(%7, 8)")
        self.assertEqual(data["registers"]["%5"]["IsKnownNeverZero"], "1")
        self.assertEqual(data["registers"]["%5"]["type"], "i32")
        self.assertEqual(data["body"][-3]["memory"][0]["align"], 8)
        text = self.cli("analyze", MIR, self.path, "--rewrite", CTLZ, raw=True)
        self.assertIn("SignBits:1 IsKnownNeverZero:1 FPClasses:(all) SignBitKnown:?", text)
        for bad in [REPORT + REPORT, REPORT.replace("SignBits:1", "SignBits:33"),
                    REPORT.replace("Zero:1", "Zero:2"), REPORT.replace("(all)", "(oops)"),
                    REPORT.replace("%5", "%missing"), REPORT.replace("????", "??")]:
            self.path.write_text(bad)
            self.cli("analyze", MIR, self.path, "--rewrite", CTLZ, code=2)

    @unittest.skipUnless(os.environ.get("GMIR_LLC"), "set GMIR_LLC to run LLVM printers")
    def test_llc(self):
        args = ["analyze", MIR, "--llc", os.environ["GMIR_LLC"], "--mtriple", "aarch64"]
        regs = self.cli(*args)["functions"]["test"]["registers"]
        self.assertEqual(regs["%1"]["SignBits"], "25")
        self.assertEqual(regs["%5"]["IsKnownNeverZero"], "1")
        self.assertEqual(regs["%9"]["FPClasses"], "(nan pinf pzero psub pnorm)")
        self.assertEqual(regs["%9"]["SignBitKnown"], "0")
        self.assertEqual(regs["%7"]["KnownBits"], "?"*61 + "000")
        self.assertIn("IsKnownNeverZero:1", self.cli(*args, "--rewrite", CTLZ, raw=True))

        self.path.write_text(MIR.read_text().replace("%1:", "%17:").replace("%5:", "%15:"))
        regs = self.cli("analyze", self.path, *args[2:], "--integer-only")["functions"]["test"]["registers"]
        self.assertEqual(regs["%17"]["printedRegister"], "%1")
        self.assertEqual(regs["%17"]["SignBits"], "25")
        self.assertEqual(regs["%15"]["IsKnownNeverZero"], "1")
        self.assertNotIn("FPClasses", regs["%15"])
        self.assertNotIn("%1", regs)
        self.path.write_text(REPORT)
        self.row.write_text(MIR.read_text().replace("%5:", "%15:"))
        self.cli("analyze", self.row, self.path, code=2)

        self.path.write_text("""---
name: wide
registers:
  - { id: 0, class: _ }
body: |
  bb.0:
    %0(i1024) = G_IMPLICIT_DEF
    RET_ReallyLR
...
""")
        wide = self.cli("analyze", self.path, *args[2:], "--integer-only")["functions"]["wide"]
        self.assertEqual(wide["registers"]["%0"]["type"], "i1024")
        self.assertEqual(wide["registers"]["%0"]["KnownBits"], "?" * 1024)

    def test_machine_operands(self):
        self.path.write_text("""--- |
  target triple = "x86_64"
  @global = external global i8
  define void @f(ptr %"!range !0, align 8") { ret void }
...
---
name: f
stack:
  - { id: 2, size: 4, alignment: 4 }
body: |
  bb.0:
    %0:gr32 = MOV32rm %stack.2, 1, $noreg, 0, $noreg :: (load (s32) from %stack.2)
    %1:gr32 = ADD32ri %0(tied-def 0), 1, implicit-def dead $eflags
    %2:_(p0) = G_GLOBAL_VALUE target-flags(x86-gotpcrel) @global
    %3:_(i8) = G_LOAD %2 :: (load (i8) from %ir."!range !0, align 8")
...
""")
        f = self.cli("analyze", self.path)["functions"]["f"]
        load, add, glob, other = f["body"]
        self.assertEqual(load["frameIndices"], ["%stack.2"])
        self.assertEqual(set(f["registers"]), {"%0", "%1", "%2", "%3", "$eflags"})
        self.assertEqual(add["operands"][1]["tiedTo"], 0)
        self.assertEqual(add["defs"], ["%1", "$eflags"])
        self.assertEqual(bytes.fromhex(glob["operands"][1]["globalHex"]), b"global")
        self.assertTrue(glob["operands"][1]["targetFlags"])
        # The name of the IR value is no range and no alignment.
        self.assertNotIn("range", f["registers"]["%3"])
        self.assertEqual((other["memory"][0]["type"], other["memory"][0]["effectiveAlign"]), ("s8", 1))

    def test_snapshots(self):
        snapshot = """# *** IR Dump After IRTranslator (ir-translator) ***:
# Machine code for function f: IsSSA, TracksLiveness
Function Live Ins: $w0

bb.1.entry:
  successors: %bb.2(0x80000000); %bb.2(100.00%)
  liveins: $w0
  %0:_(i32) = COPY $w0
  %1:_(i32) = nuw nsw G_ADD %0:_, %0:_, debug-location !4
  G_BR %bb.2

bb.2:
; predecessors: %bb.1
  liveins: $w0
  INLINEASM &"mov $0, %0 = ; :: ", 1, implicit-def dead $w1
  RET_ReallyLR implicit $w0

# End machine code for function f.

"""
        self.path.write_text(snapshot + snapshot.replace("(ir-translator)", "(legalizer)").replace("nuw nsw G_ADD", "G_SUB"))
        group = self.cli("analyze", self.path)["snapshots"]["f"]
        self.assertEqual([f["body"][1]["opcode"] for f in group], ["G_ADD", "G_SUB"])
        f = self.cli("analyze", self.path, "--pass", "ir-translator")["functions"]["f"]
        self.assertNotEqual(f["body"][1]["flags"], group[1]["body"][1]["flags"])
        self.assertEqual(f["blocks"][0]["weights"], {"%bb.2": 1 << 31})
        self.assertEqual(f["blocks"][1]["predecessors"], ["%bb.1"])
        self.assertEqual(f["registers"]["%0"]["uses"], [1, 1])
        self.assertEqual(f["body"][-2]["defs"], ["$w1"])
        self.assertEqual(f["body"][-2]["uses"], [])
        self.assertEqual(set(f["registers"]), {"$w0", "$w1", "%0", "%1"})
        self.cli("analyze", self.path, "--rewrite", CTLZ, code=2)
        self.cli("analyze", self.path, "--pass", "missing", code=2)

    def test_snapshots_of_the_new_pass_manager(self):
        body = """bb.1:
  successors: %bb.2(0x80000000); %bb.2(100.00%)
  liveins: $w0
  %0:_(i32) = COPY $w0
  %1:_(i32) = nuw nsw G_ADD %0:_, %0:_
  G_BR %bb.2
bb.2:
; predecessors: %bb.1
  liveins: $w0
  INLINEASM &"mov $0, %0 = ; :: ", 1, implicit-def dead $w1
  RET_ReallyLR implicit $w0
"""
        self.path.write_text(dump(body, after="IRTranslator") + dump(body.replace("nuw nsw G_ADD", "G_SUB"), after="Legalizer"))
        group = self.cli("analyze", self.path)["snapshots"]["f"]
        self.assertEqual([f["body"][1]["opcode"] for f in group], ["G_ADD", "G_SUB"])
        f = self.cli("analyze", self.path, "--pass", "IRTranslator")["functions"]["f"]
        self.assertNotEqual(f["body"][1]["flags"], group[1]["body"][1]["flags"])
        self.assertEqual(f["blocks"][0]["weights"], {"%bb.2": 1 << 31})
        self.assertEqual(f["blocks"][1]["predecessors"], ["%bb.1"])
        self.assertEqual(f["registers"]["%0"]["uses"], [1, 1])
        self.assertEqual(f["body"][-2]["defs"], ["$w1"])
        self.assertEqual(f["body"][-2]["uses"], [])
        self.assertEqual(set(f["registers"]), {"$w0", "$w1", "%0", "%1"})
        self.cli("analyze", self.path, "--rewrite", CTLZ, code=2)
        self.cli("analyze", self.path, "--pass", "missing", code=2)

    def test_yaml_tables(self):
        self.path.write_text("""--- |
  target triple = "aarch64"
  define void @rich(i64 %n) {
    %p = alloca i8, i64 %n, align 1
    ret void
  }
...
---
name: rich
fixedStack:
  - { id: 0, type: default, offset: 0, size: 8, alignment: 16 }
stack:
  - { id: 0, name: p, type: variable-sized, offset: -16, alignment: 1 }
constants:
  - id: 0
    value: 'double 9.612500e+00'
    alignment: 8
    isTargetSpecific: false
  - id: 1
    value: 'double 3.250000e+00'
jumpTable:
  kind: block-address
  entries:
    - id: 0
      blocks: [ '%bb.1', '%bb.2',
                '%bb.1' ]
    - id: 1
      blocks: [ '%bb.2' ]
body: |
  bb.0:
    successors: %bb.1, %bb.2
    liveins: $x0, $w1
    %19:_(i64) = COPY $x0
    %18:gpr32common = COPY $w1
    INLINEASM &"mov $0, $1", sideeffect attdialect, regdef:GPR32common, def %17:gpr32common, reguse:GPR32common, %18
    %0:_(p0) = G_JUMP_TABLE %jump-table.1
    G_BRJT %0(p0), %jump-table.1, %19(i64)
  bb.1:
    successors: %bb.2
    %1:gpr64common = ADRP target-flags(aarch64-page) %const.0
    %2:gpr32 = COPY %1.sub_32
  bb.2:
    %3:gpr64 = LDRXui %fixed-stack.0, 0 :: (load unknown-size from %fixed-stack.0)
    RET_ReallyLR
...
""")
        f = self.cli("analyze", self.path)["functions"]["rich"]
        self.assertEqual(f["frameObjects"]["%fixed-stack.0"]["size"], 8)
        self.assertIsNone(f["frameObjects"]["%stack.0"]["size"])
        self.assertEqual(f["jumpTables"]["%jump-table.0"], ["%bb.1", "%bb.2", "%bb.1"])
        self.assertEqual(f["jumpTables"]["%jump-table.1"], ["%bb.2"])
        self.assertEqual(f["constantPool"], {"%const.0": dict(value="double 9.612500e+00", align=8),
                                             "%const.1": dict(value="double 3.250000e+00")})
        asm = f["body"][2]
        self.assertEqual(bytes.fromhex(asm["operands"][0]["symbolHex"]), b"mov $0, $1")
        self.assertEqual(asm["operands"][1]["imm"], "1")  # InlineAsm::Extra_HasSideEffects, with the AT&T dialect.
        self.assertEqual(asm["defs"], ["%17"])
        self.assertEqual(asm["uses"], ["%18"])
        copy, load = f["body"][-3], f["body"][-2]
        self.assertEqual(copy["uses"], ["%1"])
        self.assertTrue(copy["operands"][1]["sub"])
        self.assertEqual(load["frameIndices"], ["%fixed-stack.0"])
        self.assertEqual(load["memory"][0]["type"], "unknown-size")
        self.assertNotIn("sizeBytes", load["memory"][0])

    def test_machine_preamble(self):
        self.path.write_text("""# Machine code for function rich: IsSSA, TracksLiveness
Frame Objects:
  fi#-2: size=8, align=16, fixed, at location [SP]
  fi#-1: dead
  fi#0: id=2 variable sized, align=1, at location [SP-32]
save/restore points:
save points:
%bb.1
restore points are empty
Jump Tables:
%jump-table.0: %bb.1 %bb.2 %bb.1
%jump-table.1:
Constant Pool:
  cp#0: double 1.000000e-04, align=8
Function Live Ins: $w0 in %0, $x1

bb.0:
  successors: %bb.1(0x40000000), %bb.2(0x40000000); %bb.1(50.00%), %bb.2(50.00%)
  liveins: $w0, $x1
  %0:gpr32common = COPY $w0
  %2:_(i64) = COPY $x1
  INLINEASM &"mov $0, $1" [sideeffect] [attdialect], $0:[regdef:GPR32common], def %17:gpr32common, $1:[reguse tiedto:$0], %0:gpr32common(tied-def 3)
  %1:_(p0) = G_JUMP_TABLE %jump-table.0
  G_BRJT %1:_(p0), %jump-table.0, %2:_(i64)

bb.1:
; predecessors: %bb.0
  successors: %bb.2(0x80000000); %bb.2(100.00%)
  G_BR %bb.2

bb.2:
; predecessors: %bb.0, %bb.1
  RET_ReallyLR

# End machine code for function rich.
""")
        f = self.cli("analyze", self.path)["functions"]["rich"]
        self.assertIsNone(f["frameObjects"]["%stack.0"]["size"])
        self.assertEqual(f["frameObjects"]["%stack.0"]["align"], 1)
        self.assertEqual(f["jumpTables"], {"%jump-table.0": ["%bb.1", "%bb.2", "%bb.1"],
                                           "%jump-table.1": []})
        self.assertEqual(f["constantPool"]["%const.0"], dict(value="double 1.000000e-04", align=8))
        asm = next(i for i in f["body"] if i["defs"] == ["%17"])
        self.assertEqual(bytes.fromhex(asm["operands"][0]["symbolHex"]), b"mov $0, $1")
        self.assertEqual(asm["uses"], ["%0"])
        self.assertNotIn("$0", f["registers"])

    def test_machine_annotations(self):
        self.path.write_text("""--- |
  target triple = "aarch64"
  declare void @bar()
  define void @"foo::test"() {
  entry:
    br label %last
  last:
    br label %last, !irr_loop !0
  }
  !0 = !{!"loop_header_weight", i64 17}
...
---
name: 'foo::test'
body: |
  bb.1.entry (align 16, bb_id 42):
    successors: %bb.2(0x30000000), %bb.3(0x50000000); %bb.2(37.50%), %bb.3(62.50%)
    liveins: $w0
    %1:_(i32) = COPY $w0
    %4:_(i1) = G_TRUNC %1(i32)
    BL @bar, csr_aarch64_aapcs, implicit-def dead $lr, implicit $sp
    G_BRCOND %4(i1), %bb.3
  bb.2:
    %0:_(i32) = G_PHI %1:_(i32), %bb.1, %2:_(i32), %bb.3
    RET_ReallyLR
  bb.3.last:
    successors: %bb.2
    BUNDLE implicit-def $w0 {
      $w0 = MOVi32imm 7
    }
    %2:_(i32) = COPY $w0
    G_BR %bb.2
...
""")
        f = self.cli("analyze", self.path)["functions"]["foo::test"]
        entry, join, last = f["blocks"]
        self.assertEqual((entry["alignment"], entry["bbId"]), (16, dict(baseId=42, cloneId=0)))
        self.assertEqual(entry["weights"], {"%bb.2": 0x30000000, "%bb.3": 0x50000000})
        self.assertEqual(entry["successors"], ["%bb.2", "%bb.3"])
        self.assertEqual(join["predecessors"], ["%bb.1", "%bb.3"])
        self.assertEqual(last["loopHeaderWeight"], 17)
        self.assertNotIn("loopHeaderWeight", entry)
        bundle, inner, after = f["body"][last["start"]:last["start"] + 3]
        self.assertEqual([(i["opcode"], i["bundleSucc"], i["bundlePred"]) for i in (bundle, inner, after)],
                         [("BUNDLE", True, False), ("MOVi32imm", False, True), ("COPY", False, False)])
        call = f["body"][2]
        self.assertTrue(call["call"])
        self.assertTrue(any(call["operands"][1]["preserved"]))
        self.assertEqual(call["uses"], ["$sp"])
        self.assertEqual(call["defs"], ["$lr"])
        self.assertEqual(f["body"][join["start"]]["incoming"][1], dict(value="%2", block="%bb.3"))

    def test_assertion_import(self):
        self.path.write_text("""---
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
        for x, ty, term in [("%b", "i32", "signbits(%b, 25)"),
                            ("%c", "i32", "urange(%c, 0, 255)"),
                            ("%q", "p0", "align(%q, 16)")]:
            body = f"ret {x}({ty})\n=>\nret {x}\n"
            self.row.write_text(body)
            self.assertEqual(self.cli("analyze", self.path, "--rewrite", self.row, raw=True),
                             f"pre {term}\n" + body)
        # Assertions constrain their results. MMO alignment constrains the address.
        for x, ty in [("%a", "i32"), ("%p", "p0"), ("%x", "i32"), ("%c", "i16")]:
            self.row.write_text(f"ret {x}({ty})\n=>\nret {x}\n")
            self.cli("analyze", self.path, "--rewrite", self.row, code=2)

    def test_access_size_and_alignment(self):
        self.path.write_text("""--- |
  target datalayout = "e-p:64:64-p270:32:32"
  define void @f(ptr %p) { ret void }
...
---
name: f
body: |
  bb.0:
    liveins: $x0
    %0:_(p0) = COPY $x0
    %1:_(i32) = G_LOAD %0 :: (load 4 from %ir.p)
    %2:_(i32) = G_LOAD %0 :: (load (i32) from %ir.p + 2, basealign 16)
    %3:_(i24) = G_LOAD %0 :: (load (i24) from %ir.p)
    %4:_(p270) = G_LOAD %0 :: (load (p270) from %ir.p)
    %5:_(<4 x i16>) = G_LOAD %0 :: (load (<4 x i16>) from %ir.p - 4)
    RET_ReallyLR
...
""")
        def accesses():
            f = self.cli("analyze", self.path)["functions"]["f"]
            return [(m["type"], m["sizeBytes"], m["effectiveAlign"])
                    for item in f["body"] for m in item.get("memory", [])]

        expected = [("s32", 4, 4), ("i32", 4, 2), ("i24", 3, 4), ("p270", 4, 4),
                    ("<4 x i16>", 8, 4)]
        self.assertEqual(accesses(), expected)
        self.row.write_text("ret %2(i32)\n=>\nret %2\n")
        self.cli("analyze", self.path, "--rewrite", self.row, code=2)
        if llc := os.environ.get("GMIR_LLC"):
            canonical = subprocess.check_output(
                [llc, "-mtriple=aarch64", "-passes=no-op-machine-function", self.path, "-o", "-"],
                text=True)
            self.path.write_text(canonical)
            self.assertEqual(accesses(), expected)

    def test_new_pm_reports(self):
        integer = "GISelValueTrackingPrinterPass"
        fp = "GISelValueTrackingFPClassPrinterPass"
        body = """# Machine code for function test: IsSSA
bb.0:
  %5:_(i32) = COPY $w0
# End machine code for function test.
"""
        first, second = ["name: @test" + part for part in REPORT.split("name: @test")[1:]]
        for position in ["Before", "After"]:
            def section(name, facts):
                dump = f"; *** IR Dump {position} {name} on test ***\n" + body
                return dump + facts if position == "Before" else facts + dump
            text = section(integer, first) + section("OtherPass", "") + section(fp, second)
            self.path.write_text(text)
            group = self.cli("analyze", self.path)["snapshots"]["test"]
            self.assertEqual([item["pass"]["id"] for item in group], [integer, "OtherPass", fp])
            self.assertIn("KnownBits", group[0]["registers"]["%5"])
            self.assertNotIn("FPClasses", group[0]["registers"]["%5"])
            self.assertNotIn("KnownBits", group[1]["registers"]["%5"])
            self.assertIn("FPClasses", group[2]["registers"]["%5"])
            self.assertNotIn("KnownBits", group[2]["registers"]["%5"])
            self.cli("analyze", self.path, "--rewrite", CTLZ, code=2)
            selected = self.cli("analyze", self.path, "--pass", integer, "--rewrite", CTLZ, raw=True)
            self.assertIn("IsKnownNeverZero:1", selected)
            self.assertNotIn("FPClasses", selected)
            self.cli("analyze", self.path, "--pass", "OtherPass", "--rewrite", CTLZ, code=2)
            self.path.write_text(text.replace("name: @test", "name: @other", 1))
            self.cli("analyze", self.path, code=2)

    def test_memory(self):
        self.path.write_text("""--- |
  target triple = "aarch64"
  define void @f(ptr %p) { ret void }
  !0 = !{i8 -4, i8 9, i8 32, i8 40}
...
---
name: f
frameInfo:
  stackSize: 32
body: |
  bb.0:
    liveins: $x0
    %p:_(p0) = COPY $x0
    %x:_(i8) = G_LOAD %p :: (load (i8) from %ir.p + 8, align 8, !range !0)
    %r:_(i8) = G_ATOMIC_CMPXCHG %p, %x, %x :: (volatile load store syncscope("agent") acq_rel acquire (i8) on %ir.p, addrspace 1)
...
""")
        f = self.cli("analyze", self.path)["functions"]["f"]
        self.assertEqual(f["machine"]["frame"]["stackSize"], "32")
        load, atomic = [i["memory"][0] for i in f["body"] if i["memory"]]
        self.assertEqual((load["offset"], load["effectiveAlign"]), ("8", 8))
        self.assertEqual(f["registers"]["%x"]["range"], dict(width=8, halfOpen=[[252, 9], [32, 40]]))
        # llvm::AtomicOrdering: acq_rel is 6 and acquire is 4.
        self.assertEqual((atomic["success"], atomic["failure"]), (6, 4))
        self.assertEqual(atomic["scope"], "agent")
        self.assertEqual(atomic["addressSpace"], 1)
        self.row.write_text("ret %x(i8)\n=>\nret %x\n")
        text = self.cli("analyze", self.path, "--rewrite", self.row, raw=True)
        self.assertEqual(text, "pre ranges(%x, 252, 9, 32, 40)\n" + self.row.read_text())
        self.path.write_text(text)
        for n, in complete((8,), poison=False):
            self.assertEqual(self.evaluate(f"{n:02x}")["guard"], n >= 252 or n < 9 or 32 <= n < 40)

    def test_value_facts(self):
        for term, good, bad in [
            ("SignBits:5", "f8", "f7"), ("IsKnownNeverZero:1", "ff", "00"),
            ("srange(%x, -10, -3)", "fd", "fe"), ("urange(%x, 7, 255)", "ff", "06"),
            ("isPowerOf2(%x)", "80", "00"), ("align(%x, 8)", "18", "1c"),
            ("SignBitKnown:1", "80", "7f"),
        ]:
            guard = term if "(" in term else "%x(i8) " + term
            self.path.write_text(f"pre {guard}\nret %x(i8)\n=>\nret %x")
            for value, ok in [(good, True), (bad, False), ("poison", True)]:
                self.assertEqual(self.evaluate(value)["guard"], ok, (term, value))
        self.path.write_text("ret %x(i8) IsKnownNeverZero:0 FPClasses:(all) SignBitKnown:?\n=>\nret %x")
        self.assertEqual(self.cli("check", self.path)["dag"]["guard"], ["true"])
        for term in ["signbits(%x, 9)", "align(%x, 3)", "urange(%x, -1, 8)",
                     "srange(%x, -1, 128)", "srange(%x, 0, -1)", "%x SignBitKnown:2"]:
            self.path.write_text(f"pre {term}\nret %x(i8)\n=>\nret %x")
            self.cli("check", self.path, code=2)
        for n, code in [(256, 0), (257, 3)]:
            self.path.write_text("pre nonzero(%x)\n"*n + "ret %x(i8)\n=>\nret %x")
            self.cli("check", self.path, code=code)

    def test_vectors(self):
        self.path.write_text("""pre %x SignBits:5 IsKnownNeverZero:1
pre align(%x, 2) && srange(%x, -8, 6)
ret %x(<2 x i8>)
=>
%r:_(<2 x i8>) = G_ASSERT_SEXT %x, 4
ret %r
""")
        for n, in complete((8,), poison=True):
            second = "poison" if n is None else f"{n:02x}"
            signed = None if n is None else n if n < 128 else n - 256
            expected = signed is None or (-8 <= signed <= 6 and signed != 0 and signed % 2 == 0)
            result = self.evaluate(["fe", second])
            self.assertEqual(result["guard"], expected, second)
            if n == 8:
                self.assertEqual(result["outputs"][1], ["08", "poison"])

    def test_fp_classes(self):
        for name, bits in zip("snan qnan ninf nnorm nsub nzero pzero psub pnorm pinf".split(),
                              "7c01 7e00 fc00 bc00 8001 8000 0000 0001 3c00 7c00".split()):
            self.path.write_text(f"ret %x(f16) FPClasses:({name})\n=>\nret %x")
            self.assertTrue(self.evaluate(bits)["guard"], name)
            self.assertFalse(self.evaluate("3c00" if bits != "3c00" else "0000")["guard"])
        self.path.write_text("ret %x(f16) FPClasses:(none)\n=>\nret %x")
        self.assertTrue(self.evaluate("poison")["guard"])
        self.assertFalse(self.evaluate("0000")["guard"])

    def test_local_poison(self):
        for ty, op, good, bad in [
            ("i8", "G_ASSERT_ZEXT %x, 4", "0f", "10"),
            ("i8", "G_ASSERT_SEXT %x, 4", "ff", "0f"),
            ("p0", "G_ASSERT_ALIGN %x, 8", "0000000000000010", "0000000000000011"),
            ("f32", "nnan ninf G_FABS %x", "00000000", "7f800000"),
            ("f32", "nnan ninf G_FABS %x", "00000000", "7fc00000"),
        ]:
            self.path.write_text(f"ret %x({ty})\n=>\n%r:_({ty}) = {op}\nret %r")
            self.assertTrue(self.evaluate(good)["refines"])
            result = self.evaluate(bad)
            self.assertTrue(result["guard"])
            self.assertEqual(result["outputs"], [[bad, "poison"]])
            self.assertFalse(result["refines"])
        self.path.write_text("ret %x(f32)\n=>\n%r:_(f32) = nsz G_FABS %x\nret %r")
        self.cli("check", self.path, code=3)

    @real_library_check
    def test_replay(self):
        self.path.write_text(REPORT)
        text = self.cli("analyze", self.path, "--rewrite", CTLZ, raw=True)
        for value, status in [("1", "PROVED"), ("0", "REFUTED")]:
            self.path.write_text(text.replace("Zero:1", "Zero:" + value))
            cert = self.path.with_suffix("." + value)
            result = self.cli("prove", self.path, "--certificate", cert)
            self.assertEqual(result["status"], status)
            replay = self.cli("replay", cert, "--rewrite", self.path)
            self.assertEqual(replay["status"], status)
            self.assertEqual(replay["assumptions"], result["assumptions"])
            self.path.write_text(CTLZ.read_text())
            self.cli("replay", cert, "--rewrite", self.path, code=1)

    def test_subregisters_and_comments(self):
        self.path.write_text("""--- |
  target triple = "aarch64"
  define void @f() {
  "x:y":
    ret void
  }
...
---
name: f
body: |
  bb.0."x:y":
    liveins: $x0, $q0_q1_q2_q3
    %const:gpr64 = COPY $x0
    %src:qqqq = COPY $q0_q1_q2_q3
    BUNDLE implicit-def %1:fpr64, implicit-def %2:gpr64, implicit %src, implicit %const { ; a comment
      /* Epilogue */
      %3:fpr64 = COPY %src.dsub1 /* %extra */
      %4:fpr128 = COPY %src.qsub2
      %5:gpr64 = COPY %const, pre-instr-symbol <mcsymbol "a,b">
    }
  bb.1:    RET_ReallyLR
...
""")
        f = self.cli("analyze", self.path)["functions"]["f"]
        self.assertEqual([i["opcode"] for i in f["body"]], ["COPY", "COPY", "BUNDLE", "COPY", "COPY", "COPY", "RET_ReallyLR"])
        self.assertEqual(f["blocks"][0]["irBlock"], '%ir-block."x:y"')
        self.assertNotIn("%extra", f["registers"])
        double, quad, const = f["body"][3:6]
        self.assertEqual([i["uses"] for i in (double, quad, const)], [["%src"], ["%src"], ["%const"]])
        # LLVM gives the number of a subregister. The two are different, and the last operand has none.
        subs = [i["operands"][1]["sub"] for i in (double, quad, const)]
        self.assertEqual(len(set(subs)), 3)
        self.assertEqual(subs[2], 0)
        self.assertEqual(const["extra"]["other"], ["pre-instr-symbol"])
        self.assertEqual(f["body"][-1]["block"], "bb.1")

    def test_header_layout(self):
        self.path.write_text("""---
liveins:
- { reg: '$w0' }
name: f
stack:
- { id: 0, offset: 0, size: 8, alignment: 8 }
body : |
  bb.0:
    successors: %bb.1(080000000)
  bb.1:
    RET_ReallyLR
...
""")
        f = self.cli("analyze", self.path)["functions"]["f"]
        self.assertEqual(f["properties"]["liveins"], [{"reg": "'$w0'"}])
        self.assertEqual(f["frameObjects"]["%stack.0"]["size"], 8)
        self.assertEqual(f["blocks"][0]["weights"], {"%bb.1": 80000000})

    def test_instruction_references(self):
        self.path.write_text("""--- |
  target triple = "aarch64"
  declare void @"quoted name"()
  define void @test() { ret void }
...
---
 name: test
 body: |
   bb.0:
     liveins: $x0
     %0:_(i32) = G_CONSTANT i32 -5
     BL @"quoted name", csr_aarch64_aapcs, implicit-def dead $lr, implicit $sp, implicit $x0
     %1:_(i1) = G_ICMP intpred(ult), %0, %0
     %2:_(i32) = G_INTRINSIC intrinsic(@llvm.aarch64.crc32b), %0, %0
     %a:_(<2 x i32>) = G_BUILD_VECTOR %0, %0
     %3:_(<2 x i32>) = G_SHUFFLE_VECTOR %a, %a, shufflemask(1, undef)
     %4:fpr32 = LDRSl %const.0 :: (load (s32) from constant-pool)
     RET_ReallyLR
 constants:
   - id: 0
     value: 'float 1.000000e+00'
     alignment: 4
...
""")
        f = self.cli("analyze", self.path)["functions"]["test"]
        self.assertEqual(f["constantPool"]["%const.0"]["align"], 4)
        lit, call, compare, intrinsic, _, shuffle, load, _ = f["body"]
        self.assertEqual((lit["operands"][1]["width"], lit["operands"][1]["bits"]), (32, "fffffffb"))
        self.assertTrue(any(call["operands"][1]["preserved"]))
        self.assertEqual(bytes.fromhex(call["operands"][0]["globalHex"]), b"quoted name")
        self.assertEqual(compare["operands"][1]["integerPredicate"], "ult")
        self.assertEqual(intrinsic["operands"][1]["intrinsic"], "llvm.aarch64.crc32b")
        self.assertEqual(shuffle["operands"][3]["shuffleMask"], [1, -1])
        self.assertEqual(load["memory"][0]["object"]["kind"], "pseudo")

    def test_anonymous_pass_reports(self):
        self.path.write_text("""name: @1
  %0:_ KnownBits:00000001 SignBits:7 IsKnownNeverZero:1
; *** IR Dump After GISelValueTrackingPrinterPass on  ***
# Machine code for function : IsSSA
bb.0:
  %0:_(i8) = G_CONSTANT i8 1
# End machine code for function .
""")
        f = self.cli("analyze", self.path, "--function", "@1")["functions"]["1"]
        self.assertEqual(f["registers"]["%0"]["KnownBits"], "00000001")
        dump = self.path.read_text()
        for invalid in ['@"1"', '@other']:
            self.path.write_text(dump.replace("@1", invalid))
            self.cli("analyze", self.path, code=2)

    def test_pointer_layout(self):
        self.path.write_text("""---
name: f
body: |
  bb.0:
    liveins: $x0
    %0:_(p0) = COPY $x0
    %1:_(p0) = G_LOAD %0 :: (load (p0))
    RET_ReallyLR
...
""")
        def load(*args):
            f = self.cli("analyze", self.path, *args)["functions"]["f"]
            return next(m for item in f["body"] for m in item.get("memory", []))

        self.assertNotIn("sizeBytes", load())
        if llc := os.environ.get("GMIR_LLC"):
            access = load("--llc", llc, "--mtriple", "aarch64", "--integer-only")
            self.assertEqual((access["sizeBytes"], access["effectiveAlign"]), (8, 8))

    def test_unnamed_functions(self):
        body = "body: |\n  bb.0:\n    RET_ReallyLR\n...\n"
        self.path.write_text("""--- |
  target triple = "aarch64"
  @0 = global i32 0
  define void @1() { ret void }
  define void @"2"() { ret void }
  define void @2() { ret void }
...
""" + "".join(f"---\nname: '{name}'\n{body}" for name in ("", "2", "")))
        functions = self.cli("analyze", self.path)["functions"]
        self.assertEqual(set(functions), {"1", '"2"', "2"})
        self.row.write_text('name: @1\nname: @"2"\nname: @2\n')
        self.assertEqual(self.cli("analyze", self.path, self.row)["functions"], functions)
        self.path.write_text(self.path.read_text().replace("define void @2()", "define void @bar()"))
        self.cli("analyze", self.path, code=2)

    def test_dumps_without_a_pass_header(self):
        self.path.write_text("# Machine code for function : IsSSA\nbb.0:\n  RET_ReallyLR\n"
                             "# End machine code for function .\n" * 2)
        self.assertEqual(len(self.cli("analyze", self.path)["snapshots"][""]), 2)
        self.path.write_text("# Machine code for function @f: IsSSA\nbb.0:\n  RET_ReallyLR\n")
        self.assertEqual(list(self.cli("analyze", self.path)["functions"]), ["@f"])

    def test_escaped_function_names(self):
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
        self.path.write_text("".join(f"---\nname: {yaml}\nbody: |\n  bb.0:\n    liveins: $w0\n"
                                     "    %0:_(i32) = COPY $w0\n...\n" for yaml, _, _ in names))
        self.row.write_text("".join(f"name: @{ir}\n  %0:_ KnownBits:{i:032b} SignBits:1 IsKnownNeverZero:0\n"
                                    for i, (_, ir, _) in enumerate(names)))
        args = "analyze", self.path, self.row, "--mtriple", "aarch64"
        functions = self.cli(*args)["functions"]
        self.assertEqual({k: f["registers"]["%0"]["KnownBits"] for k, f in functions.items()},
                         {k: f"{i:032b}" for i, (_, _, k) in enumerate(names)})
        result = self.cli(*args, "--function", r'@"a\22b"')
        self.assertEqual(list(result["functions"]), ['a"b'])

    def test_directives_and_symbols(self):
        self.path.write_text("""--- |
  target triple = "aarch64"
  @"a + 4" = external global i8
  define void @unwind() {
    ret void
  "a,b":
    ret void
  }
...
---
name: unwind
body: |
  bb.0:
    liveins: $x0:0x00000003
    frame-setup CFI_INSTRUCTION def_cfa $w29, 32
    CFI_INSTRUCTION register $w19, $w20
    EH_LABEL <mcsymbol $tmp>
    %0:gpr64common = ADRP target-flags(aarch64-page) @"a + 4" - 8
    %2:gpr64common = MOVaddrBA target-flags(aarch64-page) blockaddress(@unwind, %ir-block."a,b"), target-flags(aarch64-pageoff, aarch64-nc) blockaddress(@unwind, %ir-block."a,b") + 12
    %3:gpr64 = COPY $x0, debug-instr-number 7
    RET_ReallyLR
...
""")
        f = self.cli("analyze", self.path)["functions"]["unwind"]
        cfa, reg, label, addr, block, copy, _ = f["body"]
        self.assertEqual([i["opcode"] for i in (cfa, reg, label, addr, block, copy)],
                         ["CFI_INSTRUCTION", "CFI_INSTRUCTION", "EH_LABEL", "ADRP", "MOVaddrBA", "COPY"])
        self.assertEqual((cfa["flags"], reg["flags"]), (1, 0))  # MachineInstr::FrameSetup
        # The registers of a CFI directive and the names in quotes are no registers of the function.
        self.assertEqual(set(f["registers"]), {"$x0", "%0", "%2", "%3"})
        self.assertEqual(f["blocks"][0]["liveInMasks"], {"$x0": 3})
        self.assertEqual((bytes.fromhex(addr["operands"][1]["globalHex"]), addr["operands"][1]["offset"]), (b"a + 4", "-8"))
        self.assertEqual(len(block["operands"]), 3)

    def test_printed_types_and_locations(self):
        self.path.write_text(dump("""bb.0:
  %p:_(p0) = G_IMPLICIT_DEF
  %0:_(i1024) = G_LOAD %p:_(p0) :: (load (i1024)); C:\\demo.c:12:4 @[ lib.h:8 @[ main.c:32:5 ] ]
  %1:_(i32) = G_IMPLICIT_DEF ; foo.c:7 line no:3 indirect
  RET_ReallyLR
""", name="nested"))
        f = self.cli("analyze", self.path)["functions"]["nested"]
        self.assertEqual({k: r["type"] for k, r in f["registers"].items()}, {"%p": "p0", "%0": "i1024", "%1": "i32"})
        self.assertEqual((f["body"][1]["memory"][0]["type"], f["body"][1]["memory"][0]["sizeBytes"]), ("i1024", 128))

    def test_a_printed_type_of_two_doubles(self):
        self.path.write_text(dump("bb.0:\n  %1:_(ppcf128) = G_IMPLICIT_DEF\n  RET_ReallyLR\n"))
        answer = self.cli("analyze", self.path, code=2)
        self.assertEqual(answer["status"], "INVALID_INPUT")
        self.assertIn("LLVM prints the type ppcf128, but its MIR parser does not read it", answer["reason"])

    def test_header_references(self):
        self.path.write_text("""--- |
  target triple = "aarch64"
  define void @fn() { ret void }
...
---
name: fn
registers:
  - { id: 7, class: gpr32, preferred-register: '$w1', flags: [  ] }
liveins:
  - { reg: '$w0', virtual-reg: '%7' }
  - { reg: '$w2', virtual-reg: '' }
body: |
  bb.0:
    liveins: $w0, $w2
    %7:gpr32(i32) = COPY $w0
    RET_ReallyLR
...
""")
        f = self.cli("analyze", self.path)["functions"]["fn"]
        self.assertEqual(f["properties"]["liveins"], [{"reg": "'$w0'", "virtual-reg": "'%7'"}, {"reg": "'$w2'", "virtual-reg": "''"}])
        self.assertEqual(f["registers"]["%7"]["definitions"], [0])
        self.assertEqual(f["registers"]["%7"]["type"], "i32")
        self.assertEqual([v["class"] for v in f["machine"]["vregs"]], ["GPR32"])
        # A register of the header is no register of an instruction.
        self.assertEqual(set(f["registers"]), {"$w0", "%7"})

    def test_metadata_references(self):
        self.path.write_text("""--- |
  target triple = "aarch64"
  define void @foo(ptr %p) { ret void }
  define void @bar(ptr %p) { ret void }
  !3 = !{i8 1, i8 7}
...
---
name: foo
machineMetadataNodes:
  - '!4 = distinct !{!4, !"domain"}'
  - '!5 = distinct !{!5, !4, !"scope"}'
  - '!6 = !{!5}'
body: |
  bb.0:
    liveins: $x0
    %p:_(p0) = COPY $x0
    %x:_(i8) = G_LOAD %p :: (load (i8) from %ir.p, !alias.scope !6)
    %y:_(i8) = G_LOAD %p :: (load (i8) from %ir.p, !range !3)
    RET_ReallyLR
...
---
name: bar
body: |
  bb.0:
    liveins: $x0
    %p:_(p0) = COPY $x0
    %x:_(i8) = G_LOAD %p :: (load (i8) from %ir.p, !range !3)
    RET_ReallyLR
...
""")
        functions = self.cli("analyze", self.path)["functions"]
        foo, bar = functions["foo"]["registers"], functions["bar"]["registers"]
        self.assertNotIn("range", foo["%x"])
        self.assertEqual(foo["%y"]["range"]["halfOpen"], [[1, 7]])
        self.assertEqual(bar["%x"]["range"]["halfOpen"], [[1, 7]])

    def test_function_scoped_metadata(self):
        self.path.write_text("""--- |
  target triple = "aarch64"
  define void @f(ptr %p) { ret void }
  define void @g(ptr %p) { ret void }
  !1 = !{!"module"}
...
---
name: f
machineMetadataNodes:
  - '!3 = !{i8 -4, i8 9}'
body: |
  bb.0:
    liveins: $x0
    %p:_(p0) = COPY $x0
    %x:_(i8) = G_LOAD %p :: (load (i8) from %ir.p, !range !3)
...
---
name: g
machineMetadataNodes:
  - '!3 = !{i8 1, i8 5}'
body: |
  bb.0:
    liveins: $x0
    %p:_(p0) = COPY $x0
    %x:_(i8) = G_LOAD %p :: (load (i8) from %ir.p, !range !3)
...
""")
        self.row.write_text("ret %x(i8)\n=>\nret %x\n")
        for name, pair in [("f", "252, 9"), ("g", "1, 5")]:
            text = self.cli("analyze", self.path, "--function", name, "--rewrite", self.row, raw=True)
            self.assertEqual(text, f"pre ranges(%x, {pair})\n" + self.row.read_text())

    def test_inline_ir_address(self):
        address = "`ptr getelementptr inbounds ([13 x i8], ptr @bArray, i32 0, i32 5)`"
        self.path.write_text(f"""--- |
  target triple = "aarch64"
  @bArray = external global [13 x i8]
  define void @f() {{ ret void }}
  !0 = !{{!"root"}}
  !1 = !{{!"char", !0, i64 0}}
  !3 = !{{!1, !1, i64 0}}
...
---
name: f
body: |
  bb.0:
    liveins: $x0
    %p:_(p0) = COPY $x0
    %0:_(i8) = G_LOAD %p :: (load (i8) from {address} + 4, align 4, !tbaa !3)
    RET_ReallyLR
...
""")
        f = self.cli("analyze", self.path)["functions"]["f"]
        mmo, = f["body"][1]["memory"]
        self.assertEqual((mmo["object"]["kind"], mmo["offset"], mmo["align"], mmo["type"]), ("ir", "4", 4, "i8"))
        self.assertNotIn("range", f["registers"]["%0"])

    def test_simplified_successors(self):
        self.path.write_text("""--- |
  target triple = "aarch64"
  define void @f() !dbg !3 {
  entry:
    br label %yes
  yes:
    ret void
  }
  !llvm.dbg.cu = !{!0}
  !llvm.module.flags = !{!2}
  !0 = distinct !DICompileUnit(language: DW_LANG_C99, file: !1, emissionKind: FullDebug)
  !1 = !DIFile(filename: "a.c", directory: "/")
  !2 = !{i32 2, !"Debug Info Version", i32 3}
  !3 = distinct !DISubprogram(name: "f", scope: !1, file: !1, line: 1, type: !4, unit: !0, spFlags: DISPFlagDefinition)
  !4 = !DISubroutineType(types: !5)
  !5 = !{null}
  !6 = !DILocalVariable(name: "x", scope: !3, file: !1, line: 1, type: !7)
  !7 = !DIBasicType(name: "bool", size: 8, encoding: DW_ATE_boolean)
  !8 = !DILocation(line: 1, scope: !3)
...
---
name: f
body: |
  bb.4.entry (align 16, max-bytes-for-alignment 7, bb_id 17 3):
    liveins: $w0:0x01
    liveins: $x1:0x02
    %8:_(i32) = COPY $w0
    %0:_(i1) = G_TRUNC %8
    DBG_VALUE %0, 0, !6, !DIExpression(), debug-location !8
    G_BRCOND %0, %bb.8.yes
  bb.7:
    G_BR %bb.8.yes
  bb.8.yes:
    %1:_(i1) = G_PHI %0, %bb.4.entry, %0, %bb.7, %0, %bb.10
  bb.9:
    successors:
  bb.10:
    successors: %bb.4.entry(10)
    successors: %bb.8.yes(0x14)
    liveins: $nzcv
    Bcc 0, %bb.4.entry, implicit $nzcv
    B %bb.8.yes
  bb.11:
    liveins: $nzcv
    Bcc 0, %bb.4.entry, implicit $nzcv
  bb.12:
    RET_ReallyLR
...
""")
        f = self.cli("analyze", self.path)["functions"]["f"]
        entry, no, yes, exit_block, explicit, target, last = f["blocks"]
        self.assertEqual(entry["irBlock"], "%ir-block.entry")
        self.assertEqual(entry["alignment"], 16)
        self.assertEqual(entry["maxBytesForAlignment"], 7)
        self.assertEqual(entry["bbId"], {"baseId": 17, "cloneId": 3})
        self.assertEqual(entry["liveInMasks"], {"$w0": 1, "$x1": 2})
        self.assertEqual(entry["successors"], ["%bb.8", "%bb.7"])
        # LLVM infers a successor list that the text does not have.
        self.assertEqual(entry["successorSource"], "llc")
        self.assertEqual(no["successors"], ["%bb.8"])
        self.assertEqual(yes["successors"], ["%bb.9"])
        self.assertEqual(yes["predecessors"], ["%bb.4", "%bb.7", "%bb.10"])
        phi = next(i for i in f["body"] if i["opcode"] == "G_PHI")
        self.assertEqual(phi["incoming"][0], dict(value="%0", block="%bb.4"))
        self.assertEqual(exit_block["successors"], [])
        self.assertEqual(exit_block["successorSource"], "printed")
        self.assertEqual(explicit["weights"], {"%bb.4": 10, "%bb.8": 20})
        self.assertEqual(target["successors"], ["%bb.4", "%bb.12"])
        self.assertEqual(target["successorSource"], "llc")
        self.assertEqual(last["successors"], [])

    @unittest.skipUnless(os.environ.get("GMIR_LLC"), "set GMIR_LLC to recover the target CFG")
    def test_canonical_successors(self):
        self.path.write_text("""---
name: f
body: |
  bb.5:
    liveins: $nzcv
    Bcc 0, %bb.9, implicit $nzcv
  bb.7:
    RET_ReallyLR
  bb.9:
    RET_ReallyLR
...
""")
        f = self.cli("analyze", self.path, "--llc", os.environ["GMIR_LLC"],
                     "--mtriple", "aarch64")["functions"]["f"]
        entry, no, yes = f["blocks"]
        self.assertEqual(entry["successorSource"], "llc")
        self.assertEqual(entry["successors"], ["%bb.9", "%bb.7"])
        self.assertEqual(no["predecessors"], ["%bb.5"])
        self.assertEqual(yes["predecessors"], ["%bb.5"])
