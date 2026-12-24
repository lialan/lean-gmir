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
        self.path.write_text("""---
name: f
body: |
  bb.0:
    %0:gr32 = MOV32rm %stack.2, 1, $noreg, 0, $noreg :: (load (s32) from %stack.2)
    %1:gr32 = ADD32ri8 %0(tied-def 0), 1, implicit-def dead $eflags
    %2:_(p0) = G_GLOBAL_VALUE target-flags(foo, bar) @global
    %3:_(i8) = G_LOAD %2 :: (load (i8) from %ir."!range !0, align 8")
...
""")
        f = self.cli("analyze", self.path)["functions"]["f"]
        _, load, add, glob, other = f["body"]
        self.assertEqual(load["frameIndices"], ["%stack.2"])
        self.assertNotIn("%stack", f["registers"])
        self.assertNotIn("$noreg", f["registers"])
        self.assertEqual(other["memory"][0]["address"], '%ir."!range !0, align 8"')
        self.assertEqual(add["operands"][1]["tiedDef"], 0)
        self.assertEqual(add["defs"], ["%1", "$eflags"])
        self.assertEqual(glob["symbols"], ["@global"])
        self.assertEqual(glob["targetFlags"], ["foo, bar"])
        self.assertEqual(other["memory"][0]["metadata"], {})
        self.assertNotIn("align", other["memory"][0])

    def test_snapshots(self):
        snapshot = """# *** IR Dump After IRTranslator (ir-translator) ***:
# Machine code for function f: IsSSA, TracksLiveness
Function Live Ins: $w0
bb.1.entry:
  successors: %bb.2(0x80000000)
  %0:_(i32)= COPY $w0
  %1:_(i32) = nuw nsw G_ADD %0:_, %0:_, debug-location !4
  G_BR %bb.2
bb.2:
; predecessors: %bb.1
  INLINEASM &"mov $0, %0 = ; :: ", 1, implicit-def dead $w1
  RET_ReallyLR implicit $w0
# End machine code for function f.
"""
        self.path.write_text(snapshot + snapshot.replace("ir-translator", "legalizer")
                             .replace("nuw nsw G_ADD", "G_SUB"))
        group = self.cli("analyze", self.path)["snapshots"]["f"]
        self.assertEqual([f["body"][4]["opcode"] for f in group], ["G_ADD", "G_SUB"])
        f = self.cli("analyze", self.path, "--pass", "ir-translator")["functions"]["f"]
        self.assertEqual(f["body"][4]["flags"], ["nuw", "nsw"])
        self.assertEqual(f["body"][4]["debug-location"], "!4")
        self.assertEqual(f["blocks"][0]["weights"], {"%bb.2": 1 << 31})
        self.assertEqual(f["blocks"][1]["predecessors"], ["%bb.1"])
        self.assertEqual(f["registers"]["%0"]["uses"], [4, 4])
        self.assertEqual(f["body"][-2]["defs"], ["$w1"])
        self.assertEqual(f["body"][-2]["uses"], [])
        self.assertNotIn("%bb", f["registers"])
        self.cli("analyze", self.path, "--rewrite", CTLZ, code=2)
        self.cli("analyze", self.path, "--pass", "missing", code=2)

    def test_yaml_tables(self):
        self.path.write_text("""---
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
    INLINEASM &"mov $0, $1", sideeffect attdialect, regdef:GPR32common, def %17, reguse:GPR32common, %18
    %0:gpr = G_JUMP_TABLE %jump-table.1
    G_BRJT %0, %jump-table.1, %17
  bb.1:
    %1:gpr64common = ADRP target-flags(aarch64-page) %const.0
  bb.2:
    %2:gpr = COPY %1.sub_32
    %3:gpr = LDRXui %fixed-stack.0, 0 :: (load unknown-size from %fixed-stack.0)
...
""")
        f = self.cli("analyze", self.path)["functions"]["rich"]
        self.assertEqual(f["frameObjects"]["%fixed-stack.0"]["size"], 8)
        self.assertIsNone(f["frameObjects"]["%stack.0"]["size"])
        self.assertEqual(f["jumpTables"]["%jump-table.0"], ["%bb.1", "%bb.2", "%bb.1"])
        self.assertEqual(f["jumpTables"]["%jump-table.1"], ["%bb.2"])
        self.assertEqual(f["constantPool"]["%const.0"], dict(value="double 9.612500e+00", align=8))
        asm = f["body"][1]
        self.assertEqual(asm["asmFlags"], ["sideeffect", "attdialect"])
        self.assertEqual(asm["asmOperands"], ["regdef:GPR32common", "reguse:GPR32common"])
        self.assertEqual(asm["defs"], ["%17"])
        self.assertEqual(asm["uses"], ["%18"])
        self.assertEqual(f["body"][-2]["operands"][1]["subregister"], "sub_32")
        self.assertEqual(f["body"][-1]["memory"][0]["type"], "unknown-size")

    def test_machine_preamble(self):
        self.path.write_text("""# Machine code for function rich: IsSSA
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
bb.1:
  %0:_(i32) = COPY $w0
  INLINEASM &"mov $0, $1" [sideeffect] [attdialect], $0:[regdef:GPR32common], def %17:gpr32common, $1:[reguse tiedto:$0], %0:gpr32common
  %1:_(p0) = G_JUMP_TABLE %jump-table.0
  G_BRJT %1, %jump-table.0, %0
bb.2:
  RET_ReallyLR
# End machine code for function rich.
""")
        f = self.cli("analyze", self.path)["functions"]["rich"]
        self.assertEqual(f["frameObjects"]["%fixed-stack.0"]["spOffset"], 0)
        self.assertTrue(f["frameObjects"]["%fixed-stack.1"]["dead"])
        self.assertEqual(f["frameObjects"]["%stack.0"],
                         dict(index=0, stackId=2, size=None, align=1, spOffset=-32))
        self.assertEqual(f["savePoints"], ["%bb.1"])
        self.assertEqual(f["restorePoints"], [])
        self.assertEqual(f["jumpTables"], {"%jump-table.0": ["%bb.1", "%bb.2", "%bb.1"],
                                           "%jump-table.1": []})
        self.assertEqual(f["constantPool"]["%const.0"], dict(value="double 1.000000e-04", align=8))
        self.assertEqual(f["liveInCopies"], {"$w0": "%0"})
        asm = next(i for i in f["body"] if i.get("opcode") == "INLINEASM")
        self.assertEqual(asm["defs"], ["%17"])
        self.assertEqual(asm["uses"], ["%0"])
        self.assertEqual(asm["asmFlags"], ["sideeffect", "attdialect"])
        self.assertEqual(asm["asmOperands"], ["regdef:GPR32common", "reguse tiedto:$0"])
        self.assertNotIn("$0", f["registers"])

    def test_machine_annotations(self):
        self.path.write_text("""# Machine code for function foo::test: IsSSA
0B\tbb.1.entry (align 16, bb_id 42):
  successors: %bb.2(0x30000000), %bb.3(0x50000000); %bb.2(37.50%), %bb.3(62.50%)
16B\t  BL @bar, <regmask $fp $lr and 92 more...>, implicit-def dead $lr, implicit $sp
bb.2:
  %0:_(i32) = G_PHI %1:_(i32), %bb.1, %2:_(i32), %bb.3
bb.3:
  BUNDLE implicit-def $w0 {
    $w0 = COPY $w1
  }
  ; Irreducible loop header weight: 17
# End machine code for function foo::test.
""")
        f = self.cli("analyze", self.path)["functions"]["foo::test"]
        entry, join, last = f["blocks"]
        self.assertEqual(entry["attributes"], ["align 16", "bb_id 42"])
        self.assertEqual(entry["successors"], ["%bb.2(0x30000000)", "%bb.3(0x50000000)"])
        self.assertEqual(join["predecessors"], ["%bb.1"])
        self.assertEqual(last["bundles"], [dict(start=6, end=8)])
        self.assertEqual(last["loopHeaderWeight"], 17)
        call = f["body"][2]
        self.assertEqual(call["slotIndex"], "16B")
        self.assertEqual(call["registerMasks"], ["<regmask $fp $lr and 92 more...>"])
        self.assertEqual(call["uses"], ["$sp"])
        self.assertEqual(call["defs"], ["$lr"])
        self.assertEqual(f["body"][4]["incoming"][1], dict(value="%2:_(i32)", block="%bb.3"))

    def test_assertion_import(self):
        self.path.write_text("""---
name: f
body: |
  bb.0:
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
  !0 = !{i8 -4, i8 9, i8 32, i8 40}
...
---
name: f
registers:
  - { id: 0, class: _, preferred-register: '' }
frameInfo:
  stackSize: 32
body: |
  bb.0:
    %p:_(p0) = COPY $x0
    %x:_(i8) = G_LOAD %p :: (load (i8) from %ir.p + 8, align 8, !range !0)
    %r:_(i8) = G_ATOMIC_CMPXCHG %p, %x, %x :: (volatile load store syncscope("agent") acq_rel acquire (i8) on %ir.p, addrspace 1)
...
""")
        f = self.cli("analyze", self.path)["functions"]["f"]
        self.assertEqual(f["properties"]["registers"][0]["class"], "_")
        self.assertEqual(f["properties"]["frameInfo"]["stackSize"], "32")
        load, atomic = [i["memory"][0] for i in f["body"] if "memory" in i]
        self.assertEqual(load["offset"], 8)
        self.assertEqual(load["intervals"]["halfOpen"], [[252, 9], [32, 40]])
        self.assertEqual(atomic["ordering"], "acq_rel")
        self.assertEqual(atomic["failureOrdering"], "acquire")
        self.assertEqual(atomic["syncscope"], "agent")
        self.assertEqual(atomic["addrspace"], 1)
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
        self.path.write_text("""---
name: f
body: |
  bb.0."x:y":    BUNDLE { ; a comment
    /* Epilogue */
    undef %dst.qsub0:qqqq = COPY %src.dsub_1 /* %extra */
    %1:gpr = COPY %const
    %2:gpr = COPY %src.isub_hi, pre-instr-symbol <mcsymbol "a,b">
  }
  bb.1:    S_ENDPGM 0
...
""")
        f = self.cli("analyze", self.path)["functions"]["f"]
        ops = [i for i in f["body"] if "opcode" in i]
        self.assertEqual([i["opcode"] for i in ops], ["BUNDLE", "COPY", "COPY", "COPY", "S_ENDPGM"])
        self.assertEqual(f["blocks"][0]["label"], 'bb.0."x:y"')
        self.assertEqual(ops[1]["defs"], ["%dst"])
        self.assertEqual(ops[1]["uses"], ["%src"])
        self.assertEqual([x["subregister"] for x in ops[1]["operands"]], ["qsub0", "dsub_1"])
        self.assertEqual(ops[2]["uses"], ["%const"])
        self.assertEqual(ops[3]["pre-instr-symbol"], '<mcsymbol "a,b">')
        self.assertEqual(ops[-1]["block"], "bb.1")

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
        self.path.write_text("""---
 name: test
 callSites:
   - { bb: '%bb.0', offset: 1, fwdArgRegs: [] }
 calledGlobals:
   - bb: '%bb.0'
     offset: 1
     callee: fn
     flags: 0
 body: |
   bb.0:
     liveins: $x0:0x00000003
     %0:_(i32) = G_CONSTANT i32 -5
     BL @"quoted name", csr_aarch64_aapcs, implicit $x0
     %1:_(i1) = G_ICMP intpred(ult), %0, %0
     %2:_(i32) = G_INTRINSIC intrinsic(@llvm.example), %0
     %3:_(<2 x i32>) = G_SHUFFLE_VECTOR %a, %a, shufflemask(1, undef)
     DBG_INSTR_REF !5, !DIExpression(), dbg-instr-ref(7, 2), debug-location !8
     %4:gpr = LDR %const.0
 constants:
   - id: 0
     value: 'float 1.000000e+00'
     alignment: 4
...
""")
        f = self.cli("analyze", self.path)["functions"]["test"]
        self.assertEqual(f["constantPool"]["%const.0"]["align"], 4)
        _, _, lit, call, compare, intrinsic, shuffle, debug, load = f["body"]
        self.assertEqual(lit["immediates"], ["i32 -5"])
        self.assertEqual(call["registerMasks"], ["csr_aarch64_aapcs"])
        self.assertEqual(call["symbols"], ['@"quoted name"'])
        self.assertEqual(call["callSite"]["offset"], "1")
        self.assertEqual(call["calledGlobal"]["callee"], "fn")
        self.assertEqual(compare["intpred"], ["ult"])
        self.assertEqual(intrinsic["intrinsic"], ["@llvm.example"])
        self.assertEqual(shuffle["shufflemask"], ["1", "undef"])
        self.assertEqual(debug["dbg-instr-ref"], ["7", "2"])
        self.assertEqual(load["constantPool"], ["%const.0"])

    def test_nested_call_sites(self):
        self.path.write_text("""---
name: foo
callSites:
  - {bb: '%bb.0', offset: 0, fwdArgRegs:
      - { arg: 0, reg: '$w0' }
      - { arg: 1, reg: '$w1' } }
  - { bb: '%bb.0', offset: 1 }
constants:
  - id: 0
    value: 'double 3.250000e+00'
body: |
  bb.0:
    BL @a, implicit $w0, implicit $w1
    BL @b
...
""")
        f = self.cli("analyze", self.path)["functions"]["foo"]
        self.assertEqual(f["constantPool"]["%const.0"], {"value": "double 3.250000e+00"})
        _, a, b = f["body"]
        self.assertEqual(a["callSite"]["fwdArgRegs"][1], {"arg": "1", "reg": "'$w1'"})
        self.assertNotIn("fwdArgRegs", b["callSite"])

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
        self.path.write_text("""--- |
  @0 = global i32 0
  define void @1() { ret void }
  define void @"2"() { ret void }
  define void @2() { ret void }
...
---
name: ''
---
name: '2'
---
name: ''
...
""")
        functions = self.cli("analyze", self.path)["functions"]
        self.assertEqual(set(functions), {"1", '"2"', "2"})
        self.row.write_text('name: @1\nname: @"2"\nname: @2\n')
        self.assertEqual(self.cli("analyze", self.path, self.row)["functions"], functions)
        self.path.write_text(self.path.read_text().replace("define void @2()", "define void @bar()"))
        self.cli("analyze", self.path, code=2)
        self.path.write_text("# Machine code for function : IsSSA\nbb.0:\n  RET\n"
                             "# End machine code for function .\n" * 2)
        self.assertEqual(len(self.cli("analyze", self.path)["snapshots"][""]), 2)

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
        self.path.write_text("".join(f"---\nname: {yaml}\nbody: |\n  bb.0:\n"
                                     "    %0:_(i8) = COPY $w0\n...\n" for yaml, _, _ in names))
        self.row.write_text("".join(f"name: @{ir}\n  %0:_ KnownBits:{i:08b} SignBits:1 IsKnownNeverZero:0\n"
                                    for i, (_, ir, _) in enumerate(names)))
        functions = self.cli("analyze", self.path, self.row)["functions"]
        self.assertEqual({k: f["registers"]["%0"]["KnownBits"] for k, f in functions.items()},
                         {k: f"{i:08b}" for i, (_, _, k) in enumerate(names)})
        result = self.cli("analyze", self.path, self.row, "--function", r'@"a\22b"')
        self.assertEqual(list(result["functions"]), ['a"b'])
        self.path.write_text('# Machine code for function @f: IsSSA\nbb.0:\n  RET\n')
        self.assertEqual(list(self.cli("analyze", self.path)["functions"]), ["@f"])

    def test_directives_and_symbols(self):
        self.path.write_text("""# Machine code for function unwind: TracksLiveness
bb.0:
  liveins: $x0:0x00000003
  frame-setup CFI_INSTRUCTION def_cfa $w29, 32, debug-location !7
  CFI_INSTRUCTION register $w19, $w20
  EH_LABEL <mcsymbol $tmp>
  %0:gpr = ADRP target-flags(aarch64-page) @"a + 4" - 8
  %1:gpr = MOV target-index(wasm-local) + 2
  %2:gpr = MOV blockaddress(@unwind, %ir-block."a,b") + 12
  %3:gpr = COPY $x0, debug-instr-number 7
  DBG_INSTR_REF !3, !DIExpression(DW_OP_plus_uconst, 4), dbg-instr-ref(7, 0), debug-location !8
# End machine code for function unwind.
""")
        f = self.cli("analyze", self.path)["functions"]["unwind"]
        _, _, cfa, reg, label, addr, local, block, copy, dbg = f["body"]
        self.assertEqual(cfa["cfi"], dict(directive="def_cfa", operands=["$w29", "32"]))
        self.assertEqual(cfa["debug-location"], "!7")
        self.assertEqual(reg["cfi"]["operands"], ["$w19", "$w20"])
        self.assertEqual(label["mcSymbols"], ["$tmp"])
        self.assertEqual(set(f["registers"]), {"$x0", "%0", "%1", "%2", "%3"})
        self.assertEqual(f["blocks"][0]["liveInMasks"], {"$x0": 3})
        self.assertEqual(addr["offsets"], [{"argument": 0, "offset": -8}])
        self.assertEqual(local["target-index"], ["wasm-local"])
        self.assertEqual(local["offsets"][0]["offset"], 2)
        self.assertEqual(block["blockaddress"], ["@unwind", '%ir-block."a,b"'])
        self.assertEqual(block["irValues"], ['%ir-block."a,b"'])
        self.assertEqual(dbg["metadataOperands"], ["!3", "!DIExpression(DW_OP_plus_uconst, 4)"])
        self.assertEqual(f["body"][f["debugInstructions"]["7"]], copy)

    def test_printed_types_and_locations(self):
        self.path.write_text("""# Machine code for function nested: IsSSA
bb.0:
  %0:_(i1024) = G_LOAD %p, debug-location !7 :: (load (i1024)); C:\\demo.c:12:4 @[ lib.h:8 @[ main.c:32:5 ] ]
  %1:_(ppcf128) = G_IMPLICIT_DEF
  DBG_VALUE %0, 0, !"var", !DIExpression(), debug-location !9; foo.c:7 line no:3 indirect
  RET_ReallyLR
# End machine code for function nested.
""")
        f = self.cli("analyze", self.path)["functions"]["nested"]
        self.assertEqual(f["registers"]["%0"]["type"], "i1024")
        self.assertEqual(f["registers"]["%1"]["type"], "ppcf128")
        load, _, dbg = f["body"][1:4]
        self.assertEqual(load["memory"][0]["type"], "i1024")
        self.assertEqual(load["sourceLocations"], [
            dict(file=r"C:\demo.c", line=12, column=4),
            dict(file="lib.h", line=8), dict(file="main.c", line=32, column=5)])
        self.assertEqual(dbg["sourceLocations"], [dict(file="foo.c", line=7)])
        self.assertEqual(dbg["debugVariable"], dict(line=3, indirect=True))

    def test_header_references(self):
        self.path.write_text("""--- |
  !0 = distinct !DISubprogram(name: "fn")
  !1 = !DILocalVariable(name: "x", scope: !0)
  !2 = !DILocation(line: 3, scope: !0)
  !3 = !DIExpression()
  !4 = !DILocalVariable(name: "unrelated", scope: !0)
...
---
name: fn
registers:
  - { id: 7, class: gpr, preferred-register: '$w1', flags: [  ] }
liveins:
  - { reg: '$w0', virtual-reg: '%7' }
  - { reg: '$w2', virtual-reg: '' }
entry_values:
  - { entry-value-register: '$x22', debug-info-variable: '!1',
      debug-info-expression: '!DIExpression(DW_OP_LLVM_entry_value, 1)',
      debug-info-location: '!DILocation(line: 4, scope: !0)' }
  - { entry-value-register: '$x22', debug-info-location: '!2' }
stack:
  - { id: 0, debug-info-expression: '!3', name: 'not!4' }
fixedStack:
  - { id: 0, debug-info-location: '!5' }
machineMetadataNodes:
  - '!5 = !DILocation(line: 5, scope: !0)'
body: |
  bb.0:
    %7:gpr(i32) = COPY $w0
...
""")
        f = self.cli("analyze", self.path)["functions"]["fn"]
        self.assertEqual(set(f["metadataNodes"]), {"!0", "!1", "!2", "!3", "!5"})
        self.assertEqual(f["liveInCopies"], {"$w0": "%7"})
        reg = f["registers"]["%7"]
        self.assertEqual(f["properties"]["registers"][reg["declaration"]]["class"], "gpr")
        self.assertEqual(reg["definitions"], [1])
        self.assertEqual(f["registers"]["$x22"]["entryValues"], [0, 1])
        self.assertNotIn("uses", f["registers"]["$x22"])
        self.assertEqual(f["frameObjects"]["%fixed-stack.0"]["debug"]["location"], "!5")
        self.assertEqual(f["frameObjects"]["%stack.0"]["debug"]["expression"], "!3")

    def test_metadata_references(self):
        self.path.write_text("""--- |
  !0 = !DIFile(filename: "a,b;!99.c", directory: "/")
  !1 = distinct !DISubprogram(name: "foo", file: !0)
  !2 = !DILocation(line: 9, column: 3, scope: !1)
  !3 = !{i8 1, i8 7}
  !99 = !{!"unrelated"}
...
---
name: foo
machineMetadataNodes:
  - '!3 = distinct !{!3, !"domain"}'
  - '!4 = !{!3}'
body: |
  bb.0:
    %x:_(i8) = G_LOAD %p, debug-location !DILocation(line: 0, scope: !1, inlinedAt: !2) :: (load (i8) from %ir.p, !alias.scope !4)
    %y:_(i8) = G_LOAD %p, debug-location !2 :: (load (i8) from %ir.p, !range !3)
...
---
name: bar
body: |
  bb.0:
    %x:_(i8) = G_LOAD %p :: (load (i8) from %ir.p, !range !3)
...
""")
        functions = self.cli("analyze", self.path)["functions"]
        foo, bar = functions["foo"], functions["bar"]
        _, x, y = foo["body"]
        self.assertEqual(x["debug-location"], "!DILocation(line: 0, scope: !1, inlinedAt: !2)")
        self.assertEqual(x["debugLocation"], dict(line="0", scope="!1", inlinedAt="!2"))
        self.assertEqual(y["debugLocation"], dict(line="9", column="3", scope="!1"))
        nodes = foo["metadataNodes"]
        self.assertEqual(set(nodes), {"!0", "!1", "!2", "!3", "!4"})
        self.assertEqual(nodes["!0"]["fields"]["filename"], '"a,b;!99.c"')
        self.assertEqual(nodes["!4"]["references"], ["!3"])
        self.assertEqual(nodes["!3"]["references"], ["!3"])
        self.assertNotIn("range", foo["registers"]["%y"])
        self.assertEqual(set(bar["metadataNodes"]), {"!3"})
        self.assertEqual(bar["registers"]["%x"]["range"]["halfOpen"], [[1, 7]])

    def test_function_scoped_metadata(self):
        self.path.write_text("""--- |
  !1 = !{!"module"}
...
---
name: f
machineMetadataNodes:
  - '!3 = !{i8 -4, i8 9}'
body: |
  bb.0:
    %x:_(i8) = G_LOAD %p :: (load (i8) from %ir.p, !range !3)
...
---
name: g
machineMetadataNodes:
  - '!3 = !{i8 1, i8 5}'
body: |
  bb.0:
    %x:_(i8) = G_LOAD %p :: (load (i8) from %ir.p, !range !3)
...
""")
        self.row.write_text("ret %x(i8)\n=>\nret %x\n")
        for name, pair in [("f", "252, 9"), ("g", "1, 5")]:
            text = self.cli("analyze", self.path, "--function", name, "--rewrite", self.row, raw=True)
            self.assertEqual(text, f"pre ranges(%x, {pair})\n" + self.row.read_text())

    def test_inline_ir_address(self):
        address = "`ptr getelementptr inbounds ([13 x i8], ptr @bArray, i32 0, i32 5)`"
        self.path.write_text(f"""---
name: f
body: |
  bb.0:
    %0:_(i8) = G_LOAD %p :: (load (i8) from {address} + 4, align 4, !tbaa !3)
...
""")
        mmo = self.cli("analyze", self.path)["functions"]["f"]["body"][1]["memory"][0]
        self.assertEqual((mmo["address"], mmo["offset"]), (address, 4))
        self.assertEqual(mmo["metadata"], {"tbaa": "!3"})

    def test_nested_properties(self):
        self.path.write_text("""---
name: f
frameInfo:
  stackSize: 16
  savePoint:
    - point: '%bb.1'
      registers:
        - '$rbx'
        - '$r12'
    - point: '%bb.2'
  restorePoint: []
machineFunctionInfo:
  mode:
    ieee: true
  other:
    ieee: false
callSites:
  - { bb: '%bb.1', offset: 0, fwdArgRegs: [], calleeTypeIds:
      [ 1234, 5678 ] }
  - { bb: '%bb.2', offset: 0, fwdArgRegs:
      - { arg: 1, reg: '$w1' }, calleeTypeIds: [ 789 ] }
prefetch-targets: [ 'bb_id 1, 0, 1', 'bb_id 1, 2, 3' ]
body: |
  bb.1:
    BLR $x0
  bb.2:
    BLR $x1
...
""")
        f = self.cli("analyze", self.path)["functions"]["f"]
        frame = f["properties"]["frameInfo"]
        self.assertEqual(frame["stackSize"], "16")
        self.assertEqual(frame["savePoint"], [
            {"point": "'%bb.1'", "registers": ["'$rbx'", "'$r12'"]}, {"point": "'%bb.2'"}])
        self.assertEqual(frame["restorePoint"], [])
        self.assertEqual(f["properties"]["machineFunctionInfo"],
                         {"mode": {"ieee": "true"}, "other": {"ieee": "false"}})
        self.assertEqual(f["prefetchTargets"][1], dict(baseId=1, cloneId=2, callsiteIndex=3))
        first, second = [i["callSite"] for i in f["body"] if "opcode" in i]
        self.assertEqual(first["fwdArgRegs"], [])
        self.assertEqual(first["calleeTypeIds"], [1234, 5678])
        self.assertEqual(second["fwdArgRegs"], [{"arg": "1", "reg": "'$w1'"}])
        self.assertEqual(second["calleeTypeIds"], [789])

    def test_debug_references(self):
        self.path.write_text("""---
name: f
debugValueSubstitutions:
  - { srcinst: 2, srcop: 0, dstinst: 3, dstop: 1, subreg: 2 }
  - { srcinst: 3, srcop: 1, dstinst: 1, dstop: 0, subreg: 0 }
body: |
  bb.0:
    %0:gr16 = MOV16ri 1, debug-instr-number 1
    DBG_INSTR_REF !7, !DIExpression(), dbg-instr-ref(2, 0), dbg-instr-ref(1, 0), dbg-instr-ref(4, 0)
...
""")
        f = self.cli("analyze", self.path)["functions"]["f"]
        a, b, c = f["body"][2]["debugReferences"]
        self.assertEqual(a["reference"], ["2", "0"])
        self.assertEqual([s["subreg"] for s in a["substitutions"]], ["2", "0"])
        self.assertEqual(a["definition"], 1)
        self.assertEqual(b["definition"], 1)
        self.assertNotIn("definition", c)

    def test_simplified_successors(self):
        self.path.write_text("""---
name: f
body: |
  bb.4.entry (align 16, max-bytes-for-alignment 7, bb_id 17 3):
    liveins: $w0:0x01
    liveins: $x1:0x02
    %0:_(i1) = COPY $w0
    G_BRCOND %0, %bb.8.yes
    DBG_VALUE %0, 0, !1, !DIExpression()
  bb.7:
    G_BR %bb.8.yes
  bb.8.yes:
    %1:_(i1) = G_PHI %0, %bb.4.entry, %0, %bb.7
  bb.9:
    successors:
  bb.10:
    successors: %bb.4.entry(10)
    successors: %bb.8.yes(0x14)
  bb.11:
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
        self.assertEqual(entry["successorSource"], "inferred")
        self.assertEqual(no["successors"], ["%bb.8"])
        self.assertEqual(yes["successors"], ["%bb.9"])
        self.assertEqual(yes["predecessors"], ["%bb.4", "%bb.7", "%bb.10"])
        phi = next(i for i in f["body"] if i.get("opcode") == "G_PHI")
        self.assertEqual(phi["incoming"][0], dict(value="%0", block="%bb.4"))
        self.assertEqual(exit_block["successors"], [])
        self.assertEqual(exit_block["successorSource"], "printed")
        self.assertEqual(explicit["weights"], {"%bb.4": 10, "%bb.8": 20})
        self.assertEqual(target["successors"], ["%bb.4"])
        self.assertEqual(target["successorSource"], "partial")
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
