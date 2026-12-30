import difflib
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
import gisel
import live_ir
import live_pr
import mir
from tests.live_repo import verify
from tests import native_report
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

MIR = """# RUN: llc -mtriple=aarch64 -run-pass=legalizer %s -o - | FileCheck %s
---
name: identity
body: |
  bb.0:
    liveins: $w0
    ; CHECK-LABEL: name: identity
    ; CHECK: liveins: $w0
    ; CHECK-NEXT: {{  $}}
    ; CHECK-NEXT: [[COPY:%[0-9]+]]:_(i32) = COPY $w0
    ; CHECK-NEXT: $w0 = COPY [[COPY]](i32)
    ; CHECK-NEXT: RET_ReallyLR implicit $w0
    %x:_(i32) = COPY $w0
    %y:_(i32) = G_ADD %x, i32 0
    $w0 = COPY %y
    RET_ReallyLR implicit $w0
...
"""
PR = dict(head=dict(sha="a"*40), base=dict(sha="b"*40), changed_files=1)
FILE = dict(filename="llvm/test/CodeGen/AArch64/identity.mir", status="added")


FPR = """# RUN: llc -mtriple=aarch64 -run-pass=instruction-select %s -o - | FileCheck %s
---
name: lanes
legalized: true
regBankSelected: true
body: |
  bb.1:
    liveins: $d0
    ; CHECK-LABEL: name: lanes
    ; CHECK: liveins: $d0
    ; CHECK-NEXT: [[V:%[0-9]+]]:fpr64 = COPY $d0
    ; CHECK-NEXT: [[P:%[0-9]+]]:fpr128 = IMPLICIT_DEF
    ; CHECK-NEXT: [[Q:%[0-9]+]]:fpr128 = INSERT_SUBREG [[P]], [[V]], %subreg.dsub
    ; CHECK-NEXT: [[A:%[0-9]+]]:fpr16 = COPY [[Q]].hsub
    ; CHECK-NEXT: [[B:%[0-9]+]]:fpr16 = DUPi16 [[Q]], 1
    ; CHECK-NEXT: [[C:%[0-9]+]]:fpr16 = DUPi16 [[Q]], 2
    ; CHECK-NEXT: [[D:%[0-9]+]]:fpr16 = DUPi16 [[Q]], 3
    ; CHECK-NEXT: $h0 = COPY [[A]]
    ; CHECK-NEXT: $h1 = COPY [[B]]
    ; CHECK-NEXT: $h2 = COPY [[C]]
    ; CHECK-NEXT: $h3 = COPY [[D]]
    ; CHECK-NEXT: RET_ReallyLR implicit $h0, implicit $h1, implicit $h2, implicit $h3
    %0:fpr(<8 x i8>) = COPY $d0
    %1:fpr(i16), %2:fpr(i16), %3:fpr(i16), %4:fpr(i16) = G_UNMERGE_VALUES %0(<8 x i8>)
    $h0 = COPY %1(i16)
    $h1 = COPY %2(i16)
    $h2 = COPY %3(i16)
    $h3 = COPY %4(i16)
    RET_ReallyLR implicit $h0, implicit $h1, implicit $h2, implicit $h3
...
"""
FPR8 = (FPR.replace("<8 x i8>", "i32").replace("$d0", "$s0").replace("fpr64", "fpr32")
        .replace("dsub", "ssub").replace("16", "8").replace("hsub", "bsub").replace("$h", "$b"))


def legal(text):
    """LLVM accepts no literal operand of G_ADD or G_XOR. Give each literal its own G_CONSTANT, in the input and in the expectation."""
    text = re.sub(r"^( +)(%.*) = (.*G_\w+) (%\w+), i32 (\d+)$", r"\1%c\5:_(i32) = G_CONSTANT i32 \5\n\1\2 = \3 \4, %c\5",
                  text, flags=re.M)
    return re.sub(r"^( +; \w+-NEXT: )(.*) = (.*G_\w+) (\[\[\w+\]\]), i32 (\d+)$",
                  r"\1[[C\5:%[0-9]+]]:_(i32) = G_CONSTANT i32 \5\n\1\2 = \3 \4, [[C\5]]", text, flags=re.M)


def expected(report):
    """The runs that compare the input of a test with its FileCheck lines, and not the outputs of the two compilers."""
    return [run for run in report["runs"] if run["comparison"] == "expected_mir_refines_input"]


class FPRSelection(unittest.TestCase):
    @native_report.retired("the partial verdict SLICE_PROVED for FileCheck lines that LLVM does not accept as MIR")
    @real_library_check
    def test_live_slice_direction(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [{FILE["filename"]: FPR}])
            report = json.loads((Path(data["output"])/"report.json").read_bytes())
            row = report["runs"][0]["functions"]["lanes"]
            self.assertEqual(data["checkedDirections"], {"PROVED": 1})
            self.assertEqual(row["classification"], "FORWARD_PROVED_REVERSE_UNSUPPORTED")
            self.assertEqual(row["status"], "SLICE_PROVED")
            self.assertEqual(row["forward"]["replay"], "ACCEPTED")
            self.assertEqual(row["forward"]["proof"]["model"], "fprUnmerge")
            self.assertEqual(row["reverse"]["status"], "UNSUPPORTED")
            self.assertNotIn("replay", row["reverse"])

    def analyze(self, text, directory=None):
        run, = live_pr.analyze(FILE, text, directory, {})
        return run.get("functions", {}).get("lanes", run)

    def test_shared_insert(self):
        row = self.analyze(FPR)
        self.assertEqual(row["status"], "SLICE_PENDING")
        self.assertEqual(mir.read_rewrite(row["obligation"])[1]["model"], "fprUnmerge")
        self.assertEqual(len(row["boundary"]["source"]), 4)

    def test_byte_lanes(self):
        with patch.object(gisel, "refinement", return_value={"status": "PROVED"}) as prove:
            self.assertEqual(self.analyze(FPR8)["status"], "SLICE_PROVED")
            rewrite = prove.call_args.args[-1]
        self.assertEqual(mir.read_rewrite(rewrite)[1]["model"], "fprUnmerge")
        for old, new in [("ssub", "dsub"), ("bsub", "hsub"), ("DUPi8", "DUPi16"),
                         ("Q, 3", "Q, 4"), ("Q, 2", "P, 2"), ("%checkC:", "%checkB:")]:
            with self.subTest(old=old), self.assertRaises(mir.Unsupported):
                mir.read_rewrite(rewrite.replace(old, new))

    def test_wider_return(self):
        text = FPR8.replace("RET_ReallyLR implicit $b0, implicit $b1, implicit $b2, implicit $b3",
                            "RET_ReallyLR implicit $d0")
        lines = gisel.functions(text, "dump", banked=True)["lanes"]
        rewrite, boundary = live_pr.fpr_slice("lanes", lines, "CHECK")
        self.assertNotIn("RET_ReallyLR", rewrite)
        self.assertEqual(boundary["scope"], "FPR lane extraction only")

    def test_separate_inserts(self):
        lines = gisel.functions(FPR, "dump", banked=True)["lanes"]
        rewrite, _ = live_pr.fpr_slice("lanes", lines, "CHECK")
        pad = rewrite[rewrite.index("%checkP:"):rewrite.index("%checkA:")]
        copies = [pad.replace("%checkP", f"%p{i}").replace("%checkQ", f"%q{i}") for i in (2, 3)]
        rewrite = rewrite.replace(pad, pad + "".join(copies))
        for i in (2, 3):
            rewrite = rewrite.replace(f"%checkQ, {i}", f"%q{i}, {i}")
        self.assertEqual(mir.read_rewrite(rewrite)[1]["model"], "fprUnmerge")
        with self.assertRaises(mir.Unsupported):
            mir.read_rewrite(rewrite.replace("%q2, 2", "%p2, 2"))

    def test_umov_inserts(self):
        rewrite = """banks aarch64
bb.0:
liveins: $d0
%v:fpr(<2 x i32>) = COPY $d0
%a:gpr(i32), %b:gpr(i32) = G_UNMERGE_VALUES %v
$w0 = COPY %a
$w1 = COPY %b
RET_ReallyLR implicit $w0, implicit $w1
=>
bb.0:
liveins: $d0
%v:fpr64 = COPY $d0
%p:fpr128 = IMPLICIT_DEF
%q:fpr128 = INSERT_SUBREG %p, %v, %subreg.dsub
%a:gpr32 = UMOVvi32 %q, 0
%b:gpr32 = UMOVvi32 %q, 1
$w0 = COPY %a
$w1 = COPY %b
RET_ReallyLR implicit $w0, implicit $w1
"""
        self.assertEqual(mir.read_rewrite(rewrite)[1]["model"], "unmerge")
        pad = rewrite[rewrite.index("%p:"):rewrite.index("%a:gpr32")]
        split = rewrite.replace(pad, pad + pad.replace("%p", "%p1").replace("%q", "%q1"))
        self.assertEqual(mir.read_rewrite(split.replace("%q, 1", "%q1, 1"))[1]["model"], "unmerge")
        with self.assertRaises(mir.Unsupported):
            mir.read_rewrite(split)

    def test_bad_selection(self):
        for old, new in [("aarch64", "aarch64_be"), ("aarch64", "aarch64 -mattr=-neon"),
                         ("legalized: true", "legalized: false"), ("regBankSelected: true", "isSSA: false"),
                         ("dsub", "ssub"), ("[[Q]], 1", "[[Q]], 2"), ("[[Q]], 3", "[[P]], 3"),
                         ("$h1 = COPY [[B]]", "$h1 = COPY [[C]]"), ("[[V]],", "[[P]],"),
                         ("G_UNMERGE_VALUES %0", "G_UNMERGE_VALUES %9"),
                         ("$h2", "$h1"), ("regBankSelected: true", "regBankSelected: false"),
                         ("regBankSelected: true", "regBankSelected: true\nselected: true"),
                         ("DUPi16", "DUPi8"), ("i16), %2", "i8), %2")]:
            with self.subTest(old=old):
                self.assertEqual(self.analyze(FPR.replace(old, new))["status"], "UNSUPPORTED")


class Frontend(unittest.TestCase):
    @staticmethod
    def change(old, new):
        delta = list(difflib.unified_diff(old.splitlines(), new.splitlines(), lineterm=""))[2:]
        return dict(FILE, status="modified", patch="\n".join(delta),
                    additions=sum(s.startswith("+") for s in delta),
                    deletions=sum(s.startswith("-") for s in delta))

    def test_generic_bank_uses(self):
        source = ["%src:_(i64) = COPY $x0", "%p:_(p0) = COPY $x1",
                  "%0:_(i32), %1:_(i32) = G_UNMERGE_VALUES %src:_",
                  "%r:_(i32) = G_ADD %0:_, %1:_",
                  "G_STORE %r:_, %p:_ :: (store (i32) into %ir.ptr)",
                  "$w0 = COPY %0:_"]
        normal = list(live_pr.normalize(source))
        self.assertEqual(normal, [*source[:2], source[2].removesuffix(":_"),
                                  "%r:_(i32) = G_ADD %0, %1",
                                  "G_STORE %r(i32), %p(p0) :: (store (i32) into %ir.ptr)",
                                  "$w0 = COPY %0(i32)"])
        self.assertEqual(list(live_pr.normalize(normal)), normal)
        for bad in ("%x:_ = COPY $x0", "$w0 = COPY %x:_", "$w0 = COPY %src:_garbage",
                    "$w0 = COPY %src:_:_", "$w0 = COPY %src(i64):_", "$w0 = COPY %src:_(i32)"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                list(live_pr.normalize(source[:1] + [bad]))
        text = MIR.replace("G_ADD %x,", "G_ADD %x:_,").replace("COPY %y", "COPY %y:_")
        text = text.replace("COPY [[COPY]](i32)", "COPY [[COPY]]:_")
        rows = [next(live_pr.analyze(FILE, t, None, {})) for t in (MIR, text)]
        self.assertEqual(rows[0]["functions"]["identity"]["obligation"],
                         rows[1]["functions"]["identity"]["obligation"])

    def test_ginsert_artifact_expectation_only(self):
        flag = "-allow-ginsert-as-artifact=0"
        text = MIR.replace("aarch64", "amdgpu6.00").replace("-run-pass", flag + " -run-pass")
        row, = live_pr.analyze(FILE, text, None, {})
        command = row["command"]
        self.assertIn(flag, command)
        self.assertIn("obligation", row["functions"]["identity"])
        self.assertIn(flag, gisel.options(command, mir=True, expectation=True))
        for bad in (command.replace("amdgpu6.00", "aarch64"), command.replace("legalizer", "combiner"),
                    command.replace("legalizer", "legalizer,combiner"), command.replace("-mtriple=amdgpu6.00", ""),
                    *(command.replace(flag, arg) for arg in
                      (flag[:-2], flag[:-1] + "1", flag + " -" + flag, flag + " -load=plugin"))):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                live_pr.pipeline(bad)
        with self.assertRaises(ValueError):
            gisel.options(command, mir=True)
        with self.assertRaises(ValueError):
            gisel.options(f"llc -global-isel {flag} %s")

    def test_mir_run_selection(self):
        first, body = MIR.split("\n", 1)
        second = first.replace("-run-pass", "-passes")
        old = first + "\n" + second + "\n" + body + body.replace("identity", "other")

        def analyze(new):
            return list(live_pr.analyze(self.change(old, new), new, None, {}))

        changed = old.replace(second, second.replace("aarch64", "arm64"))
        run, = analyze(changed)
        self.assertIn("arm64", run["command"])
        self.assertEqual(list(run["functions"]), ["identity", "other"])
        self.assertTrue(all("obligation" in fn for fn in run["functions"].values()))
        same, new = analyze(changed.replace("i32 0", "i32 1", 1))
        self.assertEqual(list(same["functions"]), ["identity"])
        self.assertEqual(list(new["functions"]), ["identity", "other"])
        # A new RUN cannot erase diagnostics for a deleted function.
        removed = changed.replace(body.replace("identity", "other"), "")
        for row in analyze(removed):
            self.assertEqual(row["functions"]["other"]["reason"], "deleted MachineFunction other")
        # A new prefix must never fall back to the old CHECK text.
        alt, = analyze(old.replace(second, second + " --check-prefix=ALT"))
        self.assertEqual({r["reason"] for r in alt["functions"].values()}, {"missing MIR CHECK label"})
        invalid, = analyze(old.replace(second, second + " -DNAME=x"))
        self.assertEqual(invalid["status"], "UNSUPPORTED")
        for change in (old.replace(first + "\n", ""), old.replace(first, "# note\n" + first),
                       old.replace(first + "\n" + second, second + "\n" + first)):
            self.assertFalse(any(row["functions"] for row in analyze(change)))
        bad = dict(self.change(old, changed), additions=42)
        self.assertTrue(all(row["status"] == "UNSUPPORTED" for row in live_pr.analyze(bad, changed, None, {})))

    def test_check_positions(self):
        other = MIR.split("\n", 1)[1].replace("identity", "other")
        for prefix in (";; CHECK-NEXT:", "; Note CHECK-NEXT:", "; Note CHECK-NEXT{LITERAL}:",
                       "# CHECK-NEXT:"):
            extra = prefix + " $w0 = COPY $w1\n"
            bad = (MIR.replace("...", extra + "...") if prefix.startswith("#") else
                   MIR.replace("    ; CHECK-NEXT: RET", "    " + extra + "    ; CHECK-NEXT: RET"))
            mixed = bad + other.replace("i32 0", "i32 1")
            for item in (FILE, self.change(MIR + other, mixed)):
                run, = live_pr.analyze(item, mixed, None, {})
                fn = run["functions"]["identity"]
                self.assertEqual(fn["status"], "UNSUPPORTED")
                self.assertNotIn("obligation", fn)
                self.assertIn("obligation", run["functions"]["other"])
            restored, = live_pr.analyze(self.change(bad, MIR), MIR, None, {})
            self.assertIn("obligation", restored["functions"]["identity"])
        missing, = live_pr.analyze(FILE, MIR + "# CHECK-NEXT: unexpected\n", None, {})
        self.assertIn("outside a MachineFunction", missing["reason"])
        old = MIR + "# CHECK-NEXT: unexpected\n" + other
        new = MIR + other.replace("i32 0", "i32 1")
        deleted, = live_pr.analyze(self.change(old, new), new, None, {})
        self.assertIn("deleted FileCheck directive outside", deleted["reason"])
        find = live_pr.check_directive(["CHECK", "CHECK-B"])
        for inactive in ("COM: ", "RUN: ", "OTHER-", "X", "_"):
            self.assertIsNone(find("; " + inactive + "CHECK-NEXT: text"))
        self.assertEqual(find(";; CHECK-B-NEXT: text")["kind"], "-NEXT")
        self.assertEqual(find("; CHECK: CHECK-NOT: text")["value"], "CHECK-NOT: text")
        for comment in ("; COM: CHECK-NEXT: text", "; OTHER-CHECK: value", "; CHECK-A-NEXT: text"):
            text = MIR.replace("  bb.0:", "  bb.0:\n    " + comment)
            run, = live_pr.analyze(FILE, text, None, {})
            self.assertIn("obligation", run["functions"]["identity"])

    def test_defined_callee_users(self):
        callee = 'define i8 @"f.1"(i8 %v) #0 { ret i8 %v }\n'
        caller = 'define i8 @a() {\n %x = call i8 @f.1(i8 0)\n ret i8 %x\n}\n'
        other = 'define i32 @other() { ret i32 1 } ; @f.1\n'
        old = callee + caller + other + 'attributes #0 = { nounwind }\n'

        def selected(new, base=old):
            lines = live_pr.changed_lines(self.change(base, new), new)
            return list(live_ir.selected(live_ir.definitions(new), lines))

        for new in (old.replace("define i8", "define signext i8", 1),
                    old.replace("(i8 %v)", "(i8 zeroext %v)"),
                    old.replace("nounwind", "nounwind noreturn")):
            self.assertEqual(selected(new), ["f.1", "a"])
            self.assertEqual(selected(new.replace("i32 1", "i32 2")), ["f.1", "a", "other"])
        self.assertEqual(selected(old.replace("ret i8 %v", "ret i8 0")), ["f.1"])
        self.assertEqual(selected(old.replace("i8 @", "i8  @", 1)), ["f.1"])
        self.assertEqual(selected(old.replace("#0", "#13")), [])
        self.assertEqual(selected(old.removeprefix(callee)), ["a"])
        alias = "@alias = alias i8 (i8), ptr @f.1\n"
        self.assertEqual(selected(alias + old.replace("nounwind", "noreturn"), alias + old),
                         ["f.1", "a", "other"])

    def test_call_site_attributes(self):
        body = "define void @a() #1 {\n call void @foo() #0\n call void @foo() #0\n ret void\n}\n"
        old = ("declare void @foo()\n" + body + body.replace("@a", "@b") +
               'define void @c() { ret void } ; #0\nattributes #1 = { "note"="#0" }\n'
               "attributes #0 = { nounwind }\n")

        def selected(new):
            lines = live_pr.changed_lines(self.change(old, new), new)
            return list(live_ir.selected(live_ir.definitions(new), lines))

        changed = old.replace("nounwind", "nounwind noreturn")
        self.assertEqual(selected(changed), ["a", "b"])
        self.assertEqual(selected(changed.replace("@c()", "@c() nounwind")), ["a", "b", "c"])
        self.assertEqual(selected(old.replace("() #0", "() #5").replace("#0 =", "#5 =")), [])
        with self.assertRaisesRegex(ValueError, "undefined IR attribute group"):
            selected(old.replace("#0 =", "#5 ="))

    def test_required_prefixes_across_documents(self):
        text = MIR.replace("FileCheck %s", "FileCheck %s --check-prefix=CHECK,CHECK-B")
        extra = text.split("\n", 1)[1].replace("identity", "other").replace("CHECK", "CHECK-B")
        both = text + extra
        row, = live_pr.analyze(FILE, both, None, {})
        self.assertTrue(all("obligation" in fn for fn in row["functions"].values()))
        changed = both.replace("i32 0", "i32 1", 1)
        row, = live_pr.analyze(self.change(both, changed), changed, None, {})
        self.assertEqual(list(row["functions"]), ["identity"])
        for t in (text, text + "# COM: CHECK-B: nope\n", text + "# RUN: CHECK-B: nope\n",
                  text.replace("CHECK: liveins", "CHECK: CHECK-B: liveins")):
            row, = live_pr.analyze(self.change(both, t), t, None, {})
            self.assertIn("unused FileCheck prefixes: CHECK-B", row["reason"])
            self.assertFalse(row["functions"])
        head, rest = text.split("\n", 1)
        bad, good = live_pr.analyze(FILE, head + "\n" + head + " --allow-unused-prefixes\n" + rest, None, {})
        self.assertEqual(bad["status"], "UNSUPPORTED")
        self.assertIn("obligation", good["functions"]["identity"])

    def test_embedded_ir_indicators(self):
        from target import modules
        command, body = MIR.split("\n", 1)
        module = '--- |\n  target triple = "aarch64"\n  define void @identity() { ret void }\n...\n'
        base = command + "\n" + module + body
        expected, = live_pr.analyze(FILE, base, None, {})
        self.assertIn("obligation", expected["functions"]["identity"])
        for flag in ("|-", "|+", "|2", "|+2", "|2-", "|2+ # note"):
            text = base.replace("--- |", "--- " + flag)
            row, = live_pr.analyze(FILE, text, None, {})
            self.assertEqual(row["functions"], expected["functions"])
            self.assertEqual(gisel.target_fields(text, indicators=True)["triple"], "aarch64")
            with self.assertRaisesRegex(ValueError, "YAML block form"):
                modules(text)  # Keep the pinned machine reader strict.
            changed = text.replace("i32 0", "i32 1")
            self.assertEqual(list(live_pr.changed_functions(self.change(text, changed), changed)), ["identity"])
        for flag in (">", "|0", "|3", "|12", "|++", "|-2+", "|2bad"):
            row, = live_pr.analyze(FILE, base.replace("--- |", "--- " + flag), None, {})
            self.assertEqual(row["status"], "UNSUPPORTED")
        for bad in (base.replace("  define", " define"), base.replace("  define", "\tdefine"),
                    base + module.replace("aarch64", "arm64")):
            row, = live_pr.analyze(FILE, bad, None, {})
            self.assertEqual(row["status"], "UNSUPPORTED")

    def test_primary_compiler_failure(self):
        import subprocess
        target = dict(triple="aarch64-unknown-linux-gnu", layout="e")
        text = '; RUN: llc -global-isel %s\ntarget triple = "' + target["triple"] + '"\ndefine void @a() { ret void }\n'
        binaries = {side: dict(path=side) for side in ("main", "patchedTree")}
        ok = (target, {"a": ["bb.0:", "RET_ReallyLR"]})
        for error, side in ((subprocess.TimeoutExpired("llc", 30), "main"), (OSError("no llc"), "patchedTree")):
            with patch("compilers.invocation", return_value=["llc"]), patch("subprocess.run", side_effect=error):
                failure = gisel.compile_side("llc", [], Path("test.ll"), "ir-translator", Path("out.mir"),
                                             isolated=True)
            self.assertEqual(failure[0]["status"], "TOOL_ERROR")
            report = dict(pr=1, runs=[], passHints=[])
            dumps = [failure if key == side else ok for key in binaries] + [ok, ok]
            with patch.object(live_ir, "builds", return_value=binaries), \
                    patch.object(gisel, "cuts", return_value=["ir-translator", "legalizer"]), \
                    patch.object(gisel, "compile_side", side_effect=dumps):
                live_ir.analyze(report, "test.ll", Path("test.ll"), text, None)
            bad, good = report["runs"]
            self.assertEqual((bad["status"], bad["stage"]), ("TOOL_ERROR", "ir-translator"))
            self.assertIn(side, bad["reason"])
            self.assertEqual(good["functions"]["a"]["status"], "NO_GMIR_CHANGE")
            summary = gisel.summary(live_pr.collect(report), "test")
            self.assertEqual((summary["errors"], summary["verdict"]), (1, "TOOL_ERROR"))

    def test_declaration_selection(self):
        declaration = 'declare void @"callee.name"(\n i8) #0\n'
        a = 'define void @a(i8 %v) {\n call void @"callee.name"(i8 %v)\n ret void\n}\n'
        b = 'define i32 @b() { ret i32 1 }\n'
        old = declaration + a + b + 'attributes #0 = { nounwind }\n'

        def selected(new, removed=None):
            lines = live_pr.changed_lines(self.change(old, new), new, removed=removed)
            return list(live_ir.selected(live_ir.definitions(new), lines))

        changed = old.replace("i8)", "i8 zeroext)")
        for text in (changed, changed.replace("i32 1", "i32 2"), old.replace("nounwind", "noreturn"),
                     old.removeprefix(declaration), old + "declare signext i8 @more()\n"):
            self.assertEqual(selected(text), ["a", "b"])
        for text in (old.replace("#0", "#12"), old.replace("\n i8)", " /* gap */ i8)"),
                     old + "; declare i32 @unused()\n", old + '!0 = !{!"declare void @f()"}\n'):
            self.assertEqual(selected(text), [])
        self.assertEqual(selected(old.replace("i32 1", "i32 2")), ["b"])
        removed = set()
        self.assertEqual(selected(changed.replace(b, ""), removed), ["a"])
        self.assertEqual(removed, {"b"})
        with self.assertRaisesRegex(ValueError, "undefined IR attribute"):
            selected(old.replace(") #0", ") #1"))

    def test_modified_check_directives(self):
        other = MIR.split("\n", 1)[1].replace("identity", "other")
        insert = "    ; CHECK-NEXT{LITERAL}: $w0 = COPY $w1\n"
        literal = MIR.replace("    ; CHECK-NEXT: RET", insert + "    ; CHECK-NEXT: RET")
        for new in (literal, MIR.replace("CHECK-LABEL:", "CHECK-LABEL{LITERAL}:"),
                    MIR.replace("body: |", "# CHECK-NEXT{LITERAL}: $w0 = COPY $w1\nbody: |"),
                    MIR.replace("CHECK: liveins", "CHECK{LITERAL}: liveins"),
                    literal.replace("{LITERAL}", "{UNKNOWN}")):
            for item in (FILE, self.change(MIR, new)):
                run, = live_pr.analyze(item, new, None, {})
                fn = run["functions"]["identity"]
                self.assertEqual(fn["status"], "UNSUPPORTED")
                self.assertIn("modifier", fn["reason"])
                self.assertNotIn("obligation", fn)
        mixed = literal + other.replace("i32 0", "i32 1")
        run, = live_pr.analyze(self.change(MIR + other, mixed), mixed, None, {})
        self.assertEqual(run["functions"]["identity"]["status"], "UNSUPPORTED")
        self.assertIn("obligation", run["functions"]["other"])
        restored, = live_pr.analyze(self.change(literal, MIR), MIR, None, {})
        self.assertIn("obligation", restored["functions"]["identity"])
        first = MIR.splitlines()[0]
        both = first + " --check-prefixes CHECK,CHECK-B"
        base = MIR.replace(first, first + "\n" + both)
        changed = base.replace("    ; CHECK-NEXT: RET", insert.replace("CHECK-", "CHECK-B-") +
                               "    ; CHECK-NEXT: RET")
        inactive, active = live_pr.analyze(self.change(base, changed), changed, None, {})
        self.assertIn("unaffected", inactive)
        self.assertIn("modifier", active["functions"]["identity"]["reason"])
        inactive, active = live_pr.analyze(FILE, changed, None, {})
        self.assertIn("obligation", inactive["functions"]["identity"])
        self.assertEqual(active["functions"]["identity"]["status"], "UNSUPPORTED")

    def test_mir_document_boundaries(self):
        command, body = MIR.split("\n", 1)
        other = body.replace("identity", "other")
        embedded = '--- | # module\n  define void @other() { ret void }\n... # end\n'
        base = command + "\n" + embedded + body + other
        expected, = live_pr.analyze(FILE, base, None, {})
        for separator in ("--- # note", "---\t", "---  \t# comment"):
            second = other.replace("---", separator).replace("body: |", "body: | # literal")
            second = second.replace("name: other", "name: 'other' # note", 1).removesuffix("...\n")
            new = command + "\n" + embedded + body.removesuffix("...\n") + second
            run, = live_pr.analyze(FILE, new, None, {})
            self.assertEqual(run["functions"], expected["functions"])
            mixed = new.replace("i32 0", "i32 1")
            self.assertEqual(list(live_pr.changed_functions(self.change(new, mixed), mixed)),
                             ["identity", "other"])
            removed = set()
            head = new.removesuffix(second)
            self.assertFalse(live_pr.changed_functions(self.change(new, head), head, removed=removed))
            self.assertEqual(removed, {"other"})
        self.assertEqual(gisel.functions(MIR.replace("---\n", ""), "dump"), gisel.functions(MIR, "dump"))
        for bad in (MIR + body.replace("---", "--- # duplicate"),
                    MIR.replace("---", "--- extra"), MIR.replace("...", "... extra"),
                    MIR.replace("body: |", "body: >"), MIR.replace("  bb.0:", "bb.0:"),
                    MIR.replace("    %x:", " %x:"), MIR.replace("name: identity", "name: 'bad", 1),
                    MIR.replace("name: identity\n", "", 1), MIR.replace("body:", "body: |\nbody:"),
                    MIR.replace("body:", "isSSA: true\nisSSA: false\nbody:")):
            with self.subTest(bad=bad[:125]), self.assertRaises(ValueError):
                gisel.functions(bad, "dump")
        for flag in ("isSSA: false", "regBankSelected: true", "failedISel: true", "selected: true"):
            late = MIR.replace("body:", flag + " # stage\nbody:")
            self.assertIsNone(gisel.functions(late, "dump")["identity"])

    def test_archived_true16_checks(self):
        import lzma
        fixture = Path(__file__).resolve().parents[1]/"docs/pre-isel/captures.json.xz"
        path = "llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-load-store-s16-true16.mir"
        with lzma.open(fixture) as stream:
            text = json.load(stream)["sources"][path]

        def first_run(source):
            return next(live_pr.analyze(dict(FILE, filename=path), source, None, {}))["functions"]

        expected = first_run(text)
        self.assertEqual(len(expected), 14)
        name = "test_load_global_s16_from_s16"
        self.assertIn("obligation", expected[name])
        for indicator in ("|-", "|+", "|2", "|-2", "|+2", "|2-", "|2+ # note"):
            with self.subTest(indicator=indicator):
                self.assertEqual(first_run(text.replace("body: |", "body: " + indicator, 1)), expected)
        for invalid in (">", "|0", "|3", "|++", "|12", "|-2-"):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                gisel.functions(MIR.replace("body: |", "body: " + invalid), "dump")
        annotated = text.replace("---\nname: " + name, "--- # note\nname: " + name)
        self.assertNotEqual(annotated, text)
        original = "--check-prefixes=GFX11,GFX11-TRUE16"
        for flags in (original, "--check-prefixes GFX11,GFX11-TRUE16",
                      "--check-prefix=GFX11 --check-prefix=GFX11-TRUE16"):
            with self.subTest(flags=flags):
                self.assertEqual(first_run(annotated.replace(original, flags)), expected)

    def test_named_type_selection(self):
        first = 'define ptr @addr(ptr %x) {\n %y = getelementptr %Node, ptr %x, i64 0, i32 1\n ret ptr %y\n}\n'
        second = 'define i32 @other() { ret i32 0 }\n'
        types = '%Node = type { %"inner.type", i32 }\n%"inner.type" = type <{\n i32, [2 x i16] }>\n'
        old = '; RUN: llc -global-isel %s\n' + types + first + second

        def select(text, removed=None):
            lines, fresh = live_pr.ir_selection(self.change(old, text), text, removed=removed)
            self.assertFalse(fresh)
            return list(live_ir.selected(live_ir.definitions(text), lines))

        changed = old.replace("i32, [", "i64, [")
        for text in (changed, changed.replace("ret i32 0", "ret i32 1"),
                     old.replace(types, ""), old + "%T = type opaque\n"):
            self.assertEqual(select(text), ["addr", "other"])
        removed = set()
        self.assertEqual(select(changed.replace(first, ""), removed), ["other"])
        self.assertEqual(removed, {"addr"})
        for text in (old.replace("i32, [", "i32, ; type edit?\n ["),
                     old + '; %T = type i32\n', old + '!0 = !{!"%T = type i32"}\n'):
            self.assertEqual(select(text), [])
        self.assertEqual(select(old.replace("ret ptr %y", "ret ptr %x")), ["addr"])
        with self.assertRaisesRegex(ValueError, "duplicate IR type"):
            select(old + "%Node = type opaque\n")
        with self.assertRaisesRegex(ValueError, "unbalanced IR type"):
            select(old.replace("i16]", "i16}"))

    def test_filecheck_prefix_arguments(self):
        command = MIR.splitlines()[0].partition("RUN: ")[2]
        baseline = None
        for flag in ("--check-prefixes=CHECK,POST", "--check-prefixes 'CHECK,POST'",
                     "--check-prefix=CHECK -check-prefix=POST", "-check-prefix CHECK --check-prefix POST",
                     "--check-prefixes CHECK --check-prefix POST"):
            run = command + " " + flag + " --allow-unused-prefixes"
            self.assertEqual(live_pr.filecheck_prefixes(run), "CHECK,POST")
            row, = live_pr.analyze(FILE, MIR.replace(command, run), None, {})
            self.assertIn("obligation", row["functions"]["identity"])
            if baseline is None:
                baseline = row["functions"]
            self.assertEqual(row["functions"], baseline)
        for bad in ("--check-prefix", "--check-prefixes=", "--check-prefixes CHECK,",
                    "--check-prefix CHECK --check-prefix=CHECK", "--check-prefixes CHECK,A --check-prefix A",
                    "--check-prefix --bogus", "--check-prefix=CHECK %s", "--check-prefix 'CHECK",
                    "--check-prefix=CHECK -DNAME=x"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                live_pr.filecheck_prefixes(command + " " + bad)

    def test_shared_ir_attributes(self):
        first = 'define i64 @a() #0 { ret i64 1 }\n'
        second = '  define i64 @"b.c"(\n i64 %x) #0 { ret i64 %x }\n'
        other = 'define i64 @other() #1 { ret i64 2 } ; #0\n'
        group = 'attributes #0 = {\n "target-features"="+lse" "target-cpu"="generic"\n}\n'
        old = first + second + other + group + 'attributes #1 = { "note"="#0" }\n'

        def select(new, removed=None):
            lines, fresh = live_pr.ir_selection(self.change(old, new), new, removed=removed)
            self.assertFalse(fresh)
            return list(live_ir.selected(live_ir.definitions(new), lines))

        for old_value, new_value in (("+lse", "-lse"), ("generic", "cortex-a55")):
            changed = old.replace(old_value, new_value)
            self.assertEqual(select(changed), ["a", "b.c"])
            self.assertEqual(select(changed.replace("ret i64 2", "ret i64 3")), ["a", "b.c", "other"])
            removed = set()
            self.assertEqual(select(changed.removeprefix(first), removed), ["b.c"])
            self.assertEqual(removed, {"a"})
        self.assertEqual(select(old.replace("#0 {", "#1 {", 1)), ["a"])
        self.assertEqual(select(old.replace("#0 {", "#12 {").replace("#0 =", "#12 =")), [])
        self.assertEqual(select(old.replace("+lse\"", "+lse\" ; comment #1\n")), [])
        self.assertEqual(select(old.replace(group, group + 'attributes #2 = { nounwind }\n')), [])
        with self.assertRaisesRegex(ValueError, "undefined IR attribute"):
            select(old.replace(group, ""))
        with self.assertRaisesRegex(ValueError, "duplicate IR attribute"):
            select(old + group)

    def test_ir_definition_spans(self):
        wrapped = ('  define { i32, i32 } @"a\\2Eb"(\n'
                   '  { i32, i32 } %x ; } #7\n'
                   ') "note"="; { #4" {\n  ; }\n  ret { i32, i32 } %x\n} ; }\n')
        other = 'define i32 @other() { ret i32 3 }\n'
        old = wrapped + other
        self.assertEqual(live_ir.definitions(old)["a.b"], (range(1, 7), wrapped.rstrip()))
        self.assertEqual(list(live_ir.functions(old, {2})), ["a.b"])
        edited = old.replace("ret i32 3", "ret i32 4")
        self.assertEqual(list(live_ir.functions(edited, live_pr.changed_lines(
            self.change(old, edited), edited))), ["other"])
        removed = set()
        lines = live_pr.changed_lines(self.change(old, other), other, removed=removed)
        self.assertEqual(removed, {"a.b"})
        self.assertFalse(live_ir.selected(live_ir.definitions(other), lines))
        self.assertEqual(list(live_ir.definitions('/* define void @bad() {} */\n' + old)),
                         ["a.b", "other"])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            live_ir.definitions(old + 'define void @a.b() { ret void }')
        for broken in ('define void @bad(\n', 'define void @bad() {\n', 'define void @"bad() {}\n'):
            with self.assertRaises(ValueError):
                live_ir.definitions(broken + other)

    def test_ir_name_binding(self):
        ir = """define void @"a.b"() { ret void }
define void @"'a.b'"() { ret void }
define void @"not emitted"() { ret void }
"""
        names = live_ir.functions(ir, None)
        target = dict(triple="aarch64", layout="e")
        dumps = {"a.b": ["bb.0:", "RET_ReallyLR"], "'a.b'": ["bb.0:", "RET_ReallyLR"]}
        binaries = dict(main=dict(path="base"), patchedTree=dict(path="head"))
        run = dict(target="AArch64")
        with patch.object(gisel, "compile_side", return_value=(target, dumps)):
            live_ir.compare(run, Path("input.ll"), [], "legalizer", names, binaries, dict(pr=1, runs=[]))
        rows = run["functions"]
        self.assertEqual(rows["a.b"]["status"], "NO_GMIR_CHANGE")
        self.assertEqual(rows["'a.b'"]["status"], "UNSUPPORTED")
        self.assertIn("no matching MachineFunction", rows["not emitted"]["reason"])

    def test_quoted_pass_discovery(self):
        first, body = MIR.split("\n", 1)
        second = first.replace("-run-pass=legalizer", '"-passes=legalizer"').replace("aarch64", "arm64")
        new = first + "\n" + second + "\n" + body
        run, = live_pr.analyze(self.change(MIR, new), new, None, {})
        self.assertIn('"-passes=legalizer"', run["command"])
        self.assertIn("obligation", run["functions"]["identity"])
        bad = second.replace('legalizer"', 'legalizer')
        invalid, valid = live_pr.analyze(FILE, bad + "\n" + second + "\n" + body, None, {})
        self.assertEqual(invalid["status"], "UNSUPPORTED")
        self.assertIn("obligation", valid["functions"]["identity"])

    def test_ir_module_target_selection(self):
        inherited = "llc -global-isel %s"
        fixed = inherited + " -mtriple=aarch64"
        old = (f"; RUN: {inherited}\n; RUN: {fixed}\n"
               'target triple="amdgcn-amd-amdhsa"\ntarget datalayout="e"\n'
               "define i32 @one() {\n ret i32 1\n}\ndefine void @two() {\n ret void\n}\n")

        def select(text):
            return live_pr.ir_selection(self.change(old, text), text)

        changed = old.replace("amdgcn-amd-amdhsa", "aarch64")
        self.assertEqual(select(changed)[1], {inherited})
        mixed = changed.replace("ret i32 1", "ret i32 2")
        lines, fresh = select(mixed)
        self.assertEqual(fresh, {inherited})
        self.assertEqual(list(live_ir.functions(mixed, lines)), ["one"])
        self.assertEqual(select(old.replace('"e"', '"e-p:64:64"'))[1], {inherited, fixed})
        self.assertFalse(select(old.replace('="e"', r' = "\65" ; same layout'))[1])
        self.assertFalse(select("; a comment\n" + old)[1])
        with self.assertRaisesRegex(ValueError, "incomplete"):
            live_pr.ir_selection(dict(self.change(old, changed), deletions=99), changed)

    def test_mir_module_target_selection(self):
        run, body = MIR.split("\n", 1)
        other = body.replace("identity", "other")
        fixed = run + "\n"
        inherited = run.replace(" -mtriple=aarch64", "") + "\n"
        old = (fixed + inherited + '--- |\n  target triple = "aarch64"\n'
               '  target datalayout = "e"\n...\n' + body + other)

        def analyze(text):
            return list(live_pr.analyze(self.change(old, text), text, None, {}))

        layout = old.replace('"e"', '"e-p:64:64"')
        for row in analyze(layout):
            self.assertEqual(list(row["functions"]), ["identity", "other"])
        for row in analyze(layout.removesuffix(other)):
            self.assertIn("obligation", row["functions"]["identity"])
            self.assertEqual(row["functions"]["other"]["reason"], "deleted MachineFunction other")
        triple = old.replace('"aarch64"', '"arm64"')
        changed, = analyze(triple)
        self.assertEqual(changed["command"], inherited.split("RUN: ")[1].strip())
        self.assertEqual(list(changed["functions"]), ["identity", "other"])
        a, b = analyze(triple.replace("i32 0", "i32 1", 1))
        self.assertEqual(list(a["functions"]), ["identity"])
        self.assertEqual(list(b["functions"]), ["identity", "other"])
        invalid, valid = analyze(old.replace('"aarch64"', '"amdgcn"'))
        self.assertIn("conflicting target", invalid["reason"])
        self.assertEqual(len(valid["functions"]), 2)
        self.assertTrue(all(not row["functions"] for row in analyze(old.replace('"e"', r'"\65"'))))

    def test_ir_run_selection(self):
        first = "; RUN: llc -global-isel %s\n"
        second = "; RUN: llc -global-isel %s " + "\\\n" + "; RUN:   -mattr=+foo\n"
        body = 'target triple="amdgcn-amd-amdhsa"\ndefine i32 @one() {\n ret i32 1\n}\n'
        old = first + second + body + "define void @two() {\n ret void\n}\n"

        def analyze(new):
            item = self.change(old, new)
            lines, fresh = live_pr.ir_selection(item, new)
            report = dict(runs=[], passHints=["post"])
            with patch.object(live_ir, "builds", return_value={}), patch.object(live_ir, "compare") as compare:
                live_ir.analyze(report, "x.ll", Path("x.ll"), new, lines, fresh=fresh)
            return [(call.args[0]["command"], call.args[3], call.args[4]) for call in compare.call_args_list]

        changed = old.replace("+foo", "-foo")
        (command, cut, names), = analyze(changed)
        self.assertIn("-mattr=-foo", command)
        self.assertEqual(cut, "amdgpu-reg-bank-select")
        self.assertEqual(list(names), ["one", "two"])
        self.assertEqual(analyze(changed.replace("\n", "\r\n")), [(command, cut, names)])
        same, fresh = analyze(changed.replace("ret i32 1", "ret i32 2"))
        self.assertEqual(list(same[2]), ["one"])
        self.assertEqual(list(fresh[2]), ["one", "two"])
        self.assertIn("ret i32 2", fresh[2]["one"])
        with self.assertRaisesRegex(ValueError, "no changed"):
            analyze(old.replace(second, ""))

    def test_multi_result_and_typed_operands(self):
        lines = ["%src:_(i64) = COPY $x0",
                 "%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %src(i64)",
                 "%v:_(<2 x i32>) = G_BUILD_VECTOR %b:_(i32), %a",
                 "%sum:_(i32), %carry:_(i1) = G_UADDO %a, %b",
                 "%ptr:_(p0) = COPY $x1",
                 "G_STORE %v:_(<2 x i32>), %ptr :: (store (s64) into %ir.addr)",
                 "$w0 = COPY %a", "$w1 = COPY %b:_(i32)", "$w2 = COPY %carry"]
        result = list(live_pr.normalize(lines))
        self.assertEqual(result, [*lines[:2], lines[2].replace("%b:_", "%b"), *lines[3:5],
                                  "G_STORE %v(<2 x i32>), %ptr(p0) :: (store (s64) into %ir.addr)",
                                  "$w0 = COPY %a(i32)", "$w1 = COPY %b(i32)", "$w2 = COPY %carry(i1)"])
        self.assertEqual(list(live_pr.normalize(result)), result)
        for operand in ("%bad", "%bad:_(i32)", "%a:_(i16)", "%a(i16)", "%a(i32):_(i32)",
                        "%a:_(i32)(i32)", "%a:_(bogus)", "%a:_(", "%a:_(<bad>)"):
            for template in ("$w0 = COPY ", "%z:_(i32) = COPY "):
                with self.subTest(operand=operand, template=template), self.assertRaises(ValueError):
                    list(live_pr.normalize(lines[:2] + [template + operand]))
        for lhs in ("%a:_(i32), %a:_(i32)", "%src:_(i64)", "%a:_(i32), %b", "%a:_(i32),"):
            with self.subTest(lhs=lhs), self.assertRaises(ValueError):
                list(live_pr.normalize([lines[0], lhs + " = G_UNMERGE_VALUES %src"]))

    def test_multi_result_obligation_order(self):
        text = MIR.replace("    %y:_(i32) = G_ADD %x, i32 0", """    %v:_(i64) = G_MERGE_VALUES %x, %x
    %lo:_(i32), %hi:_(i32) = G_UNMERGE_VALUES %v(i64)""").replace(
            "$w0 = COPY %y", "$w0 = COPY %hi:_(i32)")

        def obligation(case):
            run, = live_pr.analyze(FILE, case, None, {})
            return run["functions"]["identity"]["obligation"]

        expected = obligation(text)
        self.assertIn("ret %vhi\n=>", expected)
        self.assertEqual(expected, obligation(text.replace("COPY %hi:_", "COPY %hi")))
        self.assertIn("ret %vlo\n=>", obligation(text.replace("COPY %hi", "COPY %lo")))
        self.assertEqual(obligation(MIR), obligation(MIR.replace("COPY %y", "COPY %y:_(i32)")))

    def test_deleted_ir_lines(self):
        one = "define void @drop(ptr %p) {\n; CHECK: old\n  store i32 1, ptr %p\n  ret void\n}\n"
        two = "define i32 @keep() {\n  ret i32 1\n}\n"
        old = one + two

        def select(new, before=old):
            changed = live_pr.changed_lines(self.change(before, new), new)
            return live_ir.functions(new, changed)

        for deletion in ("; CHECK: old\n", "  store i32 1, ptr %p\n"):
            head = one.replace(deletion, "")
            self.assertEqual(select(head + two), {"drop": head.rstrip()})
            edited = two.replace("i32 1", "i32 2")
            self.assertEqual(select(head + edited), {"drop": head.rstrip(), "keep": edited.rstrip()})
        self.assertEqual(list(select(old.replace("@drop", "@fresh"))), ["fresh"])
        with self.assertRaisesRegex(ValueError, "no changed"):
            select(two)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            select(old + two)
        self.assertEqual(list(select(old, old.replace("@drop(", "@drop(\n"))), ["drop"])
        with self.assertRaisesRegex(ValueError, "header"):
            select(old, old.replace("@drop(", "@drop((\n"))
        with self.assertRaisesRegex(ValueError, "incomplete"):
            live_pr.changed_lines(dict(self.change(old, two), deletions=1), two)

    def test_deleted_document_preserves_sibling_and_coverage(self):
        head, doc = MIR.split("---\n")
        removed = "---\n" + doc.replace("identity", "removed")
        new = MIR.replace("i32 0", "i32 1")

        def analyze(before, after):
            run, = live_pr.analyze(self.change(before, after), after, None, {})
            return run["functions"]

        old = head + removed + "---\n" + doc
        mixed = analyze(old, new)
        self.assertEqual(mixed["identity"]["obligation"], analyze(MIR, new)["identity"]["obligation"])
        self.assertEqual(analyze(old, MIR), {"removed": mixed["removed"]})
        self.assertEqual(mixed["removed"], dict(status="UNSUPPORTED", reason="deleted MachineFunction removed"))
        replacement = analyze(head + removed, new)
        self.assertEqual(replacement, mixed)
        mixed["identity"]["status"] = "PROVED"
        rows = live_pr.collect(dict(runs=[dict(functions=mixed)]))
        summary = gisel.summary(rows, "test")
        self.assertEqual((summary["verdict"], summary["coverage"]), ("PARTIAL", 0.5))
        bad = dict(self.change(old, new), additions=500)
        run, = live_pr.analyze(bad, new, None, {})
        self.assertEqual((run["status"], run["functions"]), ("UNSUPPORTED", {}))

    def test_verify_each_expectations(self):
        stem = "llc -mtriple=amdgpu8.03-amd-amdhsa "
        stage = "amdgpu-postlegalizer-combiner"
        tail = " %s -o - | FileCheck %s"
        old = stem + "-run-pass=" + stage + tail
        new = stem + "-passes=" + stage + " -verify-each" + tail
        text = f"# RUN: {old}\n# RUN: {new}\n" + MIR.split("\n", 1)[1]
        runs = list(live_pr.analyze(FILE, text, None, {}))
        self.assertEqual([row["command"] for row in runs], [old, new])
        self.assertEqual(runs[0]["functions"]["identity"]["obligation"],
                         runs[1]["functions"]["identity"]["obligation"])
        for pipeline in ("amdgpu-reg-bank-select,amdgpu-reg-bank-legalize",
                         "amdgpu-global-isel-divergence-lowering"):
            live_pr.pipeline(new.replace(stage, pipeline))
        for bad in (new.replace("-passes", "-run-pass"), new.replace("-verify-each", "-verify-each=1"),
                    new.replace(stage, "legalizer"), new.replace("amdgpu8.03", "aarch64"),
                    *(new.replace(tail, " " + flag + tail) for flag in
                      ("-verify-each", "-unknown", "-run-pass=legalizer", "-passes=legalizer"))):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                live_pr.pipeline(bad)
        with self.assertRaises(ValueError):
            gisel.options(new.replace("-passes", "-run-pass"), mir=True)
        with self.assertRaises(ValueError):
            gisel.options("llc -global-isel -verify-each %s")

    def test_unused_prefixes_per_run(self):
        command = MIR.splitlines()[0]
        first = command + " --allow-unused-prefixes --check-prefixes='GPU,GPU-A'"
        second = command + " --check-prefixes=GPU,GPU-B -allow-unused-prefixes"
        bad = first + " --allow-unused-prefixes"
        text = MIR.replace(command, "\n".join([first, bad, second])).replace("CHECK", "GPU")
        text = text.replace("; GPU-NEXT: $w0 = COPY [[COPY]](i32)",
                            "; GPU-A-NEXT: $w0 = COPY [[COPY]](i32)\n"
                            "    ; GPU-B-NEXT: $w0 = COPY [[COPY]](i32)")
        a, invalid, b = live_pr.analyze(FILE, text, None, {})
        self.assertEqual(a["functions"], b["functions"])
        self.assertIn("obligation", a["functions"]["identity"])
        self.assertEqual(invalid["status"], "UNSUPPORTED")
        changed = text.replace("GPU-A-NEXT: $w0", "GPU-A-NEXT: $w1")
        a, invalid, b = live_pr.analyze(self.change(text, changed), changed, None, {})
        self.assertIn("identity", a["functions"])
        self.assertEqual(b["functions"], {})
        self.assertIn("unaffected", b)
        self.assertEqual(invalid["status"], "UNSUPPORTED")
        report = dict(runs=[a, invalid, b])
        self.assertEqual(len(live_pr.collect(report)), 2)
        self.assertEqual(report["counts"]["UNSUPPORTED"], 2)  # bad RUN and changed output register
        valid = text.replace(bad + "\n", "")

        def rows(new):
            return list(live_pr.analyze(self.change(valid, new), new, None, {}))

        # A private prefix contributes one case. Shared checks and body edits affect both.
        private = valid.replace("GPU-A-NEXT: $w0", "GPU-A-NEXT:  $w0")
        one, unrelated = rows(private)
        self.assertIn("obligation", one["functions"]["identity"])
        one["functions"]["identity"]["status"] = "PROVED"
        cases = live_pr.collect(dict(runs=[one, unrelated]))
        self.assertEqual(gisel.summary(cases, "test")["verdict"], "PROVED")
        for new in (valid.replace("GPU: liveins", "GPU:  liveins"), valid.replace("i32 0", "i32 1")):
            self.assertTrue(all("identity" in run["functions"] for run in rows(new)))
        for new in (valid + "# ordinary note\n", private + "; STRAY: unowned\n",
                    valid + "; GPU-A: outside\n"):
            self.assertTrue(all("unaffected" not in run for run in rows(new)))
        missing, unaffected = rows(valid.replace("GPU-A-NEXT: $w0", "GPU-A-NOT: $w0"))
        self.assertEqual(missing["functions"]["identity"]["status"], "UNSUPPORTED")
        self.assertIn("unaffected", unaffected)
        for flag in ("--check-prefix=GPU-A", "-DVCCRC=x", "--allow-unused-prefixes=1"):
            with self.assertRaises(ValueError):
                live_pr.pipeline(first.split("RUN: ")[1] + " " + flag)
        for broken in (text.replace("GPU-LABEL", "OTHER-LABEL"), text.replace("GPU-LABEL: name: identity", "GPU-LABEL: name: other"),
                       text.replace("GPU-A-NEXT", "GPU-A"), text.replace("[[COPY]]", "[[UNBOUND]]"),
                       text.replace("[[COPY]]", "{{.*}}")):
            row = next(live_pr.analyze(FILE, broken, None, {}))
            self.assertEqual(row["functions"]["identity"]["status"], "UNSUPPORTED")

    def test_arch_alias_preserves_target(self):
        cmd = "llc -run-pass=legalizer %s -o - "
        tail = " | FileCheck %s"
        layout = "e-m:o-p:64:64"
        for a, b in (("aarch64", "arm64"), ("arm64", "aarch64")):
            text = f'target triple = "{b}-apple-darwin"\ntarget datalayout = "{layout}"'
            run = cmd + "-mtriple=" + a + tail
            self.assertEqual(live_pr.pipeline(run, text), ("CHECK", a, layout, False))
            self.assertEqual(live_pr.pipeline(cmd + tail, text)[1:3], (b + "-apple-darwin", layout))
            for other in ("aarch64_be", "arm64e", "arm64_32", "amdgcn", "unknown", a + "-unknown-linux"):
                with self.subTest(other=other), self.assertRaises(ValueError):
                    live_pr.pipeline(cmd + "-mtriple=" + other + tail, text)
            with self.assertRaises(ValueError):
                live_pr.pipeline(run.replace("-mtriple", "-target-abi=ilp32 -mtriple"), text)
            for bad in ("E", "e-p:32:32", "e-p0:64:64:64:32"):
                with self.assertRaises(ValueError):
                    live_pr.pipeline(run, text.replace(layout, bad))

    def test_exact_rule_scope(self):
        flag = '--aarch64prelegalizercombiner-only-enable-rule="copy_prop"'
        run = f"llc -run-pass=aarch64-prelegalizer-combiner {flag} %s | FileCheck %s"
        target = 'target triple = "arm64-apple-darwin"'
        for stage, rules in (("prelegalizer", ("and_or_disjoint_mask", "icmp_to_lhs_known_bits",
                                             "reassoc_ptradd", "load_and_mask", "copy_prop",
                                             "not_cmp_fold", "sext_inreg_of_load")),
                             ("postlegalizer", ("ptr_add_immed_chain", "rotate_out_of_range"))):
            for rule in rules:
                command = run.replace("prelegalizer", stage).replace("copy_prop", rule)
                live_pr.pipeline(command, target)
                live_pr.pipeline(command.replace("-run-pass", "-passes"), target)
                with self.assertRaises(ValueError):
                    gisel.options(command, mir=True)
        with self.assertRaises(ValueError):
            live_pr.pipeline(run)
        for stage in ("aarch64", "amdgpu"):
            demanded = (f"llc -run-pass={stage}-postlegalizer-combiner "
                        f"-{stage}postlegalizercombiner-only-enable-rule=simplify_demanded_bits "
                        "%s | FileCheck %s")
            live_pr.pipeline(demanded, f'target triple = "{stage}"')
            for bad in (demanded, demanded.replace("postlegalizer-", "prelegalizer-"),
                        demanded.replace("bits", "bits,intrinsic_demanded_bits")):
                with self.assertRaises(ValueError):
                    live_pr.pipeline(bad, "" if bad == demanded else f'target triple = "{stage}"')
        for bad in (run.replace("copy_prop", "bogus"), run.replace("copy_prop", "copy_prop,load_and_mask"),
                    run.replace("prelegalizer-", "postlegalizer-"), run.replace(flag, flag + " " + flag),
                    run.replace("llc", "llc -load=plugin"), run.replace("llc", "llc -mtriple=amdgcn")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                live_pr.pipeline(bad, target)


class BatchFailures(unittest.TestCase):
    def test_metadata_isolation(self):
        import contextlib
        import proof
        import verify as verifier
        import verdict
        from types import SimpleNamespace

        def files(number, report):
            report.update(pr=int(number), head=PR["head"]["sha"])
            if number in failed:
                raise ValueError("incomplete or changing PR file list")
            return [FILE]

        def applied(report, items, directory):
            report["patchedTree"] = "0"*40
            return items

        for failed in ({"1"}, {"2"}, {"3"}, {"1", "2", "3"}):
            with (self.subTest(failed=failed), tempfile.TemporaryDirectory() as tmp,
                  patch.object(live_pr, "fetch_lock", contextlib.nullcontext),
                  patch.object(live_pr, "current_main", return_value="0"*40),
                  patch.object(gisel, "pr_files", side_effect=files) as fetch,
                  patch.object(live_pr, "apply_patch", applied),
                  patch.object(live_pr, "git", return_value=MIR.encode()),
                  patch.object(proof, "dependencies", return_value={}),
                  patch.object(proof, "checker_digest", return_value="0"*64),
                  patch.object(verifier, "verify_batch", return_value=[
                      dict(status="UNKNOWN", rewrite="fixture.mir")]) as prove):
                args = SimpleNamespace(output=Path(tmp)/"report", pr=["1", "2", "3", "1"],
                                       command="verify", equiv=False, explain=False)
                result = live_pr.run(args)
                self.assertEqual([call.args[0] for call in fetch.call_args_list], ["1", "2", "3"])
                self.assertEqual(prove.call_count, int(len(failed) < 3))
                index = json.loads((args.output/"run.json").read_text())
                self.assertEqual(len(index["manifests"]), 3 - len(failed))
                self.assertEqual(result["status"], "TOOL_ERROR")
                self.assertEqual(verdict.EXIT[result["summary"]["verdict"]], 1)
                self.assertEqual(result["summary"]["errors"], len(failed))
                self.assertEqual(result["counts"].get("UNKNOWN", 0), 3 - len(failed))
                report = json.loads((args.output/"report.json").read_text())
                self.assertEqual(report["summary"], result["summary"])
                for row in report["prs"]:
                    if str(row["pr"]) in failed:
                        self.assertEqual(row["counts"], {"TOOL_ERROR": 1})
                        self.assertEqual(row["stage"], "metadata")
                        self.assertIn("changing PR", row["reason"])
                    else:
                        self.assertEqual(row["runs"][0]["functions"]["identity"]["status"], "UNKNOWN")

    def test_blob_read_isolation(self):
        import contextlib
        import proof
        import subprocess
        from types import SimpleNamespace

        same = MIR.replace("    %y:_(i32) = G_ADD %x, i32 0\n", "").replace("COPY %y", "COPY %x")
        path = FILE["filename"]
        good = dict(FILE, filename=path.replace("identity", "sibling"))

        def files(number, report):
            report.update(pr=int(number), head=PR["head"]["sha"])
            if number == "4":
                raise ValueError("changing PR")
            return [FILE, good] if number == failed else [good]

        def applied(report, items, directory):
            if report["pr"] == 5:
                report.update(status="PATCH_CONFLICT", reason="conflict")
                return []
            report["patchedTree"] = "0"*40
            return items

        def read(command, kind, spec):
            self.assertEqual((command, kind), ("cat-file", "blob"))
            if spec.endswith(":" + path):
                raise error
            return same.encode()

        for failed, error in (("1", OSError("unavailable")), ("2", subprocess.TimeoutExpired("git", 600)),
                              ("3", subprocess.CalledProcessError(1, "git"))):
            with (self.subTest(failed=failed), tempfile.TemporaryDirectory() as tmp,
                  patch.object(live_pr, "fetch_lock", contextlib.nullcontext),
                  patch.object(live_pr, "current_main", return_value="0"*40),
                  patch.object(gisel, "pr_files", side_effect=files),
                  patch.object(live_pr, "apply_patch", applied),
                  patch.object(live_pr, "git", side_effect=read),
                  patch.object(proof, "dependencies", return_value={}),
                  patch.object(proof, "checker_digest", return_value="0"*64)):
                args = SimpleNamespace(output=Path(tmp)/"report", pr=["1", "2", "3"],
                                       command="verify", equiv=False, explain=False)
                if failed == "2":
                    args.pr.extend(["4", "5"])
                result = live_pr.run(args)
                self.assertEqual(result["status"], "TOOL_ERROR")
                self.assertEqual(result["summary"]["verdict"], "TOOL_ERROR")
                self.assertEqual(result["counts"]["NO_GMIR_CHANGE"], 3)
                self.assertTrue((args.output/"run.json").is_file())
                report = json.loads((args.output/"report.json").read_text())
                row = report["prs"][int(failed) - 1]
                self.assertEqual(row["counts"], {"TOOL_ERROR": 1, "NO_GMIR_CHANGE": 1})
                self.assertEqual(row["runs"][1]["file"], good["filename"])
                self.assertIn(dict(pr=int(failed), file=path, stage="cat-file", reason=str(error)),
                              result["errors"])
                if failed == "2":
                    self.assertEqual(result["conflicts"][0]["pr"], 5)
                    self.assertEqual(result["summary"]["errors"], 3)
                else:
                    self.assertEqual(result["summary"]["errors"], 1)

    def test_output_errors_are_not_blob_errors(self):
        def apply(report, files, directory):
            report["patchedTree"] = "0"*40
            return files

        with (tempfile.TemporaryDirectory() as tmp, patch.object(gisel, "pr_files", return_value=[FILE]),
              patch.object(live_pr, "apply_patch", apply), patch.object(live_pr, "git", return_value=MIR.encode()),
              patch.object(Path, "write_bytes", side_effect=OSError("disk full"))):
            with self.assertRaisesRegex(OSError, "disk full"):
                live_pr.inspect("1", Path(tmp), None, "0"*40)

    def test_patch_failure_boundary(self):
        import subprocess
        with patch.object(gisel, "pr_files", return_value=[FILE]):
            with patch.object(live_pr, "apply_patch", side_effect=subprocess.TimeoutExpired("git", 60)):
                report = live_pr.inspect("7", None, None, "0"*40)
                self.assertEqual((report["pr"], report["stage"], report["status"]), (7, "patch", "TOOL_ERROR"))
            with patch.object(live_pr, "apply_patch", side_effect=RuntimeError("internal")):
                with self.assertRaisesRegex(RuntimeError, "internal"):
                    live_pr.inspect("7", None, None, "0"*40)


class LivePR(unittest.TestCase):
    def test_mips_msa_split_options(self):
        from tests.test_target_slices import MSA
        src, dst = MSA.split("=>\n")
        checks = ["; CHECK-LABEL: name: vector", "; CHECK: liveins: $r4"]
        checks.extend("; CHECK-NEXT: " + line for line in dst.splitlines()[2:])
        text = ("# RUN: llc -mtriple=mips -mcpu mips32r5 -mattr +msa,+nan2008,+fp64 "
                "-run-pass=instruction-select %s -o - | FileCheck %s\n---\nname: vector\n"
                "legalized: true\nregBankSelected: true\nbody: |\n  "
                + "\n  ".join(src.splitlines()[1:] + checks) + "\n...\n")
        for case in (text, text.replace("-mcpu ", "-mcpu=").replace("-mattr ", "-mattr=")):
            run, = live_pr.analyze(FILE, case, None, None)
            rewrite = run["functions"]["vector"]["obligation"]
            self.assertEqual(mir.read_rewrite(rewrite)[1]["model"], "msa")

    def test_mips_word(self):
        pair = (Path(__file__).resolve().parents[1]/"examples/mips-store.mir").read_text()
        src, dst = pair.split("=>\n")
        checks = ["; BOTH-LABEL: name: word", "; BIG: liveins: $r4, $r5"]
        checks.extend("; BIG-NEXT: " + line for line in dst.splitlines()[2:])
        text = ("# RUN: llc -mtriple=mips -mcpu=mips32r2 -run-pass=instruction-select %s "
                "-o - | FileCheck %s --check-prefixes=BOTH,BIG\n---\nname: word\n"
                "legalized: true\nregBankSelected: true\nbody: |\n  "
                + "\n  ".join(src.splitlines()[1:] + checks) + "\n...\n")

        def extract(case):
            run, = live_pr.analyze(FILE, case, None, None)
            return run["functions"]["word"]["obligation"]

        self.assertEqual(extract(text), pair)
        self.assertEqual(mir.read_rewrite(extract(text))[1]["model"], "mipsWord")
        for bad in (text.replace("-mtriple=mips", "-mtriple=mipsel"),
                    text.replace("-869", "-870"), text.replace("SWR %v", "SWR %p")):
            with self.assertRaises(mir.Unsupported):
                mir.read_rewrite(extract(bad))

    def test_two_postlegalizer_runs(self):
        command = ('llc -mtriple=aarch64 -run-pass=aarch64-postlegalizer-combiner '
                   '--aarch64postlegalizercombiner-only-enable-rule="bitfield_extract_from_and" '
                   '%s -o - | FileCheck %s')
        commands = [command, command.replace("-run-pass", "-passes")]
        body = MIR[MIR.index("---"):].replace("    %y:_(i32) = G_ADD %x, i32 0\n", "").replace("COPY %y", "COPY %x")
        text = "".join("# RUN: " + cmd + "\n" for cmd in commands) + body
        rows = list(live_pr.analyze(FILE, text, None, {}))
        self.assertEqual([row["command"] for row in rows], commands)
        for row in rows:
            fn = row["functions"]["identity"]
            self.assertEqual(fn["status"], "NO_GMIR_CHANGE")
            self.assertNotIn("obligation", fn)

    def test_overlapping_prefixes(self):
        text = (legal(MIR).replace("-run-pass", "-passes")
                .replace("FileCheck %s", "FileCheck %s --check-prefixes=CHECK,CHECK-B")
                .replace("    ; CHECK-NEXT: $w0 = COPY [[COPY]](i32)",
                         "    ; CHECK-A-NEXT: $w0 = COPY %other(i32)\n"
                         "    ; CHECK-B-NEXT: $w0 = COPY [[COPY]](i32)"))
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [
                {FILE["filename"]: case} for case in (
                    text, text.replace("identity", "renamed"), text.replace("i32 0", "i32 1"))])
            self.assertEqual([r["countsByComparison"]["expected_mir_refines_input"] for r in data["prs"]],
                             [{"PROVED": 1}, {"PROVED": 1}, {"REFUTED": 1}])
            # The name of a function is no part of its statement.
            first, renamed, wrong = (next(iter(run["functions"].values())) for r in data["prs"] for run in expected(r))
            self.assertEqual(first["digest"], renamed["digest"])
            self.assertNotEqual(first["digest"], wrong["digest"])

    def test_check_only_change_with_quoted_prefixes(self):
        first = MIR.replace("identity", "first").replace("CHECK", "ALT")
        second = first[first.index("---"):].replace("first", "second")
        changed = first.replace("    ; ALT-NEXT: $w0 = COPY [[COPY]](i32)",
                                "    ; ALT-NEXT: [[V:%[0-9]+]]:_(i32) = G_ADD [[COPY]], i32 1\n"
                                "    ; ALT-NEXT: $w0 = COPY [[V]](i32)")
        initial, changes = {}, {}
        flags = ("--check-prefix=ALT", '"--check-prefix=""ALT"""', '--check-prefix="ALT"',
                 "--check-prefixes='ALT,POST' --allow-unused-prefixes")
        for i, flag in enumerate(flags):
            path = FILE["filename"].replace("identity", f"case{i}")
            initial[path] = legal(first + second).replace("FileCheck %s", "FileCheck %s " + flag)
            changes[path] = legal(changed + second).replace("FileCheck %s", "FileCheck %s " + flag)
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [changes], initial=initial)
            # The driver reads the plain flag only. It must report each other command line, and give no verdict for it.
            plain, *quoted = changes
            run, = expected(data)
            self.assertEqual(run["test"]["path"], plain)
            self.assertEqual({k: v["status"] for k, v in run["functions"].items()}, {"first": "REFUTED", "second": "PROVED"})
            self.assertEqual({x["path"]: x["reason"] for x in data["pullRequest"]["skipped"]},
                             dict(zip(quoted, ("unsupported FileCheck pipeline", *["invalid or duplicate FileCheck prefix"] * 2))))
            self.assertEqual(data["summary"]["unsupported"], len(quoted))
            self.assertEqual(data["summary"]["verdict"], "EXPECTATION_REFUTED")

    def test_bitcast_byte_order(self):
        def compare(triple, header=""):
            text = MIR.replace("aarch64", triple).replace("    %y:_(i32) = G_ADD %x, i32 0",
                "    %v:_(<2 x i16>) = G_BITCAST %x\n    %y:_(i32) = G_BITCAST %v")
            if header:
                text = text.replace("---\n", "--- |\n  " + header + "\n...\n---\n")
            run, = live_pr.analyze(FILE, text, None, {})
            return run["functions"].get("identity", run)

        for triple in ("amdgcn-amd-amdhsa", "amdgpu8.03-mesa-mesa3d"):
            with self.subTest(triple=triple):
                row = compare(triple)
                self.assertEqual(row["status"], "PENDING")
                self.assertIn(triple, row["boundary"]["byteOrderSource"])
                self.assertIn("G_BITCAST", row["obligation"])
                row = compare(triple, 'target datalayout = "e-p:64:64"')
                self.assertEqual(row["boundary"]["byteOrderSource"], "DataLayout")
        for triple, header in [("unknown", ""), ("amdgpuBad", ""), ("amdgcn", 'target datalayout = "E"'),
                               ("amdgcn", 'target datalayout = "e-E"'),
                               ("amdgcn", 'target triple = "aarch64"'),
                               ("amdgcn -mtriple=aarch64", "")]:
            with self.subTest(triple=triple, header=header):
                row = compare(triple, header)
                self.assertEqual(row["status"], "UNSUPPORTED")
                self.assertRegex(row["reason"], "bitcast|conflict|triple")

    def test_amdgpu_byte_order_does_not_supply_pointer_layout(self):
        src = ["bb.0:", "%a:_(i64) = COPY $x0", "%p:_(p0) = G_INTTOPTR %a",
               "%b:_(i64) = G_PTRTOINT %p", "$x0 = COPY %b(i64)"]
        dst = src[:2] + ["$x0 = COPY %a(i64)"]
        row = gisel.compare(src, dst, None, {}, False, "", triple="amdgcn", fixture=True)
        self.assertIn("missing DataLayout", row["reason"])

    def test_memory_options(self):
        for option in ("amdgpu-memcpy-loop-unroll", "mem-intrinsic-expand-size"):
            line = f"llc -global-isel %s -{option}="
            self.assertEqual(gisel.options(line + "7")[-1], f"-{option}=7")
            with self.assertRaises(ValueError):
                gisel.options(line + "x")

    def test_unregistered_pr(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            data = verify(gisel.BIN, root, [{FILE["filename"]: legal(MIR)}], options=["--equiv"])
            # The two compilers give one output, and the FileCheck lines have a proof in both directions.
            self.assertEqual(data["countsByComparison"], {"patched_refines_main": {"NO_GMIR_CHANGE": 1},
                                                          "expected_mir_refines_input": {"PROVED": 1}})
            request = data["pullRequest"]
            self.assertNotEqual(request["pins"]["main"], request["pins"]["mergeBase"])
            self.assertIn("patchedTree", request)
            self.assertTrue(request["equivalence"])
            result = expected(data)[0]["functions"]["identity"]
            self.assertEqual((result["conclusion"], result["direction"]), ("behavioral_equivalence", "both"))
            self.assertEqual((result["forwardStatus"], result["reverse"]["status"]), ("PROVED", "PROVED"))

    def test_semantic_classification(self):
        text = """# RUN: llc -mtriple=aarch64 -run-pass=legalizer %s -o - | FileCheck %s
---
name: cmp
body: |
  bb.0:
    liveins: $s0, $s1
    ; CHECK-LABEL: name: cmp
    ; CHECK: liveins: $s0, $s1
    ; CHECK-NEXT: {{  $}}
    ; CHECK-NEXT: [[A:%[0-9]+]]:_(f32) = COPY $s0
    ; CHECK-NEXT: [[B:%[0-9]+]]:_(f32) = COPY $s1
    ; CHECK-NEXT: [[V:%[0-9]+]]:_(i1) = G_FCMP floatpred(olt), [[B]](f32), [[A]]
    ; CHECK-NEXT: [[R:%[0-9]+]]:_(i32) = G_ZEXT [[V]](i1)
    ; CHECK-NEXT: $w0 = COPY [[R]](i32)
    ; CHECK-NEXT: RET_ReallyLR implicit $w0
    %x:_(f32) = COPY $s0
    %y:_(f32) = COPY $s1
    %cmp:_(i1) = G_FCMP floatpred(ogt), %x(f32), %y
    %z:_(i32) = G_ZEXT %cmp(i1)
    $w0 = COPY %z(i32)
    RET_ReallyLR implicit $w0
...
"""
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [{FILE["filename"]: text}], options=["--equiv"])
            row = expected(data)[0]["functions"]["cmp"]
            self.assertEqual((row["status"], row["conclusion"]), ("PROVED", "behavioral_equivalence"), row)
            self.assertEqual((row["forwardStatus"], row["reverse"]["status"]), ("PROVED", "PROVED"))

    def test_reverse_refutation_preserves_forward_counts(self):
        text = legal(MIR.replace("G_ADD %x, i32 0", "nuw G_ADD %x, i32 1")
                     .replace("; CHECK-NEXT: $w0 = COPY [[COPY]](i32)",
                              "; CHECK-NEXT: [[V:%[0-9]+]]:_(i32) = G_ADD [[COPY]], i32 1\n"
                              "    ; CHECK-NEXT: $w0 = COPY [[V]](i32)"))
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [{FILE["filename"]: text}], options=["--equiv"])
            result = expected(data)[0]["functions"]["identity"]
            # `--equiv` asks for both directions, so the row is REFUTED. The forward proof stays visible.
            self.assertEqual(data["countsByComparison"]["expected_mir_refines_input"], {"REFUTED": 1})
            self.assertEqual((result["status"], result["forwardStatus"]), ("REFUTED", "PROVED"))
            reverse = result["reverse"]
            self.assertEqual((reverse["status"], reverse["direction"]), ("REFUTED", "old_refines_new"))
            # The sum of this input wraps: the old side is poison and the new side has the value 0.
            self.assertEqual(reverse["witness"], [[4294967295], [[0, None]]])

    def test_partial_and_unchanged(self):
        partial = MIR.replace("    %y:_(i32) = G_ADD %x, i32 0",
                              "    %a:_(i32) = G_XOR %x, i32 42\n    %y:_(i32) = nuw G_ADD %a, i32 1")
        partial = partial.replace("; CHECK-NEXT: $w0 = COPY [[COPY]](i32)",
                                  "; CHECK-NEXT: [[A:%[0-9]+]]:_(i32) = G_XOR [[COPY]], i32 42\n"
                                  "    ; CHECK-NEXT: [[V:%[0-9]+]]:_(i32) = G_ADD [[A]], i32 1\n"
                                  "    ; CHECK-NEXT: $w0 = COPY [[V]](i32)")
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [{FILE["filename"]: legal(text)} for text in (MIR, partial)], options=["--equiv"])
            for pr in data["prs"]:
                # The two compilers give one output. That comparison has no proof and no claim.
                run, = (r for r in pr["runs"] if r["comparison"] == "patched_refines_main")
                self.assertEqual((run["unchangedFunctions"], run.get("functions", {})), (["identity"], {}))
            whole, changed = (expected(pr)[0]["functions"]["identity"] for pr in data["prs"])
            self.assertEqual((whole["forwardStatus"], whole["reverse"]["status"]), ("PROVED", "PROVED"))
            self.assertEqual((changed["forwardStatus"], changed["reverse"]["status"]), ("PROVED", "REFUTED"))
            (value,), _ = changed["reverse"]["witness"]
            self.assertEqual(value ^ 42, (1 << 32) - 1)

    def test_implementation_files_are_only_for_patch_application(self):
        cpp = "llvm/lib/Transform.cpp"
        td = "llvm/include/Rules.td"
        old = "auto R = B.buildSub(Ty, Left, Right);\n"
        changes = {cpp: old.replace("Left, Right", "Right, Left"),
                   td: "def Id : GICombineRule<(defs root:$r), (match (G_XOR $r, $x, 0)), "
                       "(apply (COPY $r, $x))>;\n"}
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [changes, {**changes, FILE["filename"]: legal(MIR)}],
                          initial={cpp: old})
            only, mixed = data["prs"]
            for entry in (only, mixed):
                self.assertTrue({cpp, td} <= set(entry["pullRequest"]["pins"]["paths"]))
                self.assertIn("patchedTree", entry["pullRequest"])
                self.assertFalse({cpp, td} & {run["test"]["path"] for run in entry["runs"]})
            # A change without a test proves nothing.
            self.assertEqual(only["runs"], [])
            self.assertEqual((only["summary"]["proven"], only["summary"]["refuted"]), (0, 0))
            self.assertNotIn(only["summary"]["verdict"], ("PROVED", "PARTIAL"))
            self.assertEqual(mixed["countsByComparison"]["expected_mir_refines_input"], {"PROVED": 1})
            self.assertEqual({run["test"]["path"] for run in mixed["runs"]}, {FILE["filename"]})

    def test_conflicting_non_test_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            error = verify(gisel.BIN, Path(tmp), [{"README": "pr", FILE["filename"]: legal(MIR)}],
                           conflict=True)
            self.assertIn("PATCH_CONFLICT", error)
            self.assertIn("README", error)
            # No verdict exists without the patch.
            self.assertFalse((Path(tmp)/"out/report.json").exists())

    def test_changed_functions(self):
        text = MIR + MIR.replace("identity", "other")
        line = text.splitlines().index("name: other") + 1
        item = dict(FILE, status="modified", additions=1,
                    patch=f"@@ -{line} +{line} @@\n-name: old\n+name: other")
        self.assertEqual(list(live_pr.changed_functions(item, text)), ["other"])
        last = text.rstrip().splitlines()
        renamed = dict(item, status="renamed", patch=item["patch"] +
                       f"\n@@ -{len(last)} +{len(last)} @@\n-... \n+...\n\\ No newline at end of file",
                       additions=2)
        self.assertEqual(list(live_pr.changed_functions(renamed, text.rstrip())), ["other"])
        with self.assertRaisesRegex(ValueError, "diff disagrees"):
            live_pr.changed_functions(item, text.replace("other", "new"))
        with self.assertRaisesRegex(ValueError, "incomplete file diff"):
            live_pr.changed_functions(dict(item, additions=2), text)

    def test_document_changes(self):
        def select(old, new):
            delta = list(difflib.unified_diff(old.splitlines(), new.splitlines(), lineterm=""))[2:]
            item = dict(FILE, status="modified", patch="\n".join(delta),
                        additions=sum(s.startswith("+") for s in delta),
                        deletions=sum(s.startswith("-") for s in delta))
            return list(live_pr.changed_functions(item, new))

        first = MIR[MIR.index("---"):].replace("identity", "peach")
        second = first.replace("peach", "plum").rstrip()
        pair = first + second
        self.assertEqual(select(first, pair), ["plum"])
        self.assertEqual(select(second, pair), ["peach"])
        self.assertEqual(select(pair, pair.replace("...\n", "\n# ordinary note\n...\n\n")), [])
        self.assertEqual(select(pair, pair.replace("CHECK: liveins", "CHECK: changed", 1)), ["peach"])
        custom = MIR.replace("FileCheck %s", "FileCheck %s --check-prefix=ALT").replace("CHECK", "ALT")
        self.assertEqual(select(custom, custom.replace("ALT: liveins", "ALT: changed")), ["identity"])
        custom = MIR.replace("FileCheck %s", "FileCheck %s --check-prefixes='ALT,POST'").replace("CHECK", "POST")
        invalid = custom.splitlines()[0].replace("ALT,POST", "ALT,") + "\n"
        with self.assertRaisesRegex(ValueError, "invalid check prefixes"):
            live_pr.pipeline(invalid.partition("RUN: ")[2])
        self.assertEqual(select(invalid + custom, invalid + custom.replace("POST: liveins", "POST: changed")),
                         ["identity"])
        self.assertEqual(select(pair, pair.replace("plum", "pear")), ["pear"])
        self.assertEqual(select(pair, pair.replace("    RET_ReallyLR implicit $w0\n", "", 1)), ["peach"])
        self.assertEqual(select(pair, pair.replace("    ; CHECK: liveins: $w0\n", "", 1)), ["peach"])
        with self.assertRaisesRegex(ValueError, "deleted.*peach"):
            select(pair, second)
        with self.assertRaisesRegex(ValueError, "duplicate MachineFunction"):
            select(pair, pair.replace("plum", "peach"))
        ir = '--- |\n  define void @fruit() { ret void }\n...\n'
        self.assertEqual(select(ir + pair, ir.replace("fruit", "tree") + pair), [])
        self.assertEqual(select(pair, pair.replace("COPY $w0", "COPY $w1").replace("\n", "\r\n")),
                         ["peach", "plum"])

    def test_truncated_hunk(self):
        item = dict(FILE, status="modified", additions=1, deletions=0,
                    patch="@@ -1,1 +1,2 @@\n+" + MIR.splitlines()[0])
        with self.assertRaisesRegex(ValueError, "incomplete file diff"):
            live_pr.changed_functions(item, MIR)

    def test_incomplete_checks(self):
        lines = gisel.functions(MIR.replace("CHECK-NEXT", "CHECK", 1), "dump")
        with self.assertRaisesRegex(ValueError, "non-contiguous"):
            live_pr.extract("identity", lines["identity"], "CHECK")

    def test_changing_pr(self):
        with patch.object(gisel, "github", side_effect=[PR, [FILE], dict(PR, head=PR["base"])]):
            with self.assertRaisesRegex(ValueError, "changing PR"):
                list(gisel.inputs(["42"], {}))
