import difflib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
import gisel
import live_pr
import mir
from tests.live_repo import verify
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


class FPRSelection(unittest.TestCase):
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


class LivePR(unittest.TestCase):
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
        text = (MIR.replace("-run-pass", "-passes")
                .replace("FileCheck %s", "FileCheck %s --check-prefixes=CHECK,CHECK-B")
                .replace("    ; CHECK-NEXT: $w0 = COPY [[COPY]](i32)",
                         "    ; CHECK-A-NEXT: $w0 = COPY %other(i32)\n"
                         "    ; CHECK-B-NEXT: $w0 = COPY [[COPY]](i32)"))
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [
                {FILE["filename"]: case} for case in (
                    text, text.replace("identity", "renamed"), text.replace("i32 0", "i32 1"))])
            reports = json.loads((Path(data["output"])/"report.json").read_bytes())["prs"]
            self.assertEqual([r["counts"] for r in reports],
                             [{"PROVED": 1}, {"PROVED": 1}, {"REFUTED": 1}])
            self.assertEqual(data["uniqueDirections"], 2)

    def test_check_only_change_with_quoted_prefixes(self):
        first = MIR.replace("identity", "first").replace("CHECK", "ALT")
        second = first[first.index("---"):].replace("first", "second")
        changed = first.replace("    ; ALT-NEXT: $w0 = COPY [[COPY]](i32)",
                                "    ; ALT-NEXT: [[V:%[0-9]+]]:_(i32) = G_ADD [[COPY]], i32 1\n"
                                "    ; ALT-NEXT: $w0 = COPY [[V]](i32)")
        same = second.replace("    %y:_(i32) = G_ADD %x, i32 0\n", "").replace("COPY %y", "COPY %x")
        initial, changes = {}, {}
        flags = ("--check-prefix=ALT", '"--check-prefix=""ALT"""', '--check-prefix="ALT"',
                 "--check-prefixes='ALT,POST'")
        for i, flag in enumerate(flags):
            path = FILE["filename"].replace("identity", f"case{i}")
            initial[path] = (first + second).replace("FileCheck %s", "FileCheck %s " + flag)
            changes[path] = (changed + same).replace("FileCheck %s", "FileCheck %s " + flag)
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [changes], initial=initial)
            report = json.loads((Path(data["output"])/"report.json").read_bytes())
            self.assertEqual(len(report["runs"]), len(changes))
            for run in report["runs"]:
                with self.subTest(command=run["command"]):
                    self.assertEqual({k: v["status"] for k, v in run["functions"].items()},
                                     {"first": "REFUTED", "second": "NO_GMIR_CHANGE"})
                    self.assertEqual(run["functions"]["first"]["forward"]["replay"], "ACCEPTED")
            self.assertEqual(data["uniqueDirections"], 1)
            self.assertEqual(data["summary"]["verdict"], "REFUTED")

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
            data = verify(gisel.BIN, root, [{FILE["filename"]: MIR}])
            self.assertEqual(data["counts"], {"PROVED": 1})
            report = json.loads((Path(data["output"])/"report.json").read_bytes())
            self.assertEqual(data["countsBySource"], report["countsBySource"])
            self.assertNotEqual(report["main"], report["mergeBase"])
            self.assertIn("patchedTree", report)
            result = report["runs"][0]["functions"]["identity"]
            self.assertFalse(report["forwardOnly"])
            self.assertEqual(result["classification"], "EQUIVALENCE")
            self.assertEqual(result["reverse"]["replay"], "ACCEPTED")
            self.assertEqual(result["forward"]["replay"], "ACCEPTED")

    def test_semantic_classification(self):
        text = """# RUN: llc -mtriple=aarch64 -run-pass=legalizer %s -o - | FileCheck %s
---
name: cmp
body: |
  bb.0:
    liveins: $w0, $w1
    ; CHECK-LABEL: name: cmp
    ; CHECK: liveins: $w0, $w1
    ; CHECK-NEXT: {{  $}}
    ; CHECK-NEXT: [[A:%[0-9]+]]:_(i32) = COPY $w0
    ; CHECK-NEXT: [[B:%[0-9]+]]:_(i32) = COPY $w1
    ; CHECK-NEXT: [[V:%[0-9]+]]:_(i1) = G_FCMP floatpred(olt), [[B]], [[A]]
    ; CHECK-NEXT: [[R:%[0-9]+]]:_(i32) = G_ZEXT [[V]]
    ; CHECK-NEXT: $w0 = COPY [[R]](i32)
    ; CHECK-NEXT: RET_ReallyLR implicit $w0
    %x:_(i32) = COPY $w0
    %y:_(i32) = COPY $w1
    %cmp:_(i1) = G_FCMP floatpred(ogt), %x, %y
    %z:_(i32) = G_ZEXT %cmp
    $w0 = COPY %z
    RET_ReallyLR implicit $w0
...
"""
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [{FILE["filename"]: text}])
            report = json.loads((Path(data["output"])/"report.json").read_bytes())
            row = report["runs"][0]["functions"]["cmp"]
            self.assertEqual(row["classification"], "EQUIVALENCE")
            self.assertEqual(data["checkedDirections"], {"PROVED": 2})
            for direction in ("forward", "reverse"):
                self.assertEqual(row[direction]["strategy"], "semantics")
                self.assertEqual(row[direction]["replay"], "ACCEPTED")

    def test_reverse_refutation_preserves_forward_counts(self):
        text = (MIR.replace("G_ADD %x, i32 0", "nuw G_ADD %x, i32 1")
                .replace("; CHECK-NEXT: $w0 = COPY [[COPY]](i32)",
                         "; CHECK-NEXT: [[V:%[0-9]+]]:_(i32) = G_ADD [[COPY]], i32 1\n"
                         "    ; CHECK-NEXT: $w0 = COPY [[V]](i32)"))
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [{FILE["filename"]: text}])
            report = json.loads((Path(data["output"])/"report.json").read_bytes())
            result = report["runs"][0]["functions"]["identity"]
            self.assertEqual(data["counts"], {"PROVED": 1})
            self.assertEqual(data["checkedDirections"], {"PROVED": 1, "REFUTED": 1})
            self.assertEqual(result["classification"], "FORWARD_REFINEMENT")
            self.assertEqual(result["status"], "PROVED")
            self.assertEqual(result["reverse"]["status"], "REFUTED")
            self.assertEqual(result["reverse"]["replay"], "ACCEPTED")
            self.assertEqual(result["boundary"]["outputs"], ["$w0"])

    def test_partial_and_unchanged(self):
        same = MIR.replace("    %y:_(i32) = G_ADD %x, i32 0\n", "").replace("COPY %y", "COPY %x")
        partial = MIR.replace("    %y:_(i32) = G_ADD %x, i32 0",
                              "    %a:_(i32) = G_XOR %x, i32 42\n    %y:_(i32) = nuw G_ADD %a, i32 1")
        partial = partial.replace("; CHECK-NEXT: $w0 = COPY [[COPY]](i32)",
                                  "; CHECK-NEXT: [[A:%[0-9]+]]:_(i32) = G_XOR [[COPY]], i32 42\n"
                                  "    ; CHECK-NEXT: [[V:%[0-9]+]]:_(i32) = G_ADD [[A]], i32 1\n"
                                  "    ; CHECK-NEXT: $w0 = COPY [[V]](i32)")
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [{FILE["filename"]: text} for text in (same, partial)])
            report = json.loads((Path(data["output"])/"report.json").read_bytes())
            unchanged, changed = [pr["runs"][0]["functions"]["identity"] for pr in report["prs"]]
            self.assertEqual(unchanged["status"], "NO_GMIR_CHANGE")
            self.assertNotIn("forward", unchanged)
            self.assertEqual(data["checkedDirections"], {"PROVED": 1, "REFUTED": 1})
            self.assertEqual(changed["classification"], "FORWARD_REFINEMENT")
            self.assertEqual(changed["forward"]["replay"], "ACCEPTED")
            self.assertEqual(changed["reverse"]["status"], "REFUTED")
            self.assertEqual(changed["reverse"]["replay"], "ACCEPTED")
            self.assertTrue(changed["reverse"]["certificate"])

    def test_implementation_files_are_only_for_patch_application(self):
        cpp = "llvm/lib/Transform.cpp"
        td = "llvm/include/Rules.td"
        old = "auto R = B.buildSub(Ty, Left, Right);\n"
        changes = {cpp: old.replace("Left, Right", "Right, Left"),
                   td: "def Id : GICombineRule<(defs root:$r), (match (G_XOR $r, $x, 0)), "
                       "(apply (COPY $r, $x))>;\n"}
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [changes, {**changes, FILE["filename"]: MIR}],
                          initial={cpp: old})
            output = Path(data["output"])
            only, mixed = json.loads((output/"report.json").read_bytes())["prs"]
            for entry in (only, mixed):
                self.assertEqual(set(entry["skipped"]), {cpp, td})
                self.assertIn("patchedTree", entry)
            self.assertEqual(only["runs"], [])
            self.assertEqual(only["counts"], {"UNSUPPORTED": 1})
            self.assertIn("no changed", only["reason"])
            self.assertEqual(mixed["counts"], {"PROVED": 1})
            self.assertEqual([run["file"] for run in mixed["runs"]], [FILE["filename"]])
            self.assertEqual(data["uniqueDirections"], 1)

    def test_conflicting_non_test_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = verify(gisel.BIN, Path(tmp), [{"README": "pr", FILE["filename"]: MIR}],
                          conflict=True)
            self.assertEqual(data["status"], "PATCH_CONFLICT")
            self.assertIn("README", data["conflicts"][0]["reason"])
            self.assertEqual(data["uniqueDirections"], 0)
            report = json.loads((Path(data["output"])/"report.json").read_bytes())
            self.assertEqual(report["runs"], [])
            self.assertNotIn("patchedTree", report)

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
