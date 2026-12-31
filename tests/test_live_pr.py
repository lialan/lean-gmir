from pathlib import Path
import re
import sys
import tempfile
import unittest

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
FILE = dict(filename="llvm/test/CodeGen/AArch64/identity.mir", status="added")


def legal(text):
    """LLVM accepts no literal operand of G_ADD or G_XOR. Give each literal its own G_CONSTANT, in the input and in the expectation."""
    text = re.sub(r"^( +)(%.*) = (.*G_\w+) (%\w+), i32 (\d+)$", r"\1%c\5:_(i32) = G_CONSTANT i32 \5\n\1\2 = \3 \4, %c\5",
                  text, flags=re.M)
    return re.sub(r"^( +; \w+-NEXT: )(.*) = (.*G_\w+) (\[\[\w+\]\]), i32 (\d+)$",
                  r"\1[[C\5:%[0-9]+]]:_(i32) = G_CONSTANT i32 \5\n\1\2 = \3 \4, [[C\5]]", text, flags=re.M)


def expected(report):
    """The runs that compare the input of a test with its FileCheck lines, and not the outputs of the two compilers."""
    return [run for run in report["runs"] if run["comparison"] == "expected_mir_refines_input"]


class LivePR(unittest.TestCase):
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
