"""Local regressions for PR selection, extraction and reporting."""
from pathlib import Path
import subprocess
import tempfile
from unittest.mock import patch
import unittest

from tests import test_live_pr
from tests.test_live_pr import FILE, MIR, PR, gisel, live_ir, live_pr
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


def command_rows(text, fields):
    """Split the leading fields of each PR fixture, preserving the complete RUN command."""
    for line in text.strip().splitlines():
        yield line.split(" ", fields)


def analyze(text, old=None):
    item = FILE if old is None else test_live_pr.Frontend.change(old, text)
    return list(live_pr.analyze(item, text, None, {}))


def selected(old, new):
    lines = live_pr.changed_lines(test_live_pr.Frontend.change(old, new), new)
    return list(live_ir.selected(live_ir.definitions(new), lines))


class Incremental(unittest.TestCase):
    def test_p037_vscale_module_edit(self):
        command = MIR.splitlines()[0]
        doc = """---
name: identity
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $x0
    ; CHECK-LABEL: name: identity
    ; CHECK: liveins: $x0
    ; CHECK-NEXT: {{  $}}
    ; CHECK-NEXT: [[X:%[0-9]+]]:_(i64) = COPY $x0
    ; CHECK-NEXT: [[S:%[0-9]+]]:_(i64) = G_VSCALE i64 9
    ; CHECK-NEXT: [[R:%[0-9]+]]:_(i64) = G_SUB [[X]], [[S]]
    ; CHECK-NEXT: $x0 = COPY [[R]](i64)
    ; CHECK-NEXT: RET_ReallyLR implicit $x0
    %0:_(i64) = COPY $x0
    %1:_(i64) = G_VSCALE i64 9
    %2:_(i64) = G_SUB %0, %1
    $x0 = COPY %2
    RET_ReallyLR implicit $x0
...
"""
        module = "--- |\n  define void @identity() vscale_range(1,16) { ret void }\n"
        module += "  define void @other() { ret void }\n...\n"
        old = command + "\n" + module + doc + doc.replace("identity", "other")
        changed = old.replace("1,16", "1,8")
        for text in (changed, old.replace(" vscale_range(1,16)", ""), old.replace(module, "")):
            row, = analyze(text, old)
            self.assertEqual(list(row["functions"]), ["identity"])
        self.assertEqual(analyze(changed, old)[0]["functions"]["identity"]["boundary"]["vscaleRange"], [1, 8])
        mixed = changed.replace("name: other\n    ; CHECK:", "name: other\n    ; CHECK: ")
        self.assertEqual(set(analyze(mixed, old)[0]["functions"]), {"identity", "other"})
        self.assertFalse(analyze(old.replace("--- |", "--- |2"), old)[0]["functions"])
        self.assertIn("identity", analyze(old.replace("1,16", "1,foo"), old)[0]["functions"])

    def test_p038_quoted_machine_names(self):
        doc = MIR.split("\n", 1)[1]
        for name in ("a:b", "a+b", "a@b", "f(1)", "a #b", "it's", "a#b"):
            quoted = "'" + name.replace("'", "''") + "' # fn"
            text = doc.replace("name: identity", "name: " + quoted, 1) + doc
            self.assertEqual(list(gisel.functions(text, "dump")), [name, "identity"])
        for bad in ("'identity'", "'it’s' extra", "'broken", "'it\'s'", "''"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                gisel.functions(doc.replace("name: identity", "name: " + bad, 1) + doc, "dump")

    def test_p039_attached_metadata(self):
        old = ("define void @a() {\n call void @foo(), !prof !0\n ret void\n}\n"
               "define void @b() { ret void } ; !0\ndeclare void @foo()\n"
               '!0 = !{!"branch_weights", i32 9}\n!1 = !{!"other"}\n')
        self.assertEqual(selected(old, old.replace("i32 9", "i32 2")), ["a"])
        self.assertEqual(selected(old, old.replace("other", "unused")), [])
        cycle = old.replace('!"branch_weights"', "!2") + "!2 = distinct !{!0, i32 1}\n"
        self.assertEqual(selected(cycle, cycle.replace("i32 1", "i32 2")), ["a"])
        self.assertEqual(selected(old, old + "!llvm.module.flags = !{!1}\n"), ["a", "b"])
        for bad in (old + "!0 = !{}\n", old.replace("9}", "9]"), old.replace("9}", "9")):
            with self.assertRaises(ValueError):
                selected(old, bad)

    def test_p040_label_spacing(self):
        base = analyze(MIR)[0]["functions"]
        for gap in ("   ", "\t", " \t"):
            text = MIR.replace("LABEL: name: ", "LABEL: name:" + gap)
            self.assertEqual(analyze(text)[0]["functions"], base)
        for label in ("name:identity", "name: identity2", "name: ident.*"):
            text = MIR.replace("LABEL: name: identity", "LABEL: " + label)
            self.assertEqual(analyze(text)[0]["functions"]["identity"]["status"], "UNSUPPORTED")

    def test_p041_mir_stream(self):
        base = analyze(MIR)[0]["functions"]
        for flag in ("--o -", "-o=-", "--o=-", "-simplify-mir -o -", "-x=mir -o -", "-x mir -o -"):
            self.assertEqual(analyze(MIR.replace("-o -", flag))[0]["functions"], base)
        for flag in ("-o /dev/null", "-o out", "-o - --o=-", "-x ir", "-x mir -x=mir",
                     "-simplify-mir=0", "-simplify-mir -simplify-mir"):
            bad, good = analyze(MIR.splitlines()[0].replace("-o -", flag) + "\n" + MIR)
            self.assertEqual(bad["status"], "UNSUPPORTED")
            self.assertEqual(good["functions"], base)
        with self.assertRaises(ValueError):
            gisel.options("llc -x=mir %s -run-pass=legalizer", mir=True)


class Snapshots(unittest.TestCase):
    def metadata(self, header, page=None, again=None):
        with patch.object(gisel, "github", side_effect=[header, page, again or header]):
            return live_pr.inspect("5", None, None, "0"*40)

    def test_p042_incomplete_pr_header(self):
        for header in (None, {}, dict(PR, head=None), dict(PR, base={}), dict(PR, changed_files="1")):
            row = self.metadata(header)
            self.assertEqual((row["status"], row["stage"]), ("TOOL_ERROR", "metadata"))

    def test_p043_invalid_file_page(self):
        for page in (None, {}, [None], [{}], [dict(FILE, filename=None)], [dict(FILE, status="renamed")]):
            row = self.metadata(PR, page)
            self.assertEqual((row["status"], row["stage"]), ("TOOL_ERROR", "metadata"))

    def test_p044_duplicate_page_entries(self):
        header = dict(PR, changed_files=2)
        with patch.object(gisel, "github", side_effect=[header, [FILE, FILE], header]):
            with self.assertRaisesRegex(ValueError, "duplicate"):
                gisel.pr_files("5", {})

    def test_p045_count_drift(self):
        with patch.object(gisel, "github", side_effect=[PR, [FILE], dict(PR, changed_files=2)]):
            with self.assertRaisesRegex(ValueError, "changing PR"):
                gisel.pr_files("5", {})

    def test_p046_incomplete_comparison(self):
        for data in (None, {}, dict(merge_base_commit=None), dict(merge_base_commit=dict(sha=1))):
            with patch.object(gisel, "github", side_effect=[PR, [FILE], PR, data]):
                row = live_pr.inspect("5", None, None, "0"*40)
                self.assertEqual((row["status"], row["stage"]), ("TOOL_ERROR", "patch"))

    def test_p047_renamed_pass(self):
        entry = dict(filename="llvm/lib/CodeGen/GlobalISel/Other.cpp", status="renamed",
                     previous_filename="llvm/lib/CodeGen/GlobalISel/IRTranslator.cpp")
        report = {}
        with patch.object(gisel, "github", side_effect=[PR, [entry], PR]):
            gisel.pr_files("5", report)
        self.assertEqual(report["passHints"], ["ir-translator"])

    def test_p048_git_line_separators(self):
        for char in ("\f", "\v", "\u2028", "\u0085"):
            before = "; comment" + char + "+hidden"
            after = "; changed" + char + "-hidden"
            raw = f"diff --git a/t b/t\nindex 123..abc\n@@ -1 +1 @@\n-{before}\n+{after}\n"
            with patch.object(live_pr, "git", return_value=raw.encode()):
                item, = live_pr.patch_changes(["diff"], "start", "end", ["t"])
            self.assertEqual((item["additions"], item["deletions"]), (1, 1))
            self.assertEqual(live_pr.file_changes(item, after)[2], [(None, before)])

    def test_p049_repaired_embedded_target(self):
        text = MIR.replace("---\n", '--- |\n  target triple = "aarch64"\n...\n---\n')
        old = text.replace("  target triple", "target triple")
        row, = analyze(text, old)
        self.assertIn("obligation", row["functions"]["identity"])
        self.assertEqual(analyze(old, text)[0]["status"], "UNSUPPORTED")


class Application(unittest.TestCase):
    def setUp(self):
        import contextlib
        import compilers
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "alan li")
        self.git("config", "user.email", "me@alanli.org")
        self.base = self.commit("old\n")
        self.head = self.commit("new  \n")
        self.enterContext(patch.object(live_pr, "fetch_lock", contextlib.nullcontext))
        self.enterContext(patch.object(compilers, "REPO", self.root))
        self.enterContext(patch.object(gisel, "github", return_value=dict(merge_base_commit=dict(sha=self.base))))
        self.git("remote", "add", "origin", self.root.as_uri())

    def git(self, *args):
        return subprocess.check_output(["git", "-C", self.root, *args]).decode().strip()

    def commit(self, content):
        (self.root/"t").write_text(content)
        self.git("add", "t")
        self.git("commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def apply(self):
        report = dict(pr=5, main=self.base, base=self.base, head=self.head)
        rows = live_pr.apply_patch(report, [dict(filename="t", status="modified")], self.root)
        return report, rows

    def test_p050_fatal_apply_error(self):
        real = live_pr.git

        def fail(*args, **kwargs):
            if "apply" in args:
                raise subprocess.CalledProcessError(128, args, stderr=b"fatal: cannot write index")
            return real(*args, **kwargs)

        with patch.object(live_pr, "git", side_effect=fail), self.assertRaises(subprocess.CalledProcessError):
            self.apply()

    def test_p051_git_diff_prefix(self):
        self.git("config", "diff.noprefix", "true")
        report, rows = self.apply()
        self.assertEqual(report.get("patchedTree"), self.git("rev-parse", "HEAD^{tree}"))
        self.assertEqual(rows[0]["additions"], 1)

    def test_p052_whitespace_rewrite(self):
        self.git("config", "apply.whitespace", "fix")
        report, _ = self.apply()
        self.assertEqual(report["patchedTree"], self.git("rev-parse", "HEAD^{tree}"))


class CompilerRuns(unittest.TestCase):
    def route(self, triple, backend):
        text = f"; RUN: llc -global-isel -mtriple={triple} %s\ndefine void @f() {{ ret void }}\n"
        report = dict(runs=[], passHints=["legalizer"])
        with patch.object(live_ir, "builds") as build, patch.object(live_ir, "compare") as compare:
            live_ir.analyze(report, "f.ll", Path("f.ll"), text, None)
            build.assert_called_once_with(report, backend, Path("."))
            self.assertIn("-mtriple=" + triple, compare.call_args.args[2])
            self.assertEqual(report["runs"][0]["target"], backend)

    def test_p053_x86_32(self):
        for arch in ("i386", "i586", "i686"):
            self.route(arch + "-linux-gnu", "X86")

    def test_p054_arm_subarchitectures(self):
        for triple in ("thumb--", "thumbv7-linux", "armv7-darwin", "armeb-unknown"):
            self.route(triple, "ARM")

    def test_p055_mips64(self):
        self.route("mips64el-linux-gnuabi64", "Mips")

    def test_p056_amdgpu_hex_revision(self):
        from tests.test_live_extraction import ReadFirstLane
        case = ReadFirstLane()
        lhs, rhs = case.body(), case.body(value=4)
        target = dict(triple="amdgpu9.0a-amd-amdpal", layout="e")
        actual = live_ir.compare_function("define void @f() {", lhs, rhs, None, target)
        self.assertEqual(actual["obligation"], case.compare(lhs, rhs)["obligation"])
        self.assertTrue(gisel.is_amdgpu("amdgpu9.0a"))
        self.assertFalse(gisel.is_amdgpu("amdgpu9.abcd"))

    def test_p057_crash_wrapper(self):
        text = ("; RUN: not --crash llc -global-isel -mtriple aarch64_be %s -o - 2>&1 | FileCheck %s\n"
                "define void @f() { ret void }\n")
        report = dict(runs=[], passHints=[])
        with patch.object(live_ir, "builds") as build:
            live_ir.analyze(report, "f.ll", Path("f.ll"), text, None)
            build.assert_not_called()
        self.assertEqual(report["runs"][0]["status"], "SKIPPED")

    def control(self, triple, flag, stage=None):
        mode = "-run-pass=" + stage if stage else "-global-isel"
        command = f"llc -mtriple={triple} {mode} {flag} %s -o - | FileCheck %s"
        args = gisel.options(command, mir=bool(stage), expectation=bool(stage))
        self.assertIn("-" + flag.lstrip("-"), args)
        for invalid in (flag.partition("=")[0] + "=unknown", flag + " " + flag):
            with self.assertRaises(ValueError):
                gisel.options(command.replace(flag, invalid), mir=bool(stage), expectation=bool(stage))

    def test_p058_bank_selection_policy(self):
        self.control("i386-linux-gnu", "-regbankselect-greedy")
        self.control("amdgpu8.03", "-regbankselect-fast", "reg-bank-select")
        with self.assertRaises(ValueError):
            gisel.options("llc -global-isel -regbankselect-fast -regbankselect-greedy %s")

    def test_p059_relocation(self):
        for mode in ("pic", "ropi", "rwpi", "ropi-rwpi", "static"):
            self.control("armv7-linux", "-relocation-model=" + mode)

    def test_p060_code_model(self):
        self.control("aarch64-apple-darwin", "--code-model=tiny", "aarch64-prelegalizer-combiner")
        self.control("riscv32", "-code-model=small")

    def test_p061_float_abi(self):
        for mode in ("hard", "soft"):
            self.control("arm-linux-gnueabihf", "-float-abi=" + mode)

    def test_p062_debugify(self):
        self.control("aarch64", "-debugify-and-strip-all-safe", "legalizer")
        self.control("thumbv7", "-debugify-and-strip-all-safe=0", "reg-bank-select")

    def test_p063_encoding_annotation(self):
        self.control("amdgpu8.02", "-show-mc-encoding")

    def test_p064_atomic_strategy(self):
        for mode in ("DPP", "None"):
            self.control("amdgpu6.00-mesa-mesa3d", "-amdgpu-atomic-optimizer-strategy=" + mode)

    def test_p065_code_object_version(self):
        self.control("amdgpu11--amdhsa", "--amdhsa-code-object-version=6", "legalizer")

    def test_p066_legalizer_cse(self):
        self.control("aarch64", "-enable-cse-in-legalizer=1", "legalizer")

    def test_p067_vector_splat(self):
        self.control("aarch64", "-use-constant-int-for-fixed-length-splat=false")
        self.control("aarch64", "-use-constant-int-for-scalable-splat")

    def test_p068_dpp(self):
        self.control("amdgpu8.02", "-amdgpu-dpp-combine=false")

    def test_p069_arm_big_endian(self):
        self.control("armeb-unknown", "-enable-arm-gisel-bigendian")

    def test_p070_mfma(self):
        self.control("amdgpu9.0a", "-amdgpu-mfma-vgpr-form=0", "amdgpu-reg-bank-select,amdgpu-reg-bank-legalize")

    def test_p071_kernel_arguments(self):
        self.control("amdgpu8.03--", "-amdgpu-ir-lower-kernel-arguments=0")

    def test_p072_emulated_tls(self):
        self.control("aarch64-apple-darwin", "-emulated-tls")

    def test_p073_dynamic_stack(self):
        self.control("amdgpu9.00-amd-amdhsa", "-amdgpu-assume-dynamic-stack-object-size=1024")
        with self.assertRaises(ValueError):
            gisel.options("llc -global-isel -amdgpu-assume-dynamic-stack-object-size=-1 %s")

    def test_p074_incompatible_functions(self):
        self.control("amdgpu7.00-amd-amdhsa", "-amdgpu-enable-remove-incompatible-functions=0")

    def test_p075_consecutive_memops(self):
        self.control("aarch64-apple-ios", "-aarch64-postlegalizer-consecutive-memops=0")

    def test_p076_reduction_expansion(self):
        self.control("aarch64-apple-ios", "-disable-expand-reductions")

    def test_p077_xnack(self):
        self.control("amdgpu9.00-mesa-mesa3d", "--amdgpu-xnack=false")

    def test_p078_phi_deletion(self):
        self.control("aarch64", "-cgp-delete-phis=0")

    def test_p079_vgpr_indexing(self):
        self.control("amdgpu8.03", "-amdgpu-vgpr-index-mode", "instruction-select")


class Expectations(unittest.TestCase):
    def rule(self, stage, name):
        option = stage.replace("-", "") + "-only-enable-rule"
        run = f'llc -mtriple=aarch64 -run-pass={stage} --{option}="{name}" %s | FileCheck %s'
        self.assertEqual(live_pr.pipeline(run), ("CHECK", "aarch64", "e", False))
        self.assertEqual(live_pr.pipeline(run.replace("-run-pass", "-passes")), live_pr.pipeline(run))
        for bad in (run.replace("aarch64 ", "riscv64 "), run.replace(name, name + ",other"),
                    run.replace("run-pass=" + stage, "run-pass=legalizer")):
            with self.assertRaises(ValueError):
                live_pr.pipeline(bad)
        with self.assertRaises(ValueError):
            gisel.options(run, mir=True)

    def test_p080_binop_zero(self):
        self.rule("aarch64-prelegalizer-combiner", "binop_left_to_zero")

    def test_p081_constant_comparison(self):
        self.rule("aarch64-prelegalizer-combiner", "icmp_to_true_false_known_bits")

    def test_p082_load_or(self):
        self.rule("aarch64-prelegalizer-combiner", "load_or_combine")

    def test_p083_add_overflow(self):
        self.rule("aarch64-prelegalizer-combiner", "match_addos_saddo,match_addos_uaddo")

    def test_p084_multiply_overflow(self):
        for n in (0, 2):
            self.rule("aarch64-prelegalizer-combiner", f"mulo_by_{n}_umulo,mulo_by_{n}_smulo")

    def test_p085_branch_inversion(self):
        self.rule("aarch64-prelegalizer-combiner", "opt_brcond_by_inverting_cond")

    def test_p086_overlapping_and(self):
        for stage in ("pre", "post"):
            self.rule(f"aarch64-{stage}legalizer-combiner", "overlapping_and")

    def test_p087_compare_extensions(self):
        self.rule("aarch64-postlegalizer-combiner", "mutate_anyext_to_zext_icmp,mutate_anyext_to_zext_fcmp")

    def test_p088_shuffle_lowering(self):
        self.rule("aarch64-postlegalizer-lowering", "shuf_to_ins")

    def test_p089_pass_manager(self):
        flags = gisel.options("llc -mtriple=x86_64-linux-gnu -enable-new-pm -global-isel < %s")
        self.assertIn("-enable-new-pm", flags)

    def test_p090_lit_stderr(self):
        for sink in ("2>%t", "2> %t.err", "2> %t"):
            self.assertEqual(analyze(MIR.replace("-o -", "-o - " + sink))[0]["functions"],
                             analyze(MIR)[0]["functions"])
        for bad in ("2> arbitrary", "2> %t/dir", "2> %t 2>&1", "2>"):
            self.assertEqual(analyze(MIR.replace("-o -", "-o - " + bad))[0]["status"], "UNSUPPORTED")

    def test_p091_lit_output(self):
        self.assertEqual(gisel.options("llc -global-isel %s -o %t.out 2> %t.err"), ["-global-isel"])
        with self.assertRaises(ValueError):
            live_pr.pipeline("llc -run-pass=legalizer %s -o %t.out | FileCheck %s")

    def test_p092_missed_remarks(self):
        for value in ("gisel", "gisel.*", "gisel*"):
            flag = "-pass-remarks-missed=" + value
            self.assertIn(flag, gisel.options("llc -global-isel %s " + flag))
        with self.assertRaises(ValueError):
            gisel.options("llc -global-isel %s -pass-remarks-missed=.*")

    def test_p093_amd_instruction_select_remarks(self):
        cmd = ("llc -mtriple=amdgpu8.03 -run-pass=instruction-select -global-isel-abort=2 "
               "-disable-gisel-legality-check %s -o - | FileCheck %s")
        self.assertTrue(live_pr.pipeline(cmd)[3])
        for bad in (cmd.replace("amdgpu8.03", "aarch64"), cmd.replace("instruction-select", "legalizer")):
            with self.assertRaises(ValueError):
                live_pr.pipeline(bad)
        with self.assertRaises(ValueError):
            gisel.options(cmd, mir=True)

    def boundary(self, triple, stage, legalized):
        command = f"llc -mtriple={triple} -global-isel -stop-after={stage} < %s"
        flags = gisel.options(command)
        cut, = gisel.cuts(flags, "")
        self.assertEqual(cut, "after-" + stage)
        for state in ("true", "false"):
            doc = MIR.replace("body:", f"failedISel: false\nselected: false\nregBankSelected: false\nlegalized: {state}\nbody:")
            self.assertEqual(bool(gisel.functions(doc, cut)["identity"]), state == legalized)

    def test_p094_prelegalizer_cut(self):
        for triple, stage in (("aarch64", "aarch64"), ("riscv64", "riscv")):
            self.boundary(triple, stage + "-prelegalizer-combiner", "false")

    def test_p095_postlegalizer_cut(self):
        self.boundary("arm64-apple-ios", "aarch64-postlegalizer-combiner", "true")
        self.assertIn("-force-legal-indexing", gisel.options("llc -global-isel -force-legal-indexing %s"))

    def test_p096_localizer_cut(self):
        self.boundary("aarch64-linux-gnu", "localizer", "false")

    def test_p097_arm64eb(self):
        run = "llc -mtriple=arm64eb -run-pass=aarch64-prelegalizer-combiner %s | FileCheck %s"
        self.assertEqual(live_pr.pipeline(run)[2], "E")
        with self.assertRaises(ValueError):
            live_pr.pipeline(run, 'target datalayout = "e"')

    def test_p098_embedded_layout(self):
        run = "llc -run-pass=legalizer %s | FileCheck %s"
        for triple, layout in (("aarch64", "e"), ("aarch64_be", "E"), ("riscv32", "e-p:32:32")):
            self.assertEqual(live_pr.pipeline(run, f'target triple = "{triple}"')[2], layout)

    def test_p099_duplicate_triple(self):
        with self.assertRaises(ValueError):
            gisel.options("llc -global-isel -mtriple=aarch64 -mtriple=amdgcn %s")

    def test_p100_invalid_stdin(self):
        for redirection in ("%s <", "< < %s", "< -verify-machineinstrs %s"):
            with self.assertRaises(ValueError):
                gisel.options(f"llc -global-isel {redirection}")
        self.assertEqual(gisel.options("llc -global-isel <%s"), ["-global-isel"])


class ReferenceSource(unittest.TestCase):
    """Equivalent IR spellings must produce identical reference rewrites."""

    source = "define i32 @f(i32 %x) {\n %a = add nsw i32 %x, 4\n ret i32 %a\n}\n"

    def rewrite(self, text, name="f"):
        import ir
        signature = ("RET_ReallyLR implicit $w0", [("$w0", "i32")], [("$w0", "i32")])
        target = dict(triple="aarch64", layout="e-i64:64")
        return ir.reference(ir.definitions(text)[name], signature, target)

    def same(self, old, new):
        self.assertEqual(self.rewrite(self.source.replace(old, new)), self.rewrite(self.source))

    def test_p101_quoted_function(self):
        text = self.source.replace("@f", '@"f;v1"')
        self.assertEqual(self.rewrite(text, "f;v1"), self.rewrite(self.source))

    def test_p102_multiline_header(self):
        self.same("define i32 @f(", "define\n i32\n @f (\n")

    def test_p103_block_comment_definition(self):
        import ir
        text = "/*\ndefine i32 @ghost(i32 %x) {\nret i32 %x\n}\n*/\n" + self.source
        self.assertEqual(list(ir.definitions(text)), ["f"])

    def test_p104_inline_c_comment(self):
        self.same("add nsw", "add /* ; } */ nsw")

    def test_p105_close_on_return_line(self):
        self.same("%a\n}", "%a }")

    def test_p106_entry_block_label(self):
        self.same(" %a =", ' "entry;point": %a =')

    def test_p107_wrapped_instruction(self):
        self.same("i32 %x, 4", "i32\n %x,\n 4")

    def test_p108_adjacent_instructions(self):
        self.same("4\n ret", "4 ret")

    def test_p109_llvm_identifier_alphabet(self):
        self.same("%a", "%a.4-foo$")

    def test_p110_escaped_ssa_names(self):
        self.same("%a", r'%"a\3Btmp"')

    def test_p111_compact_punctuation(self):
        self.same("%a = add nsw i32 %x, 4", "%a=add nsw i32 %x,4")

    def test_p112_unsupported_sibling(self):
        text = 'define void @"other name"() #0 { ret void }\n' + self.source
        self.assertEqual(self.rewrite(text), self.rewrite(self.source))

    def test_p113_quoted_name_collision(self):
        import ir
        with self.assertRaisesRegex(gisel.Unsupported, "duplicate"):
            ir.definitions(self.source + self.source.replace("@f", r'@"\66"'))

    def test_p114_no_borrowed_terminator(self):
        import ir
        # A closing brace on a later definition cannot terminate a broken function.
        with self.assertRaises(gisel.Unsupported):
            ir.definitions(self.source.replace("}\n", "") + self.source.replace("@f", "@g"))

    def test_reject_unsupported_ir(self):
        for new in ("define signext i32", "define fastcc i32", "define i64"):
            with self.assertRaises(gisel.Unsupported):
                self.rewrite(self.source.replace("define i32", new))
        for bad in ("call void @g()", "unreachable", "br label %x", "ret i32 %x", "%x = freeze i32 %x"):
            with self.assertRaises(gisel.Unsupported):
                self.rewrite(self.source.replace(" ret", " " + bad + "\n ret"))


@real_library_check
class LocalReview(unittest.TestCase):
    command = b"; RUN: llc -mtriple=aarch64 -global-isel -stop-before=legalizer %s\n"
    source = command + b"define void @f() { ret void }\n"

    def setUp(self):
        from types import SimpleNamespace
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.args = SimpleNamespace(command="review", base_llc=Path(__file__), head_llc=Path(__file__),
                                    output=self.root/"out", diff_only=True, llc=Path(__file__), sources=[])
        batch = self.enterContext(patch.object(gisel, "region_batch")).return_value
        batch.answers = {}
        batch.totals.return_value = {}
        batch.directory = self.args.output
        self.compile = self.enterContext(patch.object(gisel, "compile_side", return_value=(
            dict(triple="aarch64", layout="e"), {})))

    def review(self, *files):
        import json
        for i, data in enumerate(files):
            path = self.root/(str(i) + (".mir" if self.args.command == "pass" else ".ll"))
            if data is not None:
                path.write_bytes(data)
            self.args.sources.append(str(path))
        result = gisel.review(self.args)
        saved = json.loads((self.args.output/"report.json").read_bytes())
        self.assertEqual(result["summary"], saved["summary"])
        return saved

    def test_p115_missing_local_file(self):
        data = self.review(None, self.source)
        self.assertEqual(data["counts"], {"TOOL_ERROR": 1, "NO_COMPARABLE_GMIR": 1})
        self.assertEqual(data["runs"][1]["test"], 1)

    def test_p116_github_contents_failure(self):
        files = [dict(FILE, filename="llvm/test/CodeGen/" + x + ".ll") for x in ("f", "g")]
        self.args.sources = ["22"]
        header = dict(PR, changed_files=2)
        responses = [header, files, header, subprocess.TimeoutExpired("gh", 60), self.source]
        with patch.object(gisel, "github", side_effect=responses):
            data = self.review()
        self.assertEqual(data["counts"], {"TOOL_ERROR": 1, "NO_COMPARABLE_GMIR": 1})
        self.assertEqual(data["tests"][0]["name"], files[0]["filename"])

    def test_p117_invalid_encoding(self):
        data = self.review(b"; comment \xff", self.source)
        self.assertEqual(data["counts"], {"INVALID_INPUT": 1, "NO_COMPARABLE_GMIR": 1})
        self.assertEqual(data["summary"]["invalid"], 1)

    def test_p118_utf8_signature(self):
        data = self.review(b"\xef\xbb\xbf" + self.source)
        self.assertEqual(self.compile.call_count, 2)
        self.assertEqual(data["runs"][0]["cut"], "legalizer")

    def test_p119_forward_invalid_name(self):
        self.args.command = "pass"
        with patch("region_capture.compiler_identity", return_value={}):
            report = self.review(MIR.replace("name: identity", "name: 'bad name'").encode(), MIR.encode())
        self.assertEqual(report["counts"], {"INVALID_INPUT": 1, "NO_COMPARABLE_GMIR": 1})
        self.assertEqual(self.compile.call_count, 2)

    def test_p120_review_expected_failure(self):
        negative = self.command.replace(b"llc", b"not --crash llc")
        report = self.review(negative + self.source)
        self.assertEqual(report["counts"], {"SKIPPED": 1, "NO_COMPARABLE_GMIR": 1})
        self.assertEqual(self.compile.call_count, 2)

    def test_p121_damaged_snapshot(self):
        self.compile.side_effect = [ValueError("duplicate MachineFunction"), self.compile.return_value,
                                    self.compile.return_value, self.compile.return_value]
        report = self.review(self.source, self.source)
        self.assertEqual(report["counts"], {"UNSUPPORTED": 1, "NO_COMPARABLE_GMIR": 1})
        self.assertIn("duplicate MachineFunction", report["runs"][0]["base"]["error"])

    def test_p122_validation_scope(self):
        self.args.diff_only = False
        source = self.source.replace(b"stop-before=legalizer", b"stop-after=ir-translator")
        self.compile.side_effect = [(dict(error="failed"), {}),
                                    (dict(dump="head.mir"), {"f": ["bb.0:"]})]
        with patch.object(gisel, "snapshot", side_effect=[("", dict(triple="arm", layout="e")),
                                                           ("", dict(triple="x86", layout="e"))]):
            data = self.review(source)
        self.assertEqual(data["validationCounts"], {"UNSUPPORTED": 1})
        self.assertEqual(data["summary"]["unsupported"], 1)

    def test_p123_failure_in_validation_source(self):
        self.args.diff_only = False
        source = self.source.replace(b"stop-before=legalizer", b"stop-after=ir-translator")
        self.compile.side_effect = [(dict(error="failed"), {}), (dict(dump="head.mir"), {"f": ["bb.0:"]})]
        with patch.object(gisel, "snapshot", return_value=("", dict(triple="aarch64", layout="e"))):
            data = self.review(source + b"define void @f() { ret void }\n")
        self.assertIn("duplicate", data["runs"][0]["validationError"])
        self.assertEqual(data["counts"], {"COMPILATION_FAILURE": 1})

    def test_p124_resource_limit_classification(self):
        self.args.command = "pass"
        self.compile.return_value = (dict(error="limit outputBytes", status="CAPTURE_LIMIT"), {})
        with patch("region_capture.compiler_identity", return_value={}):
            data = self.review(MIR.encode())
        self.assertEqual(data["counts"], {"CAPTURE_LIMIT": 1})
        self.assertEqual(data["summary"]["errors"], 0)

    def test_p125_tool_error_diagnostic(self):
        self.compile.return_value = (dict(error="timeout", status="TOOL_ERROR"), {})
        data = self.review(self.source)
        self.assertEqual(data["counts"], {"TOOL_ERROR": 1})
        self.assertIn("timeout", data["runs"][0]["reason"])


class CompilerDiagnostics(unittest.TestCase):
    def compile(self, event):
        with tempfile.TemporaryDirectory() as tmp, patch.object(gisel.subprocess, "run") as run:
            if isinstance(event, Exception):
                run.side_effect = event
            else:
                run.return_value = event
            return gisel.compile_side("llc", [], Path(tmp)/"input.ll", "legalizer", Path(tmp)/"dump.mir")[0]

    def test_p259_capture_unavailable(self):
        with tempfile.TemporaryDirectory() as tmp, patch("region_capture.run_llc", side_effect=FileNotFoundError("gone")):
            info, _ = gisel.compile_side("llc", [], Path(tmp)/"f", "legalizer", Path(tmp)/"out", forward=True)
        self.assertEqual(info["status"], "TOOL_ERROR")

    def test_p126_missing_compiler(self):
        info = self.compile(FileNotFoundError("no llc"))
        self.assertEqual(info["status"], "TOOL_ERROR")

    def test_p127_incomplete_dump_reference(self):
        info = self.compile(subprocess.TimeoutExpired("llc", 30))
        self.assertNotIn("dump", info)
        self.assertEqual(info["error"], "timeout")

    def test_p128_signal_diagnostic(self):
        info = self.compile(subprocess.CompletedProcess([], -9, b"", b""))
        self.assertEqual(info["status"], "TOOL_ERROR")
        self.assertIn("9", info["error"])

    def test_p129_empty_output(self):
        info = self.compile(subprocess.CompletedProcess([], 0, b"", b""))
        self.assertEqual(info["status"], "TOOL_ERROR")
        self.assertIn("empty", info["error"])

    def test_p130_non_utf8_compiler_output(self):
        info = self.compile(subprocess.CompletedProcess([], 0, b"\xff", b""))
        self.assertEqual(info["status"], "TOOL_ERROR")
        self.assertIn("sha256", info)


class YamlMapping(unittest.TestCase):
    def accepted(self, text):
        self.assertEqual(analyze(text)[0]["functions"], analyze(MIR)[0]["functions"])

    def blocked(self, text):
        row, = analyze(text)
        self.assertFalse(any("obligation" in f for f in row["functions"].values()))
        self.assertTrue(row.get("status") == "UNSUPPORTED" or
                        any(f.get("status") == "UNSUPPORTED" for f in row["functions"].values()))

    def test_p131_separated_mapping_colon(self):
        self.blocked(MIR.replace("body:", "isSSA : false\nbody:"))
        self.accepted(MIR.replace("name: identity\nbody:", "name : identity\nbody :"))

    def test_p132_quoted_key(self):
        self.blocked(MIR.replace("body:", "'failedISel': true\nbody:"))
        self.accepted(MIR.replace("body:", '"body":'))

    def test_p133_escape_in_property_name(self):
        self.blocked(MIR.replace("body:", '"\\x69sSSA": false\nbody:'))
        self.accepted(MIR.replace("body:", '"bo\\u0064y":'))

    def test_p134_yaml_booleans(self):
        for yes, no in (("True", "False"), ("Y", "N"), ("yes", "no"), ("ON", "OFF"), ("TRUE", "FALSE")):
            self.accepted(MIR.replace("body:", f"isSSA: {yes}\nselected: {no}\nbody:"))
            self.blocked(MIR.replace("body:", f"regBankSelected: {yes}\nbody:"))
        for invalid in ("0", "1", "t", "tRuE", "Null"):
            self.blocked(MIR.replace("body:", f"isSSA: {invalid}\nbody:"))

    def test_p135_quoted_property_value(self):
        self.accepted(MIR.replace("body:", "isSSA: 'true' # ok\nselected: \"false\"\nbody:"))
        self.blocked(MIR.replace("body:", "isSSA: 'false'\nbody:"))

    def test_p136_yaml_tag(self):
        self.accepted(MIR.replace("body: |", "isSSA: !!bool true\nbody: !!str |"))
        self.blocked(MIR.replace("body:", "!!str isSSA: false\nbody:"))

    def test_p137_next_line_name(self):
        self.accepted(MIR.replace("name: identity", "name: # note\n  identity", 1))

    def test_p138_mapping_indentation(self):
        cmd, body = MIR.split("---\n", 1)
        text = cmd + "---\n" + "".join("  " + s for s in body.splitlines(True)[:-1]) + "...\n"
        self.accepted(text)
        self.blocked(text.replace("  body:", "  isSSA: false\n  body:"))
        self.blocked(text.replace("  body: |", "  body: |3"))

    def test_p139_explicit_key(self):
        self.accepted(MIR.replace("name: identity", "? name\n: identity", 1))
        self.blocked(MIR.replace("body:", "? selected\n: true\nbody:"))

    def test_p140_escape_in_machine_name(self):
        self.accepted(MIR.replace("name: identity", 'name: "ident\\x69ty"', 1))
        self.blocked(MIR.replace("name: identity", 'name: "ident\\nity"', 1))

    def test_p141_anchor_on_scalar(self):
        self.accepted(MIR.replace("name: identity", "name: &fn identity", 1))
        self.blocked(MIR.replace("body:", "isSSA: *fn\nbody:"))

    def test_p142_next_line_property(self):
        self.accepted(MIR.replace("body:", "selected:\n  false\nbody:"))
        self.blocked(MIR.replace("body:", "selected:\n  true\nbody:"))

    def test_p143_normalized_duplicate_key(self):
        self.blocked(MIR.replace("body:", 'selected: false\n"selected": false\nbody:'))
        self.blocked(MIR.replace("body:", "'name': second\nbody:"))

    def test_p144_bom_mir_selection(self):
        self.accepted("\ufeff" + MIR)
        self.assertEqual(list(gisel.functions("\ufeff" + MIR.split("\n", 1)[1], "dump")), ["identity"])

    def test_p145_indented_after_end(self):
        self.blocked(MIR + "  name: ignored\n  body: |\n    bb.0:\n")

    def test_p146_dedented_key_after_body(self):
        self.blocked(MIR.replace("...", "'failedISel': true\n..."))
        self.accepted(MIR.replace("...", "'failedISel': false\n..."))


class MirSyntax(unittest.TestCase):
    source = (MIR.replace("body: |", "tracksRegLiveness: true\nbody: |")
              .replace("    %y:_(i32) = G_ADD %x, i32 0\n", "").replace("COPY %y", "COPY %x").replace("%x", "%0"))

    def same(self, before, after):
        text = self.source.replace(before, after)
        self.assertNotEqual(text, self.source)
        self.assertEqual(analyze(text)[0]["functions"]["identity"]["status"], "NO_GMIR_CHANGE")

    def reject(self, before, after):
        text = self.source.replace(before, after)
        self.assertEqual(analyze(text)[0]["functions"]["identity"]["status"], "UNSUPPORTED")

    def test_p147_definition_assignment(self):
        self.same("%0:_(i32) = COPY", "%0:_(i32)=COPY")
        self.reject("%0:_(i32) = COPY", "%0:_(i32)==COPY")

    def test_p148_physical_output(self):
        self.same("$w0 = COPY %0", "$w0=COPY %0")
        self.reject("$w0 = COPY %0", "$w0=COPY %7")

    def test_p149_spaced_definition_type(self):
        self.same("%0:_(i32)", "%0 : _ ( i32 )")

    def test_p150_spaced_use_type(self):
        self.same("COPY %0\n", "COPY %0 ( i32 )\n")
        self.reject("COPY %0\n", "COPY %0 ( i64 )\n")

    def test_p151_spaced_bank_marker(self):
        self.same("COPY %0\n", "COPY %0 : _\n")
        self.same("COPY %0\n", "COPY %0 : _ ( i32 )\n")

    def test_p152_trailing_mir_comment(self):
        for line in ("%0:_(i32) = COPY $w0", "  bb.0:", "    RET_ReallyLR implicit $w0"):
            self.same(line, line + "; note")
        self.reject("COPY %0\n", "COPY %0, implicit $w1 ; ignored\n")

    def test_p153_liveins_delimiter(self):
        self.same("    liveins:", "    liveins :")

    def test_p154_instruction_whitespace(self):
        self.same("    RET_ReallyLR implicit $w0", "    RET_ReallyLR\timplicit   $w0")
        self.same("%0:_(i32) = COPY $w0", "%0:_(i32) =   COPY   $w0")

    def test_p155_filecheck_horizontal_space(self):
        self.same("NEXT: $w0 = COPY", "NEXT: $w0   =   COPY")
        self.same("NEXT: RET_ReallyLR implicit", "NEXT: RET_ReallyLR\timplicit")

    def test_p156_capture_identifier(self):
        self.reject("[[COPY", "[[0COPY")

    def test_p157_capture_decimal_regex(self):
        for pattern in ("%[0-9][0-9]*", "%[0-9]{1,}", "%[[:digit:]]+", "%[[:digit:]][[:digit:]]*"):
            self.same("%[0-9]+", pattern)
        for unsafe in ("%[0-9]*", "%.*", "%[0-9]?", "%[A-Z]+"):
            self.reject("%[0-9]+", unsafe)

    def test_p158_global_capture(self):
        self.same("[[COPY", "[[$COPY")
        self.reject("[[COPY]]", "[[$COPY]]")

    def test_p159_duplicate_blank_check(self):
        gap = "    ; CHECK-NEXT: {{  $}}\n"
        self.reject(gap, gap * 2)

    def test_p160_blank_in_instruction_sequence(self):
        self.reject("    ; CHECK-NEXT: RET", "    ; CHECK-NEXT: {{  $}}\n    ; CHECK-NEXT: RET")

    def test_p161_label_scope(self):
        self.same("FileCheck %s", "FileCheck --enable-var-scope %s")


class TypedRegisters(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import json
        import lzma
        fixture = Path(__file__).resolve().parents[1]/"docs/pre-isel/captures.json.xz"
        with lzma.open(fixture) as stream:
            cls.files = json.load(stream)["sources"]

    def archived(self, filename, name, bank):
        path = "llvm/test/CodeGen/AMDGPU/GlobalISel/" + filename + ".mir"
        text = self.files[path]

        def get(text):
            return next(live_pr.analyze(dict(FILE, filename=path), text, None, {}))["functions"][name]

        row = get(text)
        control = get(text.replace(":" + bank + "(", ":_("))
        self.assertEqual(row["obligation"], control["obligation"])
        self.assertEqual(row["boundary"]["registerBank"], bank)
        self.assertEqual(row["status"], "SLICE_PENDING")
        self.assertNotIn("obligation", get(text.replace(":" + bank + "(", ":vcc(")))

    def test_p162_shift_amount_on_sgpr(self):
        self.archived("combine-shift-amount-zext", "lshr_zext_i16", "sgpr")

    def test_p163_lane_freeze_on_vgpr(self):
        self.archived("regbankselect-freeze", "test_freeze_s32_vgpr_to_vgpr", "vgpr")

    def test_p164_register_tuple(self):
        self.archived("regbankselect-implicit-def", "test_implicit_def_s64_sgpr_use", "sgpr")

    def test_p165_multi_result_vector(self):
        self.archived("regbankselect-insert-vector-elt", "insert_vector_elt_v4i32_s_s_s", "sgpr")

    def test_p166_minmax_typed_registers(self):
        for op in ("smin", "smax", "umin", "umax"):
            self.archived("regbankselect-" + op, op + "_s16_ss", "sgpr")

    def test_single_bank_guards(self):
        text = MirSyntax.source.replace("aarch64", "amdgpu9.00").replace("$w0", "$sgpr0")
        text = text.replace(":_(i32)", ":sgpr(i32)")
        for bad in (text.replace(":sgpr", ":vgpr", 1), text.replace("$sgpr0", "$exec"),
                    text.replace("$sgpr0", "$vgpr1"), text.replace("i32", "p0"),
                    text.replace("COPY $sgpr0", "G_INTRINSIC intrinsic(@llvm.foo)")):
            self.assertEqual(analyze(bad)[0]["functions"]["identity"]["status"], "UNSUPPORTED")

    def test_p167_virtual_register_alphabet(self):
        for name in ("%name-1", "%name$", "%symbol$2", "%with-hyphen"):
            text = MirSyntax.source.replace("%0", name)
            self.assertEqual(analyze(text)[0]["functions"]["identity"]["status"], "NO_GMIR_CHANGE")

    def test_p168_numeric_slot_spelling(self):
        text = MirSyntax.source.replace("%0:_", "%000:_")
        self.assertEqual(analyze(text)[0]["functions"]["identity"]["status"], "NO_GMIR_CHANGE")
        dup = text.replace("    $w0 = COPY %0", "    %0:_(i32) = COPY $w0\n    $w0 = COPY %0")
        self.assertEqual(analyze(dup)[0]["functions"]["identity"]["status"], "UNSUPPORTED")

    def test_p169_legacy_gpr_width(self):
        plain = MirSyntax.source.replace("i32", "s32")
        typed = plain.replace(":_(s32)", ":gpr(s32)")
        self.assertEqual(analyze(typed)[0]["functions"], analyze(plain)[0]["functions"])
        self.assertEqual(analyze(typed)[0]["functions"]["identity"]["status"], "NO_GMIR_CHANGE")

    def test_p170_aarch64_multi_definition(self):
        text = MIR.replace("    %y:_(i32) = G_ADD %x, i32 0",
                           "    %y:gpr(i32), %carry:gpr(i1) = G_UADDO %x, %x")
        lines = gisel.functions(text, "dump")["identity"]
        left, _ = live_pr.extract("identity", lines, "CHECK", arch="aarch64")
        self.assertIn("%y:_(i32), %carry:_(i1) = G_UADDO %x, %x", left)
        with self.assertRaises(ValueError):
            live_pr.extract("identity", lines, "CHECK", arch="riscv64")


class SiblingIR(unittest.TestCase):
    """GlobalISel RUNs outside the GlobalISel/ subdirectories."""
    control = CompilerRuns.control

    def test_p171_aarch64_elf_ldtls_generation(self):
        self.control("arm64-none-linux-gnu", "-aarch64-elf-ldtls-generation=1")

    def test_p172_aarch64_enable_ccmp(self):
        self.control("aarch64", "-aarch64-enable-ccmp")

    def test_p173_aarch64_stress_ccmp(self):
        self.control("aarch64", "-aarch64-stress-ccmp")

    def test_p174_aarch64_enable_collect_loh(self):
        self.control("aarch64-apple-darwin", "-aarch64-enable-collect-loh=false")

    def test_p175_aarch64_redzone(self):
        self.control("arm64-apple-ios", "-aarch64-redzone")

    def test_p176_amdgpu_codegenprepare_fdiv_expansion(self):
        self.control("amdgpu7.01", "-amdgpu-codegenprepare-fdiv-expansion=1")

    def test_p177_amdgpu_enable_object_linking(self):
        self.control("amdgpu12.50-amd-amdhsa", "-amdgpu-enable-object-linking")

    def test_p178_amdgpu_enable_uniform_intrinsic_combine(self):
        self.control("amdgpu12.00-amd-amdhsa", "-amdgpu-enable-uniform-intrinsic-combine=0")

    def test_p179_amdgpu_sdwa_peephole(self):
        self.control("amdgpu11.50", "-amdgpu-sdwa-peephole=0")

    def test_p180_arm64ec_generate_thunks(self):
        self.control("arm64ec-pc-windows-msvc", "-arm64ec-generate-thunks=false")

    def test_p181_asm_verbose(self):
        self.control("arm64-eabi", "-asm-verbose=false")

    @real_library_check
    def test_p182_disable_strictnode_mutation(self):
        self.control("aarch64", "-disable-strictnode-mutation")

    def test_p183_enable_ipra(self):
        self.control("amdgpu7.01-amd-amdhsa", "-enable-ipra=0")

    def test_p184_enable_post_misched(self):
        self.control("aarch64", "-enable-post-misched=false")

    def test_p185_misched_cluster(self):
        self.control("amdgpu9.0a", "-misched-cluster=0")

    def test_p186_tailcallopt(self):
        self.control("aarch64-none-linux-gnu", "-tailcallopt")

    def test_p187_trap_unreachable(self):
        self.control("x86_64-linux-gnu", "-trap-unreachable")

    def test_p188_arm64ec_build(self):
        CompilerRuns.route(self, "arm64ec-pc-windows-msvc", "AArch64")

    def test_p189_global_without_fast(self):
        self.control("x86_64", "-fast-isel=0")
        for flag in ("-fast-isel", "--fast-isel=true", "-fast-isel=1"):
            with self.assertRaises(ValueError):
                gisel.options(f"llc -global-isel {flag} %s")

    def test_p190_tls_offset(self):
        for bits in (12, 24, 32, 48):
            self.control("arm64-none-linux-gnu", f"-tls-size={bits}")
        with self.assertRaises(ValueError):
            gisel.options("llc -global-isel -tls-size=17 %s")

    def test_p191_register_pressure(self):
        self.control("amdgpu9.00-amd-amdhsa", "--stress-regalloc=10")
        for value in ("-1", "4294967296"):
            with self.assertRaises(ValueError):
                gisel.options(f"llc -global-isel -stress-regalloc={value} %s")

    def test_p192_ir_file_type(self):
        self.control("arm64-none-linux-gnu", "-filetype=obj")
        args = gisel.options("llc -mtriple aarch64-windows -filetype asm -o - -global-isel %s")
        self.assertIn("-filetype=asm", args)
        for value in ("null", "obj -filetype=asm"):
            with self.assertRaises(ValueError):
                gisel.options(f"llc -global-isel -filetype={value} %s")
        with self.assertRaises(ValueError):
            live_pr.pipeline("llc -passes=legalizer -filetype=obj %s | FileCheck %s")


class ModuleUsers(unittest.TestCase):
    bodies = ("define ptr @a() { ret ptr @g }\n"
              "define ptr @b() { ret ptr null } ; @g\n")

    def test_p193_global_initializer(self):
        old = "@g = internal constant [2 x i32]\n  [i32 1, i32 2], align 4\n" + self.bodies
        self.assertEqual(selected(old, old.replace("i32 2", "i32 3")), ["a"])
        self.assertEqual(selected(old, old.replace("align 4", "align 8")), ["a"])
        self.assertEqual(selected(old, old.replace("  [i32", " ; comment\n [i32")), [])

    def test_p194_alias_chain(self):
        old = ("@g = alias i32, ptr @alias\n@alias = alias i32, ptr @x\n"
               "@x = global i32 3\n@y = global i32 4\n" + self.bodies)
        self.assertEqual(selected(old, old.replace("ptr @x", "ptr @y")), ["a"])
        self.assertEqual(selected(old, old.replace("i32 3", "i32 7")), ["a"])
        self.assertEqual(selected(old, old.replace("i32 4", "i32 7")), [])

    def test_p195_cyclic_constants(self):
        old = "@g = global ptr @h\n@h = global ptr @g, align 8\n" + self.bodies
        self.assertEqual(selected(old, old.replace("align 8", "align 16")), ["a"])

    def test_p196_global_metadata(self):
        old = "@g = global i32 0, !type !0\n!0 = !{i64 0, !1}\n!1 = !{!\"foo\"}\n" + self.bodies
        self.assertEqual(selected(old, old.replace("foo", "bar")), ["a"])

    def test_p197_global_attributes(self):
        old = '@g = global i32 0 #0\nattributes #0 = { "foo" }\n' + self.bodies
        self.assertEqual(selected(old, old.replace("foo", "bar")), ["a"])
        self.assertEqual(selected(old, old.replace("#0", "#1")), [])

    def test_p198_comdat(self):
        old = "$c = comdat any\n" + self.bodies.replace("@a()", "@a() comdat($c)")
        self.assertIn("a", selected(old, old.replace("any", "largest")))

    def test_p199_module_assembly(self):
        old = 'module asm ".globl g"\n' + self.bodies
        self.assertEqual(selected(old, old.replace(".globl", ".weak")), ["a", "b"])
        self.assertFalse(selected(old, old + '; module asm "unused"\n'))

    def test_p200_named_module_metadata(self):
        old = '!nvvm.annotations = !{!0}\n!0 = !{ptr @a, !"kernel", i32 1}\n' + self.bodies
        self.assertIn("a", selected(old, old.replace("i32 1", "i32 0")))

    def test_p201_header_personality(self):
        old = ("define i32 @p(...) { ret i32 0 }\n"
               "define void @a() personality ptr @p { ret void }\n"
               "define void @b() { ret void }\n")
        self.assertEqual(selected(old, old.replace("i32 @p", "hidden i32 @p")), ["p", "a"])

    def test_p202_metadata_symbol_reference(self):
        old = ("@g = global i32 0\n!0 = !{ptr @g}\n"
               "define void @a() !associated !0 { ret void }\ndefine void @b() { ret void }\n")
        self.assertEqual(selected(old, old.replace("i32 0", "i32 1")), ["a"])

    def test_p203_global_attribute_errors(self):
        for suffix in ("@g = global i32 0\n", '@"g" = global i32 1\n', "@x = global i32 0 #2\n"):
            with self.assertRaises(ValueError):
                live_ir.module_index("@g = global i32 0\n" + suffix + self.bodies)

    def test_p204_declaration_metadata(self):
        old = "declare !type !0 void @ext()\n!0 = !{i64 1, !\"x\"}\n" + self.bodies
        self.assertEqual(selected(old, old.replace("i64 1", "i64 2")), ["a", "b"])

    def test_p205_llvm_used(self):
        old = ('@llvm.used = appending global [1 x ptr] [ptr @a], section "llvm.metadata"\n'
               + self.bodies)
        self.assertEqual(selected(old, old.replace("[ptr @a]", "[ptr @b]")), ["a", "b"])


class EmbeddedScale(unittest.TestCase):
    stub = "define void @f() vscale_range(1,16) { ret void }\n"

    def same(self, text, name="f", bound=16):
        self.assertEqual(live_pr.vscale_bound([text], name), bound)
        with self.assertRaises(ValueError):
            live_pr.vscale_bound([text], "absent")

    def test_p206_multiline(self):
        self.same(self.stub.replace("() ", "(\n)\n").replace("1,16", " 1 ,\t16 "))

    def test_p207_comments(self):
        self.same("; define void @f() vscale_range(1,2) { ret void }\n" +
                  self.stub.replace("void @", "void /* vscale_range(1,4) */ @"))

    def test_p208_quoted_name(self):
        self.same(self.stub.replace("@f", r'@"a\2Eb"'), "a.b")

    def test_p209_symbol_punctuation(self):
        self.same(self.stub.replace("@f", "@a-b.$1"), "a-b.$1")

    def test_p210_group_reference(self):
        module = self.stub.replace("vscale_range(1,16)", "#3") + "attributes #3 = { vscale_range(1,16) }\n"
        self.same(module)
        for bad in (module.replace("#3 =", "#2 ="), module + "attributes #3 = { nounwind }",
                    module.replace("() #3", "() vscale_range(1,2) #3")):
            with self.assertRaises(ValueError):
                live_pr.vscale_bound([bad], "f")

    def test_p211_attribute_order(self):
        self.same(self.stub.replace("() ", "() nounwind ").replace(" {", " noinline {"))

    def test_p212_string_attribute(self):
        self.same(self.stub.replace("() ", '() "note"="vscale_range(1,4)" '))

    def test_p213_target_header(self):
        self.same('target triple = "aarch64"\ntarget datalayout = "e"\n' + self.stub)

    def test_p214_source_filename(self):
        self.same('source_filename = "f; vscale_range(1,2)"\n' + self.stub)

    def test_p215_labelled_entry(self):
        self.same(self.stub.replace("{ ret void }", "{\nentry:\n  ret void\n}"))

    def test_p216_nonvoid_sibling(self):
        self.same("define i32 @other() vscale_range(1,2) { ret i32 0 }\n" + self.stub)

    def test_p217_single_argument_range(self):
        self.same(self.stub.replace("1,16", "1"), bound=1)
        with self.assertRaises(ValueError):
            live_pr.vscale_bound([self.stub.replace("1,16", "8")], "f")

    def test_p218_duplicate_sibling(self):
        with self.assertRaises(ValueError):
            live_pr.vscale_bound([self.stub + self.stub.replace("@f", "@g") * 2], "f")

    def test_p219_internal_linkage(self):
        self.same(self.stub.replace("define", "define internal"))


class LitPipelines(unittest.TestCase):
    def test_p220_explicit_stdin(self):
        self.assertEqual(gisel.options("llc -global-isel - < %s"), ["-global-isel"])
        self.assertEqual(gisel.options("llc -global-isel -mattr=+harden-sls-blr< %s"),
                         ["-global-isel", "-mattr=+harden-sls-blr"])
        for inputs in ("- %s", "- - <%s"):
            with self.assertRaises(ValueError):
                gisel.options("llc -global-isel " + inputs)

    def test_p221_explicit_ir(self):
        for language in ("-x ir", "--x=ir"):
            self.assertEqual(gisel.options(f"llc {language} -global-isel %s"), ["-global-isel"])
        for language in ("-x mir", "-x ir -x=ir"):
            with self.assertRaises(ValueError):
                gisel.options(f"llc {language} -global-isel %s")

    def test_p222_explicit_stdout(self):
        for out in ("--o -", "-o=-", "--o=-"):
            self.assertEqual(gisel.options(f"llc {out} -global-isel %s"), ["-global-isel"])
        for out in ("--o=other", "-o - --o=-"):
            with self.assertRaises(ValueError):
                gisel.options(f"llc {out} -global-isel %s")

    def test_p223_discarded_assembly(self):
        self.assertEqual(gisel.options("llc -global-isel %s -o - > /dev/null"), ["-global-isel"])
        for sink in ("> other", "> /dev/null > /dev/null"):
            with self.assertRaises(ValueError):
                gisel.options("llc -global-isel %s " + sink)

    def test_p224_physical_run_lines(self):
        for sep in ("\f", "\v", "\u2028", "\x85"):
            line = "llc -global-isel %s" + sep + "llc -global-isel %s"
            self.assertEqual(list(gisel.runs("; RUN: " + line)), [line])
            with self.assertRaises(ValueError):
                gisel.options(line)

    def wrapped(self, arch, pipeline, banked=False, flags=""):
        run = f"llc -mtriple={arch} -passes='{pipeline}' {flags} -o - %s | FileCheck %s"
        self.assertEqual(live_pr.pipeline(run)[3], banked)
        for bad in (run.replace(pipeline, pipeline + ",unknown"), run.replace(arch, "riscv64", 1)):
            with self.assertRaises(ValueError):
                live_pr.pipeline(bad)
        with self.assertRaises(ValueError):
            gisel.options(run, mir=True)

    def test_p225_profile_selection(self):
        self.wrapped("aarch64", "require<profile-summary>,function(machine-function(instruction-select))", True)

    def test_p226_libcall_combine(self):
        for level in ("", "O0-"):
            stage = f"aarch64-{level}prelegalizer-combiner"
            self.wrapped("aarch64", f"require<libcall-lowering-info>,function(machine-function({stage}))")

    def test_p227_live_intervals(self):
        self.wrapped("amdgpu9.00", "require<live-intervals>,two-address-instruction", flags="-verify-each")

    def test_p228_legacy_pass_sequence(self):
        cmd = ("llc -mtriple=amdgpu9.00 -run-pass=liveintervals -run-pass=two-address-instruction "
               "-o - %s | FileCheck %s")
        self.assertEqual(live_pr.pipeline(cmd), live_pr.pipeline(cmd.replace(" -run-pass=two", ",two")))
        for bad in (cmd.replace("liveintervals", "legalizer"), cmd.replace("amdgpu9.00", "aarch64")):
            with self.assertRaises(ValueError):
                live_pr.pipeline(bad)

    def test_p229_mips_word_feature(self):
        cmd = "llc -mtriple=mipsel-linux-gnu -run-pass=instruction-select -mattr=+mips32r2 %s | FileCheck %s"
        self.assertEqual(live_pr.pipeline(cmd), live_pr.pipeline(cmd.replace("-mattr=+", "-mcpu=")))
        for bad in ("+mips32r6", "+mips32r2,+micromips", "+mips32r2 -mcpu=mips32r6"):
            with self.assertRaises(ValueError):
                live_pr.pipeline(cmd.replace("+mips32r2", bad))

    def test_p230_machine_sink(self):
        self.wrapped("amdgpu10.31", "function(machine-function(machine-sink))")
        self.wrapped("x86_64", "mir-debugify,function(machine-function(machine-sink)),mir-strip-debug")

    def test_p231_profile_placement(self):
        self.wrapped("aarch64", "require<profile-summary>,function(machine-function(block-placement))")
        self.wrapped("amdgpu11.00", "require<profile-summary>,function(machine-function(block-placement<tail-merge>))")

    def test_p232_phi_elimination(self):
        for suffix in ("", ",two-address-instruction"):
            self.wrapped("amdgpu9.00", "require<live-intervals>,phi-node-elimination" + suffix)

    def test_p233_wwm_copies(self):
        self.wrapped("amdgpu9.00", "require<live-intervals>,require<virtregmap>,si-lower-wwm-copies")

    def test_p234_lower_control_flow(self):
        self.wrapped("amdgpu9.00", "require<live-intervals>,si-lower-control-flow")

    def test_p235_x86_fixup(self):
        for op in ("bw-insts", "leas"):
            self.wrapped("x86_64", f"require<profile-summary>,function(machine-function(x86-fixup-{op}))")


class FlagTypes(unittest.TestCase):
    """Malformed CodeGen RUNs cannot serve as a source of FileCheck obligations."""
    def check(self, key, good, bad):
        cmd = "llc -global-isel %s -" + key
        gisel.options(cmd + ("=" + good if good else ""))
        with self.assertRaises(ValueError):
            gisel.options(cmd + "=" + bad)
        if key in ("global-isel-abort", "frame-pointer", "denormal-fp-math", "aarch64-neon-syntax",
                   "aarch64-min-jump-table-entries", "amdgpu-lower-module-lds-strategy",
                   "mtriple", "mcpu", "target-abi", "mattr"):
            self.assertEqual(gisel.options(cmd + " " + good), gisel.options(cmd + "=" + good))
            with self.assertRaises(ValueError):
                gisel.options(cmd + " " + bad)

    def test_p236_abort_mode(self):
        self.check("global-isel-abort", "2", "3")

    def test_p237_machine_verifier(self):
        self.check("verify-machineinstrs", "true", "unknown")

    def test_p238_frame_pointer(self):
        self.check("frame-pointer", "non-leaf", "pseudo")

    def test_p239_denormal_mode(self):
        self.check("denormal-fp-math", "preserve-sign", "ieee,ieee")
        self.check("denormal-fp-math-f32", "dynamic", "invalid")

    def test_p240_outliner(self):
        self.check("enable-machine-outliner", "never", "sometimes")

    def test_p241_lds_lowering(self):
        self.check("amdgpu-lower-module-lds-strategy", "hybrid", "invalid")

    def test_p242_neon_syntax(self):
        self.check("aarch64-neon-syntax", "apple", "unknown")

    def test_p243_jump_table_size(self):
        self.check("aarch64-min-jump-table-entries", "4", "4294967296")

    def test_p244_memcpy_unroll(self):
        self.check("amdgpu-memcpy-loop-unroll", "16", "4294967296")

    def test_p245_memory_expansion(self):
        self.check("mem-intrinsic-expand-size", "4294967296", "9223372036854775808")

    def test_p246_optimization_level(self):
        self.check("O2", "", "1")

    def test_p247_triple_token(self):
        self.check("mtriple", "amdgpu9.0a-amd-amdhsa", "-verify-machineinstrs")

    def test_p248_cpu_query(self):
        self.check("mcpu", "gfx1100", "help")

    def test_p249_abi_token(self):
        self.check("target-abi", "lp64d", "-verify-machineinstrs")

    def test_p250_feature_list(self):
        self.check("mattr", "+neon,-sve", "++neon")
        self.check("mattr", "+real-true16,", "help")

    def test_p251_simplified_snapshot(self):
        self.check("simplify-mir", "true", "unknown")

    def test_p252_scheduler(self):
        self.check("enable-misched", "false", "other")

    def test_p253_translator_cse(self):
        self.check("enable-cse-in-ir-translator", "1", "2")

    def test_p254_interleaving(self):
        self.check("lower-interleaved-accesses", "0", "99")

    def test_p255_amd_integer_division(self):
        self.check("amdgpu-codegenprepare-idiv-expansion", "1", "2")


class RunFailures(unittest.TestCase):
    setUp = LocalReview.setUp
    review = LocalReview.review
    source = LocalReview.source

    def test_p256_local_suffix(self):
        self.args.sources = [str(self.root/"wrong.txt")]
        report = self.review(self.source)
        self.assertEqual(report["counts"], {"INVALID_INPUT": 1, "NO_COMPARABLE_GMIR": 1})
        self.assertEqual(self.compile.call_count, 2)

    def test_p257_target_discovery_failure(self):
        bad = b"# RUN: llc -global-isel %s\n--- |\nbroken\n...\n"
        report = self.review(bad, self.source)
        self.assertEqual(report["counts"], {"UNSUPPORTED": 1, "NO_COMPARABLE_GMIR": 1})

    def test_p258_launch_failure(self):
        self.args.command = "pass"
        self.compile.side_effect = [subprocess.SubprocessError("failed to set limits"),
                                    *[self.compile.return_value] * 3]
        with patch("region_capture.compiler_identity", return_value={}):
            report = self.review(MIR.encode(), MIR.encode())
        self.assertEqual(report["counts"], {"TOOL_ERROR": 1, "NO_COMPARABLE_GMIR": 1})

    def test_p260_pair_wall_clock(self):
        from region_capture import CaptureLimit
        self.args.command = "pass"
        self.compile.return_value = (dict(triple="aarch64", layout="e"), {"f": True})
        with patch("region_capture.compiler_identity", return_value={}), \
                patch.object(gisel, "forward_run", side_effect=CaptureLimit("wallSeconds")):
            report = self.review(MIR.encode())
        self.assertEqual(report["counts"], {"TOOL_ERROR": 1})

    def test_p261_pair_process_failure(self):
        self.args.command = "pass"
        self.compile.return_value = (dict(triple="aarch64", layout="e"), {"f": True})
        with patch("region_capture.compiler_identity", return_value={}), \
                patch.object(gisel, "forward_run", side_effect=subprocess.SubprocessError("spawn")):
            report = self.review(MIR.encode())
        self.assertEqual(report["counts"], {"TOOL_ERROR": 1})

    def test_p262_multiple_failed_pairs(self):
        from types import SimpleNamespace
        batch = SimpleNamespace(directory=self.root, compiler={})
        (self.root/"dump").write_text(MIR)
        run = dict(functions={}, base=dict(dump="dump"), head=dict(dump="dump"))
        sides = dict.fromkeys(("base", "head"), dict(a=True, b=True))

        def emit(argv, sink, log, **kwargs):
            sink.write_text("")
            log.write_text("")
            return 0

        with patch("region_capture.run_llc", side_effect=emit):
            gisel.forward_run(batch, run, sides, ["-run-pass=legalizer"], self.root/"test.mir",
                              self.root/"output", "llc", "test", True)
        self.assertNotIn("status", run)
        self.assertEqual({n: f["status"] for n, f in run["functions"].items()},
                         dict(a="PAIR_UNVERIFIED", b="PAIR_UNVERIFIED"))

    def test_p263_negative_mir_run(self):
        for wrapper in ("not llc", "not --crash llc"):
            bad, good = analyze(MIR.splitlines()[0].replace("llc", wrapper) + "\n" + MIR)
            self.assertEqual(bad["status"], "SKIPPED")
            self.assertIn("obligation", good["functions"]["identity"])

    def test_p264_scoped_non_attempts(self):
        for prefix in ("CFG_", "SLICE_"):
            rows = [dict(status=prefix + x) for x in ("NO_GMIR_CHANGE", "SKIPPED", "NO_COMPARABLE_GMIR")]
            summary = gisel.summary(rows, "selection")
            self.assertEqual((summary["skipped"], summary["attempted"]), (3, 0))

    def test_p265_scoped_failure(self):
        for prefix in ("CFG_", "SLICE_"):
            summary = gisel.summary([dict(status=prefix + "COMPILATION_FAILURE")], "selection")
            self.assertEqual(summary["errors"], 1)


class PrimaryDump(unittest.TestCase):
    target = dict(triple="aarch64", layout="e")
    body = ["bb.0:", "%v:_(i32) = G_CONSTANT i32 1", "$w0 = COPY %v(i32)", "RET_ReallyLR implicit $w0"]
    ok = target, {"f": body}

    def compare(self, *results):
        run = dict(target="AArch64")
        binaries = dict(main=dict(path="main"), patchedTree=dict(path="patched"))
        with patch.object(gisel, "compile_side", side_effect=results):
            live_ir.compare(run, Path("input.ll"), [], "after-legalizer", {"f": ""}, binaries,
                            dict(pr=2, runs=[]))
        return run

    def test_p266_unreadable_base(self):
        data = self.compare(ValueError("invalid main MIR"), self.ok, self.ok)
        self.assertEqual(data["status"], "UNSUPPORTED")
        self.assertEqual(data["functions"]["f"]["reference"]["status"], "NO_GMIR_CHANGE")

    def test_p267_primary_subprocess(self):
        data = self.compare(subprocess.SubprocessError("could not launch"), self.ok, self.ok)
        self.assertEqual(data["status"], "TOOL_ERROR")
        self.assertEqual(data["functions"]["f"]["reference"]["status"], "NO_GMIR_CHANGE")

    def test_p268_simultaneous_failures(self):
        data = self.compare((dict(error="timeout", status="TOOL_ERROR"), {}), ValueError("bad patched MIR"))
        self.assertEqual(data["status"], "TOOL_ERROR")
        self.assertIn("bad patched MIR", data["patchedTree"]["error"])
        self.assertNotIn("functions", data)

    def test_p269_patched_diagnostic(self):
        data = self.compare(self.ok, (dict(error="unable to legalize G_INTRINSIC"), {}))
        self.assertEqual(data["status"], "UNSUPPORTED")
        self.assertIn("G_INTRINSIC", data["reason"])


class PatchInputs(unittest.TestCase):
    setUp = Application.setUp
    git = Application.git
    commit = Application.commit
    apply = Application.apply

    def test_p270_color(self):
        self.git("config", "color.diff", "always")
        report, rows = self.apply()
        self.assertEqual(report["patchedTree"], self.git("rev-parse", "HEAD^{tree}"))
        self.assertEqual(rows[0]["additions"], 1)

    def test_p271_context(self):
        self.base = self.commit("a\nb\nc\n")
        self.head = self.commit("a\nnew\nc\n")
        self.enterContext(patch.object(gisel, "github", return_value=dict(merge_base_commit=dict(sha=self.base))))
        self.git("config", "diff.context", "0")
        report, rows = self.apply()
        self.assertEqual(report["patchedTree"], self.git("rev-parse", "HEAD^{tree}"))
        self.assertIn(" a\n", rows[0]["patch"])

    def test_p272_blank_context(self):
        self.base = self.commit("a\n\nb\n")
        self.head = self.commit("a\n\nchange\n")
        self.enterContext(patch.object(gisel, "github", return_value=dict(merge_base_commit=dict(sha=self.base))))
        self.git("config", "diff.suppressBlankEmpty", "true")
        _, rows = self.apply()
        self.assertEqual(live_pr.file_changes(rows[0], "a\n\nchange\n")[0], {3})

    def test_p273_loose_application(self):
        base = self.commit("a b\nx\ny\n")
        head = self.commit("a b\nchange\ny\n")
        main = self.commit("a  b\nx\ny\n")
        self.git("config", "apply.ignoreWhitespace", "change")
        report = dict(pr=1, main=main, head=head, base=base)
        with patch.object(gisel, "github", return_value=dict(merge_base_commit=dict(sha=base))):
            live_pr.apply_patch(report, [dict(filename="t", status="modified")], self.root)
        self.assertEqual(report.get("status"), "PATCH_CONFLICT")

    def test_p274_empty_diff(self):
        report = dict(pr=1, main=self.head, head=self.base, base=self.base)
        self.assertEqual(live_pr.apply_patch(report, [], self.root), [])
        self.assertEqual(report["patchedTree"], self.git("rev-parse", "HEAD^{tree}"))

    def test_p275_already_renamed(self):
        old, new = FILE["filename"], FILE["filename"].replace("identity", "renamed")
        (self.root/old).parent.mkdir(parents=True)
        (self.root/old).write_text(MIR)
        self.git("add", old)
        self.git("commit", "-qm", "original")
        base = self.git("rev-parse", "HEAD")
        self.git("mv", old, new)
        self.git("commit", "-qm", "renamed")
        head = self.git("rev-parse", "HEAD")
        report = dict(pr=1, main=head, head=head, base=base)
        item = dict(filename=new, previous_filename=old, status="renamed")
        with patch.object(gisel, "github", return_value=dict(merge_base_commit=dict(sha=base))):
            changes = live_pr.apply_patch(report, [item], self.root)
        self.assertEqual(report.get("patchStatus"), "TESTS_ALREADY_PRESENT")
        self.assertEqual({r["filename"]: r["status"] for r in changes}, {old: "removed", new: "added"})


class PatchCoordinates(unittest.TestCase):
    def test_p276_carriage_return(self):
        item = dict(patch="@@ -1 +1 @@\n-first\rold\n+first\rnew", additions=1, deletions=1)
        added, lines, previous = live_pr.file_changes(item, "first\rnew\n")
        self.assertEqual((added, lines), ({1, 2}, ["first", "new"]))
        self.assertEqual(previous, [(None, "first"), (None, "old")])

    def test_p277_mixed_surviving_coordinates(self):
        item = dict(patch="@@ -2,2 +2,2 @@\n-old\n+new\n a\rb\r", additions=1, deletions=1)
        added, _, previous = live_pr.file_changes(item, "i\rj\nnew\na\rb\r\n")
        self.assertEqual(added, {3})
        self.assertEqual(previous, [(1, "i"), (2, "j"), (None, "old"), (4, "a"), (5, "b")])

    def test_p278_missing_hunks(self):
        with self.assertRaises(ValueError):
            live_pr.file_changes(dict(patch="\\ No newline at end of file", additions=0), "x")

    def test_p279_empty_range(self):
        with self.assertRaises(ValueError):
            live_pr.file_changes(dict(patch="@@ -0,0 +0,0 @@", additions=0), "x")

    def test_p280_unchanged_hunk(self):
        with self.assertRaises(ValueError):
            live_pr.file_changes(dict(patch="@@ -1 +1 @@\n a\n@@ -2 +2 @@\n-b\n+c", additions=1), "a\nc\n")

    def test_p281_duplicate_marker(self):
        marker = "\n\\ No newline at end of file"
        with self.assertRaises(ValueError):
            live_pr.file_changes(dict(patch="@@ -1 +1 @@\n-a\n+b" + marker*2, additions=1), "b")


class FileCheckSyntax(unittest.TestCase):
    def invalid(self, directive):
        insertion = "    ; " + directive + " extra\n"
        new = MIR.replace("    ; CHECK: liveins", insertion + "    ; CHECK: liveins")
        for old in (None, MIR):
            row, = analyze(new, old)
            self.assertEqual(row["functions"]["identity"]["status"], "UNSUPPORTED")
            self.assertNotIn("obligation", row["functions"]["identity"])
        self.assertIn("obligation", analyze(MIR, new)[0]["functions"]["identity"])
        inactive = new.replace(insertion, "    ; COM: " + directive + " extra\n")
        self.assertEqual(analyze(inactive)[0]["functions"], analyze(MIR)[0]["functions"])

    def test_p282_misspelled_directives(self):
        for suffix in ("_NEXT:", "_NOT:", "_COUNT-1:", "_LABEL{LITERAL}:"):
            self.invalid("CHECK" + suffix)

    def test_p283_combined_not(self):
        for kind in ("DAG", "NEXT", "SAME", "EMPTY"):
            self.invalid(f"CHECK-NOT-{kind}:")
            self.invalid(f"CHECK-{kind}-NOT:")

    def test_p284_non_numeric_count(self):
        for suffix in ("COUNT-x:", "COUNT-3z:", "COUNT-"):
            self.invalid("CHECK-" + suffix)

    def test_p285_prefix_character_set(self):
        with self.assertRaises(ValueError):
            live_pr.filecheck_prefixes("llc %s | FileCheck %s --check-prefix=CHÉCK")

    def test_p286_single_count(self):
        expected = analyze(MIR)[0]["functions"]
        self.assertEqual(analyze(MIR.replace("CHECK: liveins", "CHECK-COUNT-1: liveins"))[0]["functions"],
                         expected)
        for count in ("2", "0", "2147483648"):
            self.invalid(f"CHECK-COUNT-{count}:")

    def options(self, flag):
        def add(arg):
            return analyze(MIR.replace("FileCheck %s", "FileCheck %s " + arg))[0]
        self.assertEqual(add(flag)["functions"], analyze(MIR)[0]["functions"])
        self.assertEqual(add(flag + " " + flag)["status"], "UNSUPPORTED")
        self.assertEqual(add(flag.split("=")[0] + "=bogus")["status"], "UNSUPPORTED")

    def test_p287_explicit_scope_toggle(self):
        for flag in ("--enable-var-scope=true", "-enable-var-scope=false"):
            self.options(flag)

    def test_p288_explicit_unused_toggle(self):
        head = MIR.replace("FileCheck %s", "FileCheck %s --check-prefixes=CHECK,OTHER --allow-unused-prefixes=")
        self.assertEqual(analyze(head)[0].get("status"), "UNSUPPORTED")
        self.assertEqual(analyze(head.replace("prefixes=\n", "prefixes=true\n"))[0]["functions"],
                         analyze(MIR)[0]["functions"])
        self.assertIn("unused", analyze(head.replace("prefixes=\n", "prefixes=false\n"))[0]["reason"])

    def test_p289_allow_empty_keeps_labels_required(self):
        self.options("--allow-empty")
        row, = analyze(MIR.replace("FileCheck %s", "FileCheck %s --allow-empty").replace("CHECK-LABEL", "OFF"))
        self.assertEqual(row["functions"]["identity"]["status"], "UNSUPPORTED")

    def test_p290_diagnostic_output(self):
        for mode in ("always", "fail", "never"):
            self.options("--dump-input=" + mode)

    def test_p291_no_partial_prefix_fallback(self):
        find = live_pr.check_directive(["CHECK", "CHECK-N"])
        self.assertIsNone(find("; CHECK-NEXT: not a directive for the longest prefix"))
        self.assertEqual(find("; CHECK-NEXT: ignored CHECK-N: active")["prefix"], "CHECK-N")

    def test_p292_capture_suffix_alias(self):
        lines = ["; CHECK-LABEL: name: f", "; CHECK: [[R:%[0-9]+]]:_(i32) = COPY $w0",
                 "; CHECK-NEXT: [[R0:%[0-9]+]]:_(i32) = COPY $w1",
                 "; CHECK-NEXT: $w0 = COPY [[R]]0(i32)"]
        with self.assertRaises(ValueError):
            live_pr.expected(lines, "CHECK", "f")


class AuxiliaryCoverage(unittest.TestCase):
    target = dict(triple="aarch64-unknown-linux-gnu", layout="e")
    common = ["bb.0:", "%p:_(p0) = COPY $x0", "%a:_(<2 x i32>) = COPY $d2", "%b:_(<2 x i32>) = COPY $d3"]
    suffix = ", %p(p0) :: (store (<4 x i32>))"
    store = common + ["%c:_(<4 x i32>) = G_SHUFFLE_VECTOR %a(<2 x i32>), %b, shufflemask(0, 2, 1, 3)",
                      "G_STORE %c(<4 x i32>)" + suffix, "RET_ReallyLR"]
    neon = common + ["G_INTRINSIC_W_SIDE_EFFECTS intrinsic(@llvm.aarch64.neon.st2), "
                     "%a(<2 x i32>), %b(<2 x i32>)" + suffix, "RET_ReallyLR"]

    def compare(self, cut, flags, *snapshots):
        run = dict(target="AArch64")
        binaries = dict(main=dict(path="main"), patchedTree=dict(path="patched"))
        dumps = [(self.target, {"f": body} if body else {}) for body in snapshots]
        with patch.object(gisel, "compile_side", side_effect=dumps) as compile_side:
            live_ir.compare(run, Path("a.ll"), flags, cut, {"f": ""}, binaries, dict(pr=1, runs=[]))
        calls = [call.args for call in compile_side.call_args_list]
        self.assertEqual([c[1] for c in calls[:2]], [flags, flags])
        for call in calls[2:]:
            self.assertEqual(call[1], ["-global-isel", "-O2"])
        return run["functions"]["f"], [(c[0], c[3]) for c in calls[2:]]

    def test_p293_explicit_after_legalizer(self):
        body = PrimaryDump.body
        before = [s.replace("i32 1", "i32 2") for s in body]
        flags = ["-global-isel", "-stop-after=legalizer", "-O2"]
        row, calls = self.compare("after-legalizer", flags, None, body, before)
        self.assertEqual(calls, [("patched", "legalizer")])
        self.assertIn("obligation", row["reference"])

    def test_p294_explicit_store_boundary(self):
        flags = ["-global-isel", "-O2", "-stop-before=legalizer"]
        row, calls = self.compare("legalizer", flags, self.neon, self.neon, self.store, self.store)
        self.assertEqual(calls, [("main", "ir-translator"), ("patched", "ir-translator")])
        self.assertEqual(row["mainStore"]["obligation"], row["patchedTreeStore"]["obligation"])

    def test_p295_unavailable_store_endpoint(self):
        row, calls = self.compare("legalizer", ["-global-isel", "-O2"], None, self.neon, self.store)
        self.assertEqual(calls, [("patched", "ir-translator")])
        self.assertEqual(row["mainStore"]["status"], "NO_COMPARABLE_GMIR")
        self.assertIn("obligation", row["patchedTreeStore"])


class BuildSelection(unittest.TestCase):
    def test_p296_translator_header(self):
        path = "llvm/include/llvm/CodeGen/GlobalISel/IRTranslator.h"
        hints = gisel.pass_hints([path, "llvm/lib/CodeGen/GlobalISel/Combiner.cpp"])
        self.assertEqual(gisel.cuts([], "", hints), ["ir-translator", "legalizer", "reg-bank-select"])
        self.assertFalse(gisel.pass_hints(["llvm/test/CodeGen/GlobalISel/IRTranslator.mir"]))

    def test_p297_legalize_mutations(self):
        hints = gisel.pass_hints(["llvm/lib/CodeGen/GlobalISel/LegalizeMutations.cpp"])
        self.assertEqual(gisel.cuts([], "", hints), ["legalizer", "after-legalizer"])
        self.assertEqual(gisel.cuts(["-stop-before=legalizer"], "", hints), ["legalizer"])

    def test_p298_artifact_combiner(self):
        hints = gisel.pass_hints(["llvm/include/llvm/CodeGen/GlobalISel/LegalizationArtifactCombiner.h"])
        self.assertEqual(gisel.cuts([], "", hints), ["legalizer", "after-legalizer"])

    def test_p299_arm64e(self):
        CompilerRuns.route(self, "arm64e-apple-darwin", "AArch64")

    def test_p300_apple_ilp32(self):
        CompilerRuns.route(self, "arm64_32-apple-watchos", "AArch64")
        with self.assertRaises(ValueError):
            live_pr.pipeline("llc -mtriple=arm64_32 -run-pass=instruction-select %s | FileCheck %s")
