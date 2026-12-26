"""Local regression tests for PR input selection and compiler evidence."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_pr_infra import FILE, MIR, PR, gisel, live_ir, live_pr, test_live_pr
import live_checks
from tests import test_pr_infra


class ExplicitCuts(unittest.TestCase):
    def boundary(self, arch, stage, legalized):
        for stop in ("before", "after"):
            flag = f"-stop-{stop}={stage}"
            run = f"llc -global-isel -mtriple={arch} {flag} %s"
            flags = gisel.options(run)
            cut, = gisel.cuts(flags, "", ["ir-translator"])
            self.assertEqual(cut, stage if stop == "before" else "after-" + stage)
            self.assertIn(flag, flags)
            for state in (True, False):
                doc = MIR.replace("body:", "failedISel: false\nselected: false\nregBankSelected: false\n"
                                  f"legalized: {str(state).lower()}\nbody:")
                self.assertEqual(bool(gisel.functions(doc, cut)["identity"]), state == legalized)
                self.assertIsNone(gisel.functions(doc.replace("selected: false", "selected: true"), cut)["identity"])
            for bad in (run.replace(stage, stage + "-bogus"), run + " -stop-after=legalizer"):
                with self.assertRaises(ValueError):
                    gisel.options(bad)

    def test_p1031_localizer(self):
        self.boundary("aarch64", "localizer", False)

    def test_p1032_aarch64_prelegalizer_combiner(self):
        self.boundary("aarch64", "aarch64-prelegalizer-combiner", False)

    def test_p1033_aarch64_O0_prelegalizer_combiner(self):
        self.boundary("aarch64", "aarch64-O0-prelegalizer-combiner", False)

    def test_p1034_riscv_prelegalizer_combiner(self):
        self.boundary("riscv64", "riscv-prelegalizer-combiner", False)

    def test_p1035_riscv_O0_prelegalizer_combiner(self):
        self.boundary("riscv64", "riscv-O0-prelegalizer-combiner", False)

    def test_p1036_amdgpu_prelegalizer_combiner(self):
        self.boundary("amdgcn", "amdgpu-prelegalizer-combiner", False)

    def test_p1037_x86_prelegalizer_combiner(self):
        self.boundary("x86_64", "x86-prelegalizer-combiner", False)

    def test_p1038_mips_prelegalizer_combiner(self):
        self.boundary("mipsel", "mips-prelegalizer-combiner", False)

    def test_p1039_aarch64_postlegalizer_combiner(self):
        self.boundary("aarch64", "aarch64-postlegalizer-combiner", True)

    def test_p1040_aarch64_postlegalizer_lowering(self):
        self.boundary("aarch64", "aarch64-postlegalizer-lowering", True)

    def test_p1041_amdgpu_postlegalizer_combiner(self):
        self.boundary("amdgcn", "amdgpu-postlegalizer-combiner", True)

    def test_p1042_amdgpu_global_isel_divergence_lowering(self):
        self.boundary("amdgcn", "amdgpu-global-isel-divergence-lowering", True)

    def test_p1043_riscv_postlegalizer_combiner(self):
        self.boundary("riscv64", "riscv-postlegalizer-combiner", True)

    def test_p1044_X86_postlegalizer_combiner(self):
        self.boundary("x86_64", "X86-postlegalizer-combiner", True)

    def test_p1045_mips_postlegalizer_combiner(self):
        self.boundary("mipsel", "mips-postlegalizer-combiner", True)


class TargetRoutes(unittest.TestCase):
    def routes(self, backend, names):
        for name in names.split():
            test_pr_infra.CompilerRuns.route(self, name + "-unknown-unknown", backend)
        bad = names.split()[0] + "typo"
        report = dict(runs=[], passHints=[])
        text = f"; RUN: llc -global-isel -mtriple={bad} %s\ndefine void @f() {{ ret void }}\n"
        with patch.object(live_ir, "builds") as build:
            live_ir.analyze(report, "f.ll", Path("f.ll"), text, None)
            build.assert_not_called()
            self.assertEqual(report["runs"][0]["status"], "UNSUPPORTED")

    def test_p1046_big_arm(self):
        self.routes("AArch64", "aarch64_be arm64eb")

    def test_p1047_aarch64_32(self):
        self.routes("AArch64", "aarch64_32")

    def test_p1048_arm_lfi(self):
        self.routes("AArch64", "aarch64_lfi")

    def test_p1049_amd64(self):
        self.routes("X86", "amd64")

    def test_p1050_haswell(self):
        self.routes("X86", "x86_64h")

    def test_p1051_x86_lfi(self):
        self.routes("X86", "x86_64_lfi")

    def test_p1052_later_x86(self):
        self.routes("X86", "i786 i886 i986")

    def test_p1053_mips_explicit_endian(self):
        self.routes("Mips", "mipseb mips64eb")

    def test_p1054_allegrex(self):
        self.routes("Mips", "mipsallegrex mipsallegrexel")

    def test_p1055_mips32r6(self):
        self.routes("Mips", "mipsisa32r6 mipsisa32r6el mipsr6 mipsr6el")

    def test_p1056_mips64r6(self):
        self.routes("Mips", "mipsisa64r6 mipsisa64r6el mips64r6 mips64r6el")

    def test_p1057_mips_n32(self):
        self.routes("Mips", "mipsn32 mipsn32el")

    def test_p1058_mips_n32r6(self):
        self.routes("Mips", "mipsn32r6 mipsn32r6el")


class PassDiscovery(unittest.TestCase):
    def hints(self, path, *expected):
        hints = gisel.pass_hints(["llvm/" + path])
        self.assertEqual(gisel.cuts(["-mtriple=amdgcn"], "", hints), list(expected))
        self.assertEqual(gisel.cuts(["-stop-before=legalizer"], "", hints), ["legalizer"])

    def test_p1059_call_lowering(self):
        for path in ("lib/Target/AArch64/GISel/AArch64CallLowering.cpp", "include/llvm/CodeGen/GlobalISel/CallLowering.h"):
            self.hints(path, "ir-translator", "legalizer", "amdgpu-reg-bank-select")

    def test_p1060_inline_asm(self):
        self.hints("lib/CodeGen/GlobalISel/InlineAsmLowering.cpp", "ir-translator", "legalizer", "amdgpu-reg-bank-select")

    def test_p1061_legality_predicates(self):
        self.hints("lib/CodeGen/GlobalISel/LegalityPredicates.cpp", "legalizer", "after-legalizer")

    def with_translator(self, path, *stages):
        hints = gisel.pass_hints(["llvm/lib/CodeGen/GlobalISel/IRTranslator.cpp", "llvm/" + path])
        self.assertEqual(gisel.cuts(["-mtriple=riscv64"], "", hints), ["ir-translator", *stages])

    def test_p1062_shared_combines(self):
        self.with_translator("include/llvm/Target/GlobalISel/Combine.td", "legalizer", "reg-bank-select")

    def test_p1063_target_combines(self):
        self.with_translator("lib/Target/AMDGPU/AMDGPUCombine.td", "legalizer", "reg-bank-select")

    def test_p1064_localizer(self):
        self.with_translator("lib/CodeGen/GlobalISel/Localizer.cpp", "legalizer")

    def test_p1065_load_store_opt(self):
        self.with_translator("include/llvm/CodeGen/GlobalISel/LoadStoreOpt.h", "legalizer", "reg-bank-select")

    def test_p1066_cse_builder(self):
        self.hints("lib/CodeGen/GlobalISel/CSEMIRBuilder.cpp",
                   "ir-translator", "legalizer", "after-legalizer", "amdgpu-reg-bank-select")

    def test_p1067_machine_builder(self):
        self.hints("include/llvm/CodeGen/GlobalISel/MachineIRBuilder.h",
                   "ir-translator", "legalizer", "after-legalizer", "amdgpu-reg-bank-select")

    def test_p1068_globalisel_utilities(self):
        self.with_translator("lib/CodeGen/GlobalISel/Utils.cpp", "legalizer", "after-legalizer", "reg-bank-select")

    def test_p1069_generated_combines(self):
        self.with_translator("utils/TableGen/GlobalISelCombinerEmitter.cpp", "legalizer", "reg-bank-select")

    def test_p1070_late_memory_legalizer(self):
        self.with_translator("lib/Target/AMDGPU/SIMemoryLegalizer.cpp")

    def test_p1071_unrelated_machine_combiner(self):
        self.with_translator("lib/CodeGen/MachineCombiner.cpp")

    def test_p1072_after_cut_without_original_flags(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(gisel.subprocess, "run") as run:
            run.return_value = subprocess.CompletedProcess([], 0, b"", b"")
            gisel.compile_side("llc", ["-global-isel"], Path(tmp)/"a.ll", "after-localizer", Path(tmp)/"a.mir")
            self.assertIn("-stop-after=localizer", run.call_args.args[0])

    def test_p1073_arch_prefix_collision(self):
        self.assertEqual(gisel.cuts(["-mtriple=amdgpujunk"], "", ["post"]), ["reg-bank-select"])

    def test_p1074_foreign_pass_cut(self):
        for args, text in ((["-mtriple=riscv64"], ""), ([], 'target triple = "amdgcn"')):
            with self.assertRaises(ValueError):
                gisel.cuts(args + ["-stop-after=aarch64-prelegalizer-combiner"], text)


class CheckOptions(unittest.TestCase):
    source = test_pr_infra.MirSyntax.source

    def run_check(self, flag, source=None):
        text = (source or self.source).replace("FileCheck %s", "FileCheck %s " + flag)
        return test_pr_infra.analyze(text)[0]

    def option(self, *flags):
        for flag in flags:
            self.assertEqual(self.run_check(flag)["functions"], test_pr_infra.analyze(self.source)[0]["functions"])
            for bad in (flag + " " + flag, flag.split("=")[0].split()[0] + "=garbage"):
                self.assertEqual(self.run_check(bad)["status"], "UNSUPPORTED")

    def test_p1075_color(self):
        self.option("--color", "-color=false")

    def test_p1076_dump_context(self):
        self.option("--dump-input-context=0", "-dump-input-context 80")
        for n in ("-1", "4294967296"):
            self.assertEqual(self.run_check("--dump-input-context=" + n)["status"], "UNSUPPORTED")

    def test_p1077_dump_filter(self):
        for mode in ("annotation", "annotation-full", "error", "all"):
            self.option("--dump-input-filter=" + mode)

    def test_p1078_separated_dump_mode(self):
        self.option("--dump-input always", "-dump-input fail")

    def test_p1079_verbose(self):
        self.option("-v")

    def test_p1080_verbose_patterns(self):
        self.option("-vv", "--vv")

    def test_p1081_dag_toggle(self):
        self.option("--allow-deprecated-dag-overlap")
        bad = self.source.replace("CHECK-NEXT: RET", "CHECK-DAG: RET")
        self.assertEqual(self.run_check("--allow-deprecated-dag-overlap", bad)["functions"]["identity"]["status"],
                         "UNSUPPORTED")

    def disabled(self, name):
        self.option(name + "=false")
        for flag in (name, name + "=true"):
            self.assertEqual(self.run_check(flag)["status"], "UNSUPPORTED")

    def test_p1082_default_whitespace(self):
        self.disabled("--strict-whitespace")

    def test_p1083_default_line_mode(self):
        self.disabled("--match-full-lines")

    def test_p1084_default_case(self):
        self.disabled("--ignore-case")

    def test_p1085_zero_padded_count(self):
        for digits in ("01", "001"):
            test_pr_infra.MirSyntax.same(self, "CHECK: liveins", f"CHECK-COUNT-{digits}: liveins")
        test_pr_infra.MirSyntax.reject(self, "CHECK: liveins", "CHECK-COUNT-02: liveins")

    def test_p1086_decimal_class(self):
        test_pr_infra.MirSyntax.same(self, "%[0-9]+", "%[0123456789]+")
        test_pr_infra.MirSyntax.reject(self, "%[0-9]+", "%[123456789]+")

    def test_p1087_posix_count(self):
        test_pr_infra.MirSyntax.same(self, "%[0-9]+", "%[[:digit:]]{1,}")
        test_pr_infra.MirSyntax.reject(self, "%[0-9]+", "%[[:digit:]]{0,}")

    def test_p1088_mixed_repetition(self):
        for pattern in ("%[0-9][[:digit:]]*", "%[[:digit:]][0-9]*", "%[0-9][0-9]{0,}"):
            test_pr_infra.MirSyntax.same(self, "%[0-9]+", pattern)
        test_pr_infra.MirSyntax.reject(self, "%[0-9]+", "%[0-9]*[0-9]*")

    def preset(self, key, value, token, flags=""):
        text = self.source.replace(token, token.replace(value, "[[" + key + "]]"))
        option = f"-D{key}={value}"
        result = self.run_check(option + " " + flags, text)
        self.assertEqual(result["functions"], test_pr_infra.analyze(self.source)[0]["functions"])
        self.assertEqual(self.run_check(option + " " + option, text)["status"], "UNSUPPORTED")

    def test_p1089_literal_register_variable(self):
        self.preset("W", "w0", "CHECK: liveins: $w0")

    def test_p1090_scoped_global(self):
        self.preset("$REG", "w0", "CHECK: liveins: $w0", "--enable-var-scope")
        text = self.source.replace("CHECK: liveins: $w0", "CHECK: liveins: $[[REG]]")
        row = self.run_check("-DREG=w0 --enable-var-scope", text)
        self.assertTrue(row.get("status") == "UNSUPPORTED" or
                        row["functions"]["identity"]["status"] == "UNSUPPORTED")

    def test_p1091_register_class(self):
        self.preset("RC", "_", "]]:_(i32)")

    def test_p1092_definitions_per_run(self):
        text = self.source.replace("CHECK: liveins: $w0", "CHECK: liveins: $[[REG]]")
        line, body = text.split("\n", 1)
        rows = test_pr_infra.analyze(line + " -DREG=w0\n" + line + "\n" + body)
        self.assertEqual([r["functions"]["identity"]["status"] for r in rows],
                         ["NO_GMIR_CHANGE", "UNSUPPORTED"])

    def test_p1093_capture_conflict(self):
        text = self.source.replace("CHECK: liveins: $w0", "CHECK: liveins: $[[COPY]]")
        row = self.run_check("-DCOPY=w0", text)
        self.assertIn("redefined", row["functions"]["identity"]["reason"])

    def test_p1094_multiple_definitions(self):
        text = self.source.replace("CHECK: liveins: $w0", "CHECK: liveins: $[[REG]]")
        text = text.replace("]]:_(i32)", "]]:[[RC]](i32)")
        result = self.run_check("-DREG=w0 -DRC=_", text)
        self.assertEqual(result["functions"]["identity"]["status"], "NO_GMIR_CHANGE")
        for value in ("%check1", "{{.*}}", "w0,w1", "[[A]]"):
            self.assertEqual(self.run_check("-DREG=" + value, text)["status"], "UNSUPPORTED")
