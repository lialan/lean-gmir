"""Local regression tests for PR input selection and compiler evidence."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_pr_infra import FILE, MIR, PR, gisel, live_ir, live_pr, test_live_pr
import live_checks
from tests import test_pr_infra
if __package__:
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check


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


class UnitEvidence(unittest.TestCase):
    from tests.test_pr_pipeline import GTests
    basic, path, ok = GTests.basic, GTests.path, GTests.ok
    setUp, inspect, passes = GTests.setUp, GTests.inspect, GTests.passes

    def test_p1095_cpp_bom(self):
        self.passes("\ufeff" + self.basic)

    def test_p1096_alternative_macro(self):
        self.passes(self.basic.replace("TEST_F", "GTEST_TEST"))

    def test_p1097_namespace_block(self):
        self.passes("namespace { " + self.basic + "}\n")

    def test_p1098_same_line_declarations(self):
        text = "TEST(A, First) {} " + self.basic
        self.passes(text, text.replace("  EXPECT", "  ASSERT"))

    def test_p1099_spliced_identifier(self):
        self.passes(self.basic.replace("TEST_F", "TEST_\\\nF"))

    def test_p1100_spliced_comment(self):
        self.assertFalse(self.inspect("// example \\\n" + self.basic))

    def test_p1101_deferred_macro(self):
        self.assertFalse(self.inspect("#define MAKE(A,B) \\\n  TEST_F(A, B) {}\n"))

    def test_p1102_inactive_preprocessor(self):
        self.assertFalse(self.inspect("#if 0\n" + self.basic + "#endif\n"))
        self.passes("#if 0\n" + self.basic.replace("A, B", "A, C") + "#else\n" + self.basic + "#endif\n")

    def test_p1103_token_after_directive(self):
        self.assertFalse(self.inspect("#if 1\nint dummy;\n#else\n" + self.basic + "#endif\n"))

    def test_p1104_digit_separator(self):
        text = self.basic.replace("  EXPECT", "  int x = 1'000; if (x) { int y = 2'000; }\n  EXPECT")
        self.passes(text, text.replace("  EXPECT", "  ASSERT"))

    def test_p1105_renamed_unit_extension(self):
        for ext in (".cc", ".cxx"):
            self.passes(self.basic, path=self.path.replace(".cpp", ext))

    def test_p1106_included_unit_case(self):
        self.passes(self.basic, path=self.path.replace(".cpp", ".inc"))

    def test_p1107_invalid_suite_token(self):
        self.assertFalse(self.inspect(self.basic.replace("(A,", "(12A,")))

    def test_p1108_patch_only_comments(self):
        report = dict(pr=1, patchedTree="rev", _tools={}, runs=[])
        item = dict(filename=self.path, patch="+/*\n+TEST(A, B) {}\n+*/")
        self.assertFalse(live_checks.unit_tests(item, report, self.root))
        self.proc.assert_not_called()

    def test_p1109_duplicate_case_definition(self):
        row, = self.inspect(self.basic * 2)
        self.assertEqual(row["status"], "TOOL_ERROR")
        self.proc.assert_not_called()

    def test_p1110_long_case_log(self):
        name = "LongName" * 32
        self.proc.return_value = subprocess.CompletedProcess([], 0, self.ok.replace(b"A.B", b"A." + name.encode()), b"")
        row, = self.inspect(self.basic.replace("A, B", "A, " + name))
        self.assertEqual(row["regression"], "PASSED")
        self.assertTrue((self.root / row["log"]).is_file())

    def test_p1111_timeout_partial_log(self):
        self.proc.side_effect = subprocess.TimeoutExpired("gtest", 90, output=b"started", stderr=b"warning")
        row, = self.inspect(self.basic)
        self.assertEqual(row["status"], "TOOL_ERROR")
        self.assertEqual((self.root / row["log"]).read_bytes(), b"startedwarning")

    def test_p1112_signal(self):
        self.proc.return_value = subprocess.CompletedProcess([], -6, b"", b"aborted")
        row, = self.inspect(self.basic)
        self.assertIn("signal 6", row["reason"])

    def test_p1113_failing_exit(self):
        self.proc.return_value = subprocess.CompletedProcess([], 2, self.ok, b"")
        row, = self.inspect(self.basic)
        self.assertEqual(row["exit"], 2)
        self.assertNotIn("regression", row)

    def test_p1114_nonterminal_success(self):
        self.proc.return_value = subprocess.CompletedProcess([], 0, self.ok.replace(b" (0 ms)", b" no match"), b"")
        row, = self.inspect(self.basic)
        self.assertEqual(row["status"], "TOOL_ERROR")

    def test_p1115_missing_execution_end(self):
        self.proc.return_value = subprocess.CompletedProcess([], 0, self.ok + b"[ RUN      ]\n", b"")
        row, = self.inspect(self.basic)
        self.assertEqual(row["status"], "TOOL_ERROR")

    def test_p1116_gtest_log_digest(self):
        row, = self.inspect(self.basic)
        self.assertEqual(row["logSHA256"], gisel.sha(self.root / row["log"]))

    def backend(self, suite, expected):
        item = dict(filename=self.path, patch=f"+TEST_F({suite}, B) {{")
        report = dict(pr=1, patchedTree="a"*40, runs=[])
        with patch("compilers.sandbox", return_value=[]), patch("compilers.compiler", return_value=Path(__file__)) as build:
            live_checks.unit_tests(item, report, self.root)
        self.assertEqual(build.call_args.args[1], expected)

    def test_p1117_riscv_fixture(self):
        self.backend("RISCVGISelMITest", "RISCV")

    def test_p1118_x86_fixture(self):
        self.backend("X86GISelMITest", "X86")

    def test_p1119_arm_fixture(self):
        self.backend("ARMGISelMITest", "ARM")

    def test_p1120_mips_fixture(self):
        self.backend("MipsGISelMITest", "Mips")


class ModuleSelection(unittest.TestCase):
    bodies = "define void @a() { ret void }\ndefine void @b() { ret void }\n"

    def selected(self, before, after):
        return test_pr_infra.selected(before, after)

    def test_p1121_quoted_comdat(self):
        before = '$"group x" = comdat any\n' + self.bodies.replace("@a()", '@a() comdat($"group x")')
        self.assertEqual(self.selected(before, before.replace("any", "largest")), ["a", "b"])

    def test_p1122_padded_attachment(self):
        before = self.bodies.replace("@a()", "@a() !foo !0001") + "!1 = !{i32 1}\n"
        self.assertEqual(self.selected(before, before.replace("i32 1", "i32 2")), ["a"])

    def test_p1123_padded_group_resolution(self):
        before = self.bodies.replace("@b()", "@b() #002") + "attributes #2 = { nounwind }\n"
        self.assertEqual(self.selected(before, before.replace("nounwind", "noreturn")), ["b"])

    def test_p1124_escaped_utf8_name(self):
        self.assertEqual(list(live_ir.definitions(r'define void @"caf\C3\A9"() { ret void }')), ["café"])

    def test_p1125_utf8_global_user(self):
        before = '@"café" = global i32 1\n' + r'define ptr @a() { ret ptr @"caf\C3\A9" }' + "\n"
        self.assertEqual(self.selected(before, before.replace("i32 1", "i32 2")), ["a"])

    def test_p1126_nul_function_name(self):
        with self.assertRaises(ValueError):
            live_ir.definitions(r'define void @"a\00b"() { ret void }')

    def test_p1127_undecodable_symbol(self):
        with self.assertRaises(ValueError):
            live_ir.definitions(r'define void @"a\FF"() { ret void }')

    def test_p1128_inline_metadata_tuple(self):
        old = self.bodies.replace("@a()", "@a() !custom !{i32 1, !2}") + "!2 = !{i64 4}\n"
        self.assertEqual(self.selected(old, old.replace("i64 4", "i64 8")), ["a"])

    def test_p1129_prefix_constant(self):
        old = self.bodies.replace("@a()", "@a() prefix i32 42")
        self.assertEqual(self.selected(old, old.replace("42", "43")), ["a"])

    def test_p1130_prologue_array(self):
        old = self.bodies.replace("@a()", "@a() prologue [2 x i8] [i8 1, i8 2]")
        self.assertEqual(self.selected(old, old.replace("i8 2", "i8 3")), ["a"])

    def test_p1131_struct_prefix_body_span(self):
        body = "define void @a() prefix {i32, i32}\n {i32 0, i32 1} {\n ret void\n}\n"
        self.assertEqual(live_ir.definitions(body)["a"][0], range(1, 5))
        with self.assertRaises(ValueError):
            live_ir.definitions(body.replace("i32 1}", "i32 1]"))

    def test_p1132_shared_line(self):
        index = live_ir.definitions(self.bodies.replace("}\n", "} "))
        self.assertEqual(list(live_ir.selected(index, {1})), ["a", "b"])
        self.assertNotIn("@b", index["a"][1])
        self.assertNotIn("@a", index["b"][1])

    def test_p1133_shared_attribute_line(self):
        text = self.bodies.replace("@a()", "@a() #0").replace("}\ndefine", "} define")
        old = text + "attributes #0 = { nounwind }\n"
        new = old.replace("#0", "#1").replace("@b()", "@b() noinline")
        self.assertIn("b", self.selected(old, new))

    def test_p1134_declaration_definition_collision(self):
        with self.assertRaises(ValueError):
            live_ir.definitions('declare void @"a"()\n' + self.bodies)

    def test_p1135_global_function_collision(self):
        with self.assertRaises(ValueError):
            live_ir.definitions('@a = global i32 0\n' + self.bodies)

    def test_p1136_aliased_attribute_ids(self):
        with self.assertRaises(ValueError):
            live_ir.definitions("attributes #1 = { nounwind }\nattributes #01 = { noinline }\n")

    def test_p1137_aliased_metadata_ids(self):
        with self.assertRaises(ValueError):
            live_ir.definitions("!00 = !{i32 0}\n!0 = !{i32 1}\n")

    def test_p1138_escaped_comdat_collision(self):
        with self.assertRaises(ValueError):
            live_ir.module_index('$abc = comdat any\n$"ab\\63" = comdat any\n')

    def test_p1139_module_source_identity(self):
        old = 'source_filename = "a.c"\n' + self.bodies
        self.assertEqual(self.selected(old, old.replace("a.c", "b.c")), ["a", "b"])
        self.assertFalse(self.selected(old, old.replace("a.c", r"a\2Ec")))

    def test_p1140_invalid_metadata_rhs(self):
        with self.assertRaises(ValueError):
            live_ir.definitions(self.bodies + "!0 = !1(i32 1)\n!1 = !{}\n")

    def test_p1141_prefix_symbol(self):
        old = "@g = global i32 1\n" + self.bodies.replace("@a()", "@a() prefix ptr @g")
        self.assertEqual(self.selected(old, old.replace("i32 1", "i32 2")), ["a"])

    def test_p1142_padded_callsite_attributes(self):
        old = ("declare void @outside()\n" + self.bodies.replace("ret void", "call void @outside() #03\nret void", 1)
               + "attributes #3 = { nounwind }\n")
        self.assertEqual(self.selected(old, old.replace("nounwind", "noreturn")), ["a"])
        self.assertFalse(self.selected(old, old.replace("#03", "#7").replace("#3 =", "#7 =")))

    def test_p1143_unresolved_numeric_alias(self):
        self.assertEqual(live_ir.unresolved_ids("declare void @a() #003\nattributes #3 = { nounwind }"), set())

    def test_p1144_named_metadata_nested_reference(self):
        before = self.bodies + "!llvm.module.flags = !{!001}\n!1 = !{i32 1, !\"x\", i32 2}\n"
        self.assertEqual(self.selected(before, before.replace("i32 2", "i32 3")), ["a", "b"])


class CompilerEvidence(unittest.TestCase):
    compile = test_pr_infra.CompilerDiagnostics.compile

    def invoke(self, *, binary="llc", isolated=False):
        with tempfile.TemporaryDirectory() as tmp, patch.object(subprocess, "run", return_value=
                subprocess.CompletedProcess([], 0, MIR.encode(), b"")):
            return gisel.compile_side(binary, [], Path("cases/f.ll"), "legalizer", Path(tmp)/"out",
                                      isolated=isolated)[0]

    def test_p1145_input_before_chdir(self):
        self.assertEqual(self.invoke()["argv"][-1], str(Path.cwd()/"cases/f.ll"))

    def test_p1146_binary_before_chdir(self):
        self.assertEqual(self.invoke(binary="tools/llc")["argv"][0], str(Path.cwd()/"tools/llc"))
        self.assertEqual(self.invoke()["argv"][0], "llc")

    def test_p1147_missing_sandbox_is_tool_failure(self):
        with patch("compilers.shutil.which", return_value=None):
            info = self.invoke(isolated=True)
        self.assertEqual(info["status"], "TOOL_ERROR")
        self.assertIn("bubblewrap", info["error"])

    def test_p1148_partial_timeout_stderr(self):
        info = self.compile(subprocess.TimeoutExpired("llc", 30, stderr=b"stalled at pass X"))
        self.assertIn("stalled", info["stderr"])
        self.assertNotIn("dump", info)

    def test_p1149_signal_reason(self):
        info = self.compile(subprocess.CompletedProcess([], -6, b"", b"assert: illegal LLT"))
        self.assertIn("illegal LLT", info["error"])

    def capture(self, errors, suffix=".mir"):
        def emit(argv, sink, log, **kwargs):
            sink.write_text(MIR)
            log.write_bytes(errors)
            return 0
        with tempfile.TemporaryDirectory() as tmp, patch("region_capture.run_llc", side_effect=emit):
            dest = Path(tmp)/("out" + suffix)
            info, _ = gisel.compile_side("llc", [], Path(tmp)/"f.ll", "legalizer", dest, forward=True)
            self.assertEqual(dest.read_text(), MIR)
            return info

    def test_p1150_late_ignored_feature(self):
        info = self.capture(b" " * 65530 + b"not a recognized feature for this target")
        self.assertIn("not a recognized", info["error"])

    def test_p1151_ignored_cpu_on_main(self):
        info = self.compile(subprocess.CompletedProcess([], 0, MIR.encode(), b"not a recognized processor"))
        self.assertEqual(info["status"], "UNSUPPORTED")

    def test_p1152_blank_failure_message(self):
        info = self.compile(subprocess.CompletedProcess([], 42, b"", b"\n\t"))
        self.assertIn("42", info["error"])

    def malformed(self, data):
        import hashlib
        info = self.compile(subprocess.CompletedProcess([], 0, data, b""))
        self.assertEqual(info["status"], "UNSUPPORTED")
        self.assertEqual(info["sha256"], hashlib.sha256(data).hexdigest())
        self.assertEqual(info["dump"], "dump.mir")
        self.assertTrue(info["error"])

    def test_p1153_repeated_machine_function_evidence(self):
        self.malformed((MIR + MIR).encode())

    def test_p1154_conflicting_embedded_modules_evidence(self):
        self.malformed(b'--- |\n  target triple = "x86"\n...\n--- |\n  target triple = "arm"\n...\n')

    def test_p1155_log_overwrites_dump(self):
        self.capture(b"", ".err")


class DiagnosticEvidence(unittest.TestCase):
    from tests.test_pr_pipeline import Diagnostics
    base, legal, check, ok = Diagnostics.base, Diagnostics.legal, Diagnostics.check, Diagnostics.ok
    diagnostic = Diagnostics.diagnostic

    def test_p1156_fixture_relative_to_caller(self):
        run = dict(command=self.base + " | " + self.check, reason="debug metadata only")
        report = dict(patchedTree="t", _tools={"t": {"FileCheck": {}}})
        path = Path("cases/f.mir")
        with patch.object(live_ir, "trusted_tool", return_value=dict(path="/tool")), \
                patch.object(subprocess, "run", return_value=self.ok) as invoke:
            live_checks.diagnostic_test(report, run, path)
        self.assertEqual(invoke.call_count, 2)
        for call in invoke.call_args_list:
            self.assertIn(str(path.absolute()), call.args[0])

    @real_library_check
    def test_p1157_empty_debug_replay(self):
        row = self.diagnostic(check=self.check + " --allow-empty",
                              output=[subprocess.CompletedProcess([], 0, b" ", b""), self.ok])
        self.assertEqual(row["status"], "TOOL_ERROR")
        self.assertEqual(len(self.calls), 1)

    def test_p1158_exact_filecheck_input(self):
        import hashlib
        data = b"diagnostic\n---\nname: f\n"
        row = self.diagnostic(self.legal, output=[subprocess.CompletedProcess([], 0, data, None), self.ok])
        self.assertEqual(row["fileCheckInputSHA256"], hashlib.sha256(data).hexdigest())

    def test_p1159_checker_timeout_attribution(self):
        row = self.diagnostic(output=[self.ok, subprocess.TimeoutExpired("/tool", 90)])
        self.assertIn("FileCheck", row["reason"])

    def test_p1160_compiler_launch_attribution(self):
        row = self.diagnostic(output=[OSError("out of resources")])
        self.assertIn("llc", row["reason"])

    def test_p1161_retried_diagnostic_stage(self):
        row = self.diagnostic(old=dict(stage="diagnostic regression"))
        self.assertEqual(row["regression"], "PASSED")
        self.assertNotIn("stage", row)

    def test_p1162_rejected_run_cannot_reuse_filecheck_input(self):
        row = self.diagnostic(self.base + " -bad", old=dict(fileCheckInputSHA256="old"))
        self.assertNotIn("fileCheckInputSHA256", row)

    def test_p1163_signed_checker_exit(self):
        row = self.diagnostic(output=[self.ok, subprocess.CompletedProcess([], -9, b"", b"")])
        self.assertEqual(row["fileCheckExit"], -9)

    def test_p1164_ignored_subtarget_details(self):
        data = b"'foo-cpu' is not a recognized processor for this target"
        row = self.diagnostic(self.legal, output=[subprocess.CompletedProcess([], 0, data, None)])
        self.assertIn("foo-cpu", row["reason"])


class BitfieldEvidence(unittest.TestCase):
    constant = "%2:_(s32) = G_CONSTANT i32 0"
    extract = "%3:_(s32) = G_UBFX %0, %1(s32), %2"

    def detected(self, definition=None, field=None):
        for opcode in ("G_UBFX", "G_SBFX"):
            code = [definition or self.constant, (field or self.extract).replace("G_UBFX", opcode)]
            self.assertEqual(live_checks.invalid_field(code), opcode + " has zero width")
            self.assertIsNone(live_checks.invalid_field([code[0].replace("i32 0", "i32 1"), code[1]]))

    def test_p1165_padded_numeric_binding(self):
        self.detected(self.constant.replace("%2", "%002"))

    def test_p1166_unspaced_assignment(self):
        self.detected(self.constant.replace(" = ", "="))

    def test_p1167_split_bank_and_type(self):
        self.detected(self.constant.replace(":_", " : _ "))

    def test_p1168_dead_extraction(self):
        self.detected(field="dead " + self.extract)

    def test_p1169_killed_width(self):
        self.detected(field=self.extract.replace(", %2", ", killed %2"))
        self.assertIsNone(live_checks.invalid_field([self.constant, self.extract.replace("%2", "undef %2")]))

    def test_p1170_numbered_instruction(self):
        self.detected(field=self.extract + ", debug-instr-number 3")

    def test_p1171_fpr_constant(self):
        self.detected(self.constant.replace(":_", ":fpr"))

    def test_p1172_constrained_register_class(self):
        self.detected(self.constant.replace(":_", ":gpr32"))

    def test_p1173_stale_compact_redefinition(self):
        self.assertIsNone(live_checks.invalid_field([self.constant, "%2:_(s32)=COPY $w0", self.extract]))

    def test_p1174_killed_copy_operand(self):
        body = [self.constant, "%4:_(s32) = COPY killed %2", self.extract.replace("%2", "%4")]
        self.assertIn("zero width", live_checks.invalid_field(body))
        body[1] = body[1].replace("killed", "undef")
        self.assertIsNone(live_checks.invalid_field(body))


class DebugChanges(unittest.TestCase):
    pseudo = "DBG_VALUE %0, $noreg, !2, !DIExpression()"

    def classify(self, patch):
        return live_checks.non_value(dict(status="modified", patch=patch), "")

    def only(self, patch):
        self.assertEqual(self.classify(patch), "debug metadata only")
        self.assertIsNone(self.classify(patch + "\n-  G_STORE %0, %1"))

    def test_p1175_instruction_reference(self):
        self.only("+  DBG_INSTR_REF !2, !DIExpression(), dbg-instr-ref(1, 0)")

    def test_p1176_debug_phi(self):
        self.only("-  DBG_PHI $w0, 1")

    def test_p1177_debug_label(self):
        self.only("+  DBG_LABEL !8, debug-location !9")

    def test_p1178_location_record(self):
        self.only("+ " + self.pseudo + "\n+ !3 = !DILocation(line: 4, column: 9, scope: !1)")

    def test_p1179_expression_record(self):
        self.only("+ " + self.pseudo + "\n- !4 = !DIExpression(DW_OP_stack_value)")

    def test_p1180_local_variable_spacing(self):
        self.only("+ " + self.pseudo + '\n+ !2=!DILocalVariable(name: "x", scope: !1)')

    def test_p1181_debug_check_dag(self):
        self.only("+ " + self.pseudo + "\n-  ; CHECK-DAG: " + self.pseudo)

    def test_p1182_hash_check(self):
        self.only("+ " + self.pseudo + "\n+  # CHECK: " + self.pseudo)

    def test_p1183_cr_value_sibling(self):
        self.assertIsNone(self.classify("+ " + self.pseudo + "\r  G_STORE %0, %1\r\n"))

    def test_p1184_carriage_return_after_legalizer_check(self):
        item = dict(status="modified", patch="+# DEBUG: foo\r  G_STORE %0, %1")
        flags = "-debug-only=legalizer-info -verbose-gisel-verify-legalizer-info"
        self.assertIsNone(live_checks.non_value(item, flags))


class ReplayIsolation(unittest.TestCase):
    from tests.test_pr_pipeline import Replay
    compare_dumps, command, pair = Replay.compare_dumps, Replay.command, Replay.pair
    body, target = Replay.body, Replay.target

    def independent(self, row):
        self.assertEqual(row["status"], "TOOL_ERROR")
        data = row["functions"]["f"]["compilerComparison"]
        good = "inputToNew" if "error" in row["main"] else "inputToOld"
        self.assertEqual(set(data), {good})
        self.assertEqual(data[good]["status"], "NO_GMIR_CHANGE")

    def test_p1185_wrong_main_architecture(self):
        dump = dict(self.target, triple="arm"), {"f": self.body}
        self.independent(self.compare_dumps(old=dump))

    def test_p1186_patched_byte_order(self):
        dump = dict(self.target, layout="E"), {"f": self.body}
        self.independent(self.compare_dumps(new=dump))

    def test_p1187_main_pointer_width(self):
        dump = dict(self.target, layout="e-p:32:32"), {"f": self.body}
        self.independent(self.compare_dumps(old=dump))

    def test_p1188_patched_layout_differs_from_fixture(self):
        dump = dict(self.target, layout="e-i64:64"), {"f": self.body}
        self.independent(self.compare_dumps(new=dump, source='--- |\n  target datalayout = "e"\n...\n'))

    def test_p1189_bad_build_rule_number(self):
        command = self.command.replace("prelegalizer", "postlegalizer").replace(
            " %s", " --aarch64postlegalizercombiner-only-enable-rule=simplify_demanded_bits %s", 1)
        self.pair = dict(self.pair, main=dict(path="old", rules=dict(simplify_demanded_bits=True)))
        self.independent(self.compare_dumps(command))
        self.assertEqual(len(self.calls), 1)

    def test_p1190_failed_dump_must_not_feed_old_to_new(self):
        old = dict(error="incomplete"), {"f": ["bb.0:", "stray"]}
        self.independent(self.compare_dumps(old=old))

    def test_p1191_embedded_ir_assertion_directive(self):
        self.compare_dumps(source="--- |\n  ; REQUIRES: asserts\n...\n")
        self.assertTrue(self.build.call_args.kwargs["assertions"])

    def test_p1192_failed_metadata_child(self):
        child = dict(pr=2, base="h", stage="metadata", status="TOOL_ERROR", runs=[])
        live_checks.link_reports([child, dict(pr=1, head="h", runs=[])])
        self.assertNotIn("basePR", child)


class DeclaredDependencies(unittest.TestCase):
    def links(self, body):
        return gisel.dependencies_in_body(dict(body=body), "7")

    def test_p1193_qualified_llvm_number(self):
        self.assertEqual(self.links("Depends on llvm/llvm-project#31, LLVM/LLVM-PROJECT#32"), [31, 32])
        self.assertFalse(self.links("Depends on llvm/other#31"))

    def test_p1194_git_trailer(self):
        self.assertEqual(self.links("Depends-on: #44"), [44])

    def test_p1195_markdown_destination_controls_reference(self):
        link = "https://github.com/llvm/llvm-project/pull/45"
        self.assertEqual(self.links(f"Depends on [base]({link}), #46"), [45, 46])
        self.assertFalse(self.links("Depends on [#45](https://github.com/other/repo/pull/45)"))

    def test_p1196_hidden_template_comment(self):
        self.assertEqual(self.links("<!-- example\nDepends on #5\n-->\nDepends on #6"), [6])

    def test_p1197_url_fragment_followed_by_number(self):
        body = "Depends on https://github.com/llvm/llvm-project/pull/2#issuecomment-1, #4"
        self.assertEqual(self.links(body), [2, 4])
        self.assertEqual(self.links(body.replace("#issuecomment-1", "/")), [2, 4])

    def test_p1198_autolink(self):
        self.assertEqual(self.links("Depends on <https://github.com/llvm/llvm-project/pull/8>"), [8])

    def test_p1199_malformed_qualified_reference(self):
        self.assertFalse(self.links("Depends on https://github.com/llvm/llvm-project/pull/12-invalid"))

    def test_p1200_reused_report_landed_state(self):
        report = dict(mergeCommit="c"*40, baseRef="main", declaredDependencies=[1])
        with patch.object(gisel, "github", side_effect=[PR, [FILE], PR]):
            gisel.pr_files("7", report)
        self.assertTrue({"mergeCommit", "baseRef", "declaredDependencies"}.isdisjoint(report))
