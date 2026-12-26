"""Regression tests for PR extraction, independent of a network checkout."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tests.test_live_pr import FILE, MIR, gisel, live_ir, live_pr, mir, verify
from live_slices import amdgpu_sext_inreg, vscale_values
from tests.test_worker import evaluate as evaluate_row
from verify import verify_batch


class RecentFixtures(unittest.TestCase):
    def test_selection_diagnostic(self):
        body = ["; CHECK: G_TRUNC", "%0:fpr(<8 x i8>) = G_LOAD %p",
                "%1:gpr(i8) = G_VECREDUCE_ADD %0 ; G_OR", "%2:gpr(i8) = G_VECREDUCE_ADD %0"]
        self.assertEqual(live_pr.selection_reason("aarch64", body, "expected FPR unmerge"),
                         "aarch64 instruction selection (G_LOAD, G_VECREDUCE_ADD): expected FPR unmerge")
        self.assertEqual(live_pr.selection_reason("aarch64", None, "no body"), "no body")

    def test_selection_after_bank_select_requires_banked_input(self):
        run = "llc -mtriple=aarch64 -run-pass=reg-bank-select,instruction-select %s -o - | FileCheck %s"
        self.assertTrue(live_pr.pipeline(run)[-1])
        with self.assertRaises(ValueError):
            live_pr.pipeline(run.replace("reg-bank-select", "legalizer"))
        self.assertIsNone(gisel.functions(MIR, "dump", banked=True)["identity"])

    def test_final_isel_run_uses_generic_capture(self):
        cmd = "llc -mtriple=arm64-apple-ios -global-isel %s -o - -stop-after=finalize-isel"
        args = gisel.options(cmd)
        self.assertEqual(gisel.cuts(args, ""), ["reg-bank-select"])
        amd = cmd.replace("finalize-isel", "instruction-select").replace("arm64-apple-ios", "amdgcn")
        self.assertEqual(gisel.cuts(gisel.options(amd), ""), ["amdgpu-reg-bank-select"])
        with self.assertRaises(ValueError):
            gisel.options(cmd + " -stop-before=legalizer")
        with self.assertRaises(ValueError):
            gisel.options(cmd.replace("finalize-isel", "unknown"))
        with self.assertRaises(ValueError):
            gisel.compile_side("llc", args, Path("test.ll"), "after-finalize-isel", Path("test.mir"))

    def test_capture_replaces_late_stop_in_argv(self):
        args = gisel.options("llc -mtriple=aarch64 -global-isel -stop-after=instruction-select %s")
        with patch.object(gisel.subprocess, "run", side_effect=RuntimeError("inspect")) as run:
            with self.assertRaisesRegex(RuntimeError, "inspect"):
                gisel.compile_side("llc", args, Path("test.ll"), "reg-bank-select", Path("out.mir"))
        stops = [arg for arg in run.call_args.args[0] if arg.startswith("-stop-")]
        self.assertEqual(stops, ["-stop-before=reg-bank-select"])
        self.assertIn("-stop-after=instruction-select", args)

    def test_post_isel_snapshot_and_paired_capture(self):
        cmd = "llc -mtriple=aarch64 -global-isel -stop-after=instruction-select %s -o - | FileCheck %s"
        text = "; RUN: " + cmd + "\ndefine void @f() { ret void }\n"
        report = dict(runs=[], patchedTree="head", passHints=[])
        with patch.object(live_ir, "builds", return_value={}) as builds, \
                patch.object(live_ir, "compare") as compare, \
                patch("live_checks.snapshot_test") as snapshot:
            live_ir.analyze(report, "case.ll", Path("case.ll"), text, None)
            snapshot.assert_called_once()
            builds.assert_not_called()
            self.assertEqual(report["runs"][0]["status"], "UNSUPPORTED")
            report.update(main="base")
            live_ir.analyze(report, "case.ll", Path("case.ll"), text, None)
            snapshot.assert_called_once()
            builds.assert_called_once()
            self.assertEqual(compare.call_args.args[3], "reg-bank-select")

    def test_integer_copy_spelling(self):
        def normalize(definition, use):
            return list(live_pr.normalize([f"%3:_({definition}) = COPY $vgpr0_vgpr1",
                                           f"$vgpr0_vgpr1 = COPY %3({use})"]))[-1]

        for ty, use in (("i64", "s64"), ("s64", "i64")):
            self.assertEqual(normalize(ty, use), normalize(ty, ty))
        for ty, use in (("i64", "s32"), ("i64", "f64"), ("p0", "s64"),
                        ("f64", "s64"), ("i64", "p0"), ("i64", "<2 x i32>")):
            with self.subTest(ty=ty, use=use), self.assertRaises(ValueError):
                normalize(ty, use)

    def test_partial_gpr_constraints(self):
        def get(text):
            run, = live_pr.analyze(FILE, text, None, {})
            return run["functions"]["identity"]

        constrained = MIR.replace("%x:_(i32)", "%x:gpr(i32)").replace("]]:_(i32)", "]]:gpr(i32)")
        obligation = get(constrained)["obligation"]
        self.assertEqual(obligation, get(MIR)["obligation"])
        with tempfile.TemporaryDirectory() as tmp:
            result, = verify_batch(Path(tmp), [obligation], {})
            self.assertEqual((result["status"], result["replay"]), ("PROVED", "ACCEPTED"))
        for bad in (constrained.replace("aarch64", "riscv64"), constrained.replace("gpr", "fpr"),
                    constrained.replace("gpr(i32)", "gpr(f32)"), constrained.replace("COPY %y", "COPY %y(i8)")):
            with self.subTest(bad=bad):
                self.assertEqual(get(bad)["status"], "UNSUPPORTED")

    def test_already_applied_negative_test(self):
        name = "llvm/test/CodeGen/AMDGPU/fail.ll"
        ir = "define void @f() { ret void }\n"
        test = "; RUN: not llc -global-isel -mtriple=amdgpu12.50 %s 2>&1 | FileCheck %s\n" + ir
        with tempfile.TemporaryDirectory() as tmp:
            result = verify(gisel.BIN, Path(tmp), [{name: test}], initial={name: ir}, main={name: test})
            report = json.loads((Path(result["output"])/"report.json").read_text())
            self.assertEqual(report["patchStatus"], "TESTS_ALREADY_PRESENT")
            self.assertEqual(report["counts"], {"SKIPPED": 1})
            self.assertEqual(result["summary"]["verdict"], "EMPTY")
            self.assertNotIn("compilers", report)
        with tempfile.TemporaryDirectory() as tmp:
            result = verify(gisel.BIN, Path(tmp), [{name: test}], initial={name: ir},
                            main={name: ir.replace("@f", "@g")}, conflict=True)
            self.assertEqual(result["status"], "PATCH_CONFLICT")

    def test_mips_and_negative_sibling(self):
        for arch in ("mips", "mipsel"):
            run = f"llc -global-isel -mtriple={arch}-linux-gnu %s"
            ir = f"; RUN: not {run}\n; RUN: {run}\ndefine void @f() {{ ret void }}\n"
            report = dict(runs=[], passHints=["after-legalizer"])
            with patch.object(live_ir, "builds") as builds, patch.object(live_ir, "compare") as compare:
                live_ir.analyze(report, "a.ll", Path("a.ll"), ir, None)
                builds.assert_called_once_with(report, "Mips", Path("."))
                compare.assert_called_once()
                self.assertEqual(report["runs"][0]["status"], "SKIPPED")
                self.assertEqual(report["runs"][1]["target"], "Mips")

    def test_build_failure_is_not_a_semantics_gap(self):
        cmd = "; RUN: llc -global-isel -mtriple=mips %s\n"
        text = cmd + cmd.replace("mips", "riscv32") + "define void @f() { ret void }\n"
        report = dict(runs=[], passHints=["legalizer"])
        with patch.object(live_ir, "builds", side_effect=[ValueError("no sandbox"), {}]), \
                patch.object(live_ir, "compare") as compare:
            live_ir.analyze(report, "a.ll", Path("a.ll"), text, None)
            failed, good = report["runs"]
            self.assertEqual((failed["status"], failed["stage"]), ("TOOL_ERROR", "build"))
            self.assertEqual(good["target"], "RISCV")
            compare.assert_called_once()

    def test_sgpr_decode_is_independent(self):
        left = ["bb.0:", "liveins: $sgpr0_sgpr1", "%0:sgpr(s64) = COPY $sgpr0_sgpr1",
                "%1:sgpr(s64) = G_SEXT_INREG %0, 40", "$sgpr0_sgpr1 = COPY %1"]
        right = [*left[:2], "%x:sreg_64 = COPY $sgpr0_sgpr1",
                 "%r:sreg_64 = S_BFE_I64 %x, 2162688, implicit-def $scc", "$sgpr0_sgpr1 = COPY %r"]
        rewrite, info = amdgpu_sext_inreg(left, right)
        self.assertEqual((info["sourceWidth"], info["selectedWidth"]), (40, 33))
        self.assertIn("G_ASHR %b, i64 31", rewrite)
        mir.read_rewrite(rewrite)
        for bad in ("2162689", "0", "4194304", "2162688, implicit $scc"):
            with self.assertRaises(ValueError):
                amdgpu_sext_inreg(left, [s.replace("2162688", bad) for s in right])
        for bad in ("%x.sub0", "%other", "%r"):
            with self.assertRaises(ValueError):
                amdgpu_sext_inreg(left, [s.replace("I64 %x", "I64 " + bad) for s in right])

    def test_embedded_vscale_indicators(self):
        left = ["bb.0:", "%x:_(i64) = COPY $x0", "%s:_(i64) = G_VSCALE i64 9",
                "%r:_(i64) = G_SUB %x, %s", "$x0 = COPY %r(i64)"]
        right = [s.replace("i64 9", "i64 -9").replace("G_SUB", "G_ADD") for s in left]
        mod = "--- |\n  define void @f() vscale_range(1,16) { ret void }\n...\n"
        expected = vscale_values(left, right, "f", mod)
        self.assertEqual(expected[1]["vscaleRange"], [1, 16])
        for flag in ("|-", "|+", "|2", "|-2", "|2+ # module"):
            text = mod.replace("--- |", "--- " + flag)
            self.assertEqual(vscale_values(left, right, "f", text), expected)
            with self.assertRaises(ValueError):
                vscale_values(left, right, "f", text + mod)

    def test_vscale_shared_input_and_flags(self):
        left = ["bb.0:", "%x:_(i64) = COPY $x0", "%s:_(i64) = G_VSCALE i64 9",
                "%r:_(i64) = nuw nsw G_SUB %x, %s", "$x0 = COPY %r(i64)"]
        right = [s.replace("i64 9", "i64 -9").replace("nuw nsw G_SUB", "nsw G_ADD") for s in left]
        mod = "--- |\n  define void @f() vscale_range(1,16) { ret void }\n  define void @g() { ret void }\n...\n"
        rewrite, info = vscale_values(left, right, "f", mod)
        mir.read_rewrite(rewrite)
        self.assertEqual(info["vscaleRange"], [1, 16])
        self.assertEqual(rewrite.count("G_AND %in0, i64 15"), 2)
        self.assertIn("nuw nsw G_SUB", rewrite)
        self.assertIn("nsw G_ADD", rewrite)
        unbounded, _ = vscale_values(left, right, "g", mod)
        self.assertNotIn("G_AND", unbounded)
        for bad in (mod.replace("16", "17"), mod.replace("@f", "@g"), mod.replace("@g", "@f")):
            with self.assertRaises(ValueError):
                vscale_values(left, right, "f", bad)
        with self.assertRaises(ValueError):
            vscale_values(left, [s.replace("VSCALE i64", "VSCALE i32") for s in right], "f", mod)


class PackedExtension(unittest.TestCase):
    source = """inputs %a:_(i64), %b:_(i64), %c:_(i64)
%x:_(i128) = G_MERGE_VALUES %a(i64), %b(i64)
%y:_(i96) = G_TRUNC %x(i128)
%z:_(i128) = G_ANYEXT %y(i96)
%l:_(i64), %h:_(i64) = G_UNMERGE_VALUES %z
ret %l, %h
=>
"""
    target = """%top:_(i32) = G_TRUNC %b(i64)
%fill:_(i32) = G_IMPLICIT_DEF
%word:_(i64) = G_MERGE_VALUES %top(i32), %fill(i32)
ret %a, %word
"""

    def project(self, source, target):
        row = dict(status="PENDING", obligation=source + target, boundary={})
        live_pr.live_slices.packed_extension(row)
        return row

    def test_packed_extension_tracks_actual_source(self):
        for reg in ("%b", "%c"):
            row = self.project(self.source, self.target.replace("%b", reg))
            self.assertEqual(row["status"], "SLICE_PENDING")
            self.assertEqual(row["boundary"]["targetWordSources"], ["%a", reg])
            self.assertIn("G_TRUNC " + reg + "(i64)", row["obligation"])
            mir.read_rewrite(row["obligation"])

    def test_packed_extension_fail_closed(self):
        for bad in (self.target.replace("%top(i32), %fill(i32)", "%fill(i32), %top(i32)"),
                    self.target.replace("%b(i64)", "%b(i32)"), "",
                    self.target.replace("G_TRUNC", "nuw G_TRUNC"),
                    self.target.replace("G_MERGE_VALUES", "G_OR")):
            self.assertEqual(self.project(self.source, bad)["status"], "PENDING")
        swapped = self.source.replace("ret %l, %h", "ret %h, %l")
        self.assertEqual(self.project(swapped, self.target)["status"], "PENDING")


class LeadingChecks(unittest.TestCase):
    def test_ir_checks_before_definition(self):
        base = ("; RUN: llc -global-isel %s | FileCheck %s --check-prefix=GI\n"
                "define void @a() { ret void }\n; GI-LABEL: b:\n; GI: mov\n"
                "define void @b() { ret void }\ndefine void @c() { ret void }\n")
        for text, expected in ((base, {"b"}), (base.replace("b:", "a:"), set()),
                               (base.replace("GI: mov", "OTHER: mov"), set())):
            index = live_ir.module_index(text)
            self.assertEqual(set(live_pr.leading_checks(text, index, {4})), expected)
        for text, patch in ((base, "@@ -3 +3,2 @@\n ; GI-LABEL: b:\n+; GI: mov"),
                            (base.replace("; GI: mov\n", ""), "@@ -3,2 +3 @@\n ; GI-LABEL: b:\n-; GI: mov")):
            changed, _ = live_pr.ir_selection(dict(status="modified", patch=patch, additions=int(text == base), deletions=int(text != base)), text)
            self.assertEqual(set(live_ir.functions(text, changed)), {"b"})


class BFloatPacking(unittest.TestCase):
    def test_concat_is_a_representation_operation(self):
        body = """%s:_(<4 x i32>) = G_ADD %x, %y
%t:_(<4 x i16>) = G_TRUNC %s
%b:_(<4 x bf16>) = G_BITCAST %t
%v:_(<8 x bf16>) = G_CONCAT_VECTORS %b, %b
ret %v
"""
        header = "inputs %x:_(<4 x i32>), %y:_(<4 x i32>)\n"
        mir.read_rewrite(header + body + "=>\n" + body)
        for op in ("G_FADD", "G_ADD"):
            bad = body.replace("ret %v", f"%z:_(<8 x bf16>) = {op} %v, %v\nret %z")
            with self.assertRaises(ValueError):
                mir.read_rewrite(header + body + "=>\n" + bad)


class ClassPredicate(unittest.TestCase):
    def test_observe_only_class_bit(self):
        text = """inputs %x:_(f32)
%p:_(i1) = nofpexcept G_IS_FPCLASS %x(f32), 96
%out:_(i32) = G_ANYEXT %p(i1)
ret %out
=>
%i:_(i32) = G_BITCAST %x(f32)
%z:_(i32) = G_CONSTANT i32 0
%cmp:_(i32) = G_ICMP intpred(eq), %i, %z
ret %cmp
"""
        for t in (text, text.replace("ret %cmp", "ret %i"), text.replace("G_ANYEXT", "G_SEXT"),
                  text.replace("nofpexcept", "nnan")):
            row = dict(obligation=t, boundary={}, status="PENDING")
            live_pr.live_slices.class_predicate(row)
            if t == text:
                self.assertEqual(row["status"], "SLICE_PENDING")
                self.assertEqual(row["boundary"]["classMask"], 96)
                self.assertIn("i32 2147483647", row["obligation"])
                mir.read_rewrite(row["obligation"])
            else:
                self.assertEqual(row["obligation"], t)


class ValueTracking(unittest.TestCase):
    def test_print_pass_is_diagnostic_only(self):
        cmd = 'llc -mtriple aarch64 -passes="print<gisel-value-tracking>" %s -filetype=null 2>&1 | FileCheck %s'
        def read(command):
            row, = live_pr.analyze(FILE, "# RUN: " + command, None, None)
            return row
        self.assertEqual(read(cmd)["status"], "SKIPPED")
        self.assertFalse(read(cmd)["functions"])
        for bad in (cmd.replace("2>&1", ""), cmd.replace("null", "obj"),
                    cmd.replace("2>&1", "-o other 2>&1"), cmd.replace("aarch64", "unknown")):
            self.assertEqual(read(bad)["status"], "UNSUPPORTED")

    def test_tracking_preserves_target_argv(self):
        import live_checks
        cmd = 'llc -mtriple aarch64 -passes="print<gisel-value-tracking>" %s -filetype=null 2>&1 | FileCheck %s'
        text = "# RUN: " + cmd
        with patch.object(live_checks, "diagnostic_test") as run:
            report = dict(patchedTree="head", _tools={"head": {"AArch64": {}, "FileCheck": {}}})
            row, = live_pr.analyze(FILE, text, None, None, report=report, path=Path("test.mir"))
        self.assertEqual(row["status"], "SKIPPED")
        self.assertEqual(run.call_args.kwargs["snapshot"],
                         ("AArch64", ["-mtriple", "aarch64", "-passes=print<gisel-value-tracking>",
                                      "-filetype=null"], True, False))


class SignedDivision(unittest.TestCase):
    def test_signed_constant_division_proof_and_bad_multiplier(self):
        import proof
        body = """inputs %x:_(s64)
%q:_(s64) = G_SDIV %x, i64 5
ret %q
=>
%hi:_(s64) = G_SMULH %x, i64 7378697629483820647
%a:_(s64) = G_ASHR %hi, i32 1
%b:_(s64) = G_LSHR %a, i32 63
%q:_(s64) = G_ADD %a, %b
ret %q
"""
        def source(text):
            names, dag, layout = mir.read_rewrite(text)
            return proof.proof_source(names, dag, {"semantics": True}, layout)
        good, bad = proof.run_cases([source(body), source(body.replace("3820647", "3820646"))])
        self.assertIsNone(good[1])
        self.assertIsNotNone(bad[1])


class NopObservations(unittest.TestCase):
    def test_virtual_uses_are_ordered(self):
        def project(lines):
            return live_pr.live_slices.virtual_observations(lines, "S_NOP 0, ")

        body = ["bb.0:", "%a:_(s32) = G_IMPLICIT_DEF", "%b:_(s32) = G_FREEZE %a"]
        self.assertEqual(project(body + ["S_NOP 0, implicit %b, implicit %a(s32)"])[-2:],
                         ["$implicit0 = COPY %b(s32)", "$implicit1 = COPY %a(s32)"])
        for bad in ("%a(s64)", "%c", "$vgpr0", "%a, implicit-def %b"):
            with self.assertRaises(ValueError):
                project(body + ["S_NOP 0, implicit " + bad])


    def test_virtual_return_uses(self):
        body = ["bb.0:", "%v:_(<4 x i32>) = COPY $q0"]
        project = live_pr.live_slices.virtual_observations
        result = project(body + ["RET_ReallyLR implicit %v(<4 x i32>)"], "RET_ReallyLR ")
        self.assertEqual(result[-1], "$implicit0 = COPY %v(<4 x i32>)")
        with self.assertRaises(ValueError):
            project(body + ["RET_ReallyLR implicit %v, implicit $q0"], "RET_ReallyLR ")


class FixtureModes(unittest.TestCase):
    def test_nondefault_environment_is_local(self):
        text = """--- |
  define void @flush() denormal_fpenv(float: preservesign) { ret void }
  define void @plain() { ret void }
...
"""
        lines = ["%p:_(i1) = G_FCMP floatpred(oeq), %x, %y"]
        check = live_pr.check_fixture_environment
        with self.assertRaisesRegex(ValueError, "denormal mode"):
            check(text, "flush", "aarch64", lines)
        check(text, "plain", "aarch64", lines)
        check(text, "flush", "aarch64", ["%p:_(i32) = G_ADD %x, %y"])


class DefinedShuffle(unittest.TestCase):
    def test_shared_undef_only(self):
        text = """inputs %x:_(<2 x i16>)
%u:_(i16) = G_IMPLICIT_DEF
%a:_(i16), %b:_(i16) = G_UNMERGE_VALUES %x
%v:_(<2 x i16>) = G_BUILD_VECTOR %a, %u
ret %v
=>
%y:_(<2 x i16>) = G_SHUFFLE_VECTOR %x, %x, shufflemask(0, undef)
ret %y
"""
        for mask in ("0, undef", "undef, 0", "0, 1"):
            row = dict(obligation=text.replace("0, undef", mask), boundary={}, status="PENDING")
            live_pr.live_slices.defined_shuffle_lanes(row)
            if mask == "0, undef":
                self.assertEqual(row["boundary"]["observedLanes"], [0])
                mir.read_rewrite(row["obligation"])
            else:
                self.assertEqual(row["status"], "PENDING")


class MaskSelect(unittest.TestCase):
    def test_pointwise_uniform_compare(self):
        header = "inputs %x:_(<2 x i32>), %y:_(<2 x i32>)\n"
        body = """%c:_(i32) = G_CONSTANT i32 0
%v:_(<2 x i32>) = G_BUILD_VECTOR %c(i32), %c(i32)
%p:_(<2 x i1>) = G_ICMP intpred(sgt), %x, %v
%z:_(<2 x i32>) = G_SELECT %p(<2 x i1>), %y, %x
ret %z
"""
        text = header + body + "=>\n" + body.replace("<2 x i1>", "<2 x i32>")
        row = dict(obligation=text, boundary={})
        live_pr.live_slices.select_masks(row)
        self.assertEqual(row["boundary"]["pointwiseLanes"], 2)
        mir.read_rewrite(row["obligation"])
        mixed = text.replace("%c(i32), %c(i32)", "%c(i32), %x(i32)")
        row = dict(obligation=mixed, boundary={})
        live_pr.live_slices.select_masks(row)
        self.assertEqual(row["obligation"], mixed)

    def test_broadcast_mask_and_pointer_payload(self):
        text = """inputs %x:_(<2 x i64>), %y:_(<2 x i64>), %z:_(i32)
%c:_(i32) = G_CONSTANT i32 0
%p:_(i1) = G_ICMP intpred(eq), %z, %c
%r:_(<2 x i64>) = G_SELECT %p(i1), %x, %y
ret %r
=>
%c:_(i32) = G_CONSTANT i32 0
%p:_(i32) = G_ICMP intpred(eq), %z, %c
%m:_(i32) = G_SEXT_INREG %p, 1
%v:_(<2 x i32>) = G_BUILD_VECTOR %m(i32), %m(i32)
%r:_(<2 x i64>) = G_SELECT %v(<2 x i32>), %x, %y
ret %r
"""
        for ty in ("i64", "p0"):
            with self.subTest(ty=ty):
                row = dict(obligation=text.replace("i64", ty), boundary={})
                live_pr.live_slices.select_masks(row)
                self.assertEqual(row["status"], "SLICE_PENDING")
                self.assertIsNone(row["boundary"]["pointwiseLanes"])
                self.assertEqual(row["boundary"]["integralP0Payload"], ty == "p0")
                self.assertIn("G_TRUNC %v(<2 x i32>)", row["obligation"])
                mir.read_rewrite(row["obligation"])
        other = text.replace("i64", "p0").replace("G_SEXT_INREG %p, 1", "G_ADD %p, %p")
        row = dict(obligation=other, boundary={})
        live_pr.live_slices.select_masks(row)
        self.assertEqual(row, dict(obligation=other, boundary={}))


class ObservationBudget(unittest.TestCase):
    def test_poison_splits_follow_outputs(self):
        import proof
        dag = dict(inputs=[32] * 5, guard=["true"], nodes=[], outputs=[])
        for i in range(4):
            pair = [["in", i, 32], ["in", 4, 32]]
            dag["nodes"].append(["G_ADD", [32], pair])
            dag["outputs"].append([["n", i, 0], ["n", i, 0]])
        self.assertEqual(proof.observation_inputs(dag), [[0, 4], [1, 4], [2, 4], [3, 4]])
        self.assertTrue(proof.observation_scope(dag))
        self.assertFalse(proof.observation_scope(dict(dag, outputs=dag["outputs"] * 5)))
        self.assertFalse(proof.observation_scope(dict(dag, guard=["defined", 32, 0])))

    def test_split_budget_is_local_to_semantics(self):
        import proof
        from family import semantic_scope
        from families import fields
        text = """inputs %p:_(<8 x i64>)
%a:_(<16 x i32>) = G_BITCAST %p
ret %a
=>
%b:_(<16 x i32>) = G_BITCAST %p
%c:_(<8 x i64>) = G_BITCAST %b
%d:_(<16 x i32>) = G_BITCAST %c
ret %d
"""
        _, dag, layout = mir.read_rewrite(text)
        self.assertTrue(proof.observation_scope(dag))
        self.assertFalse(semantic_scope(dag))
        self.assertTrue(fields.candidate(dag, layout))
        self.assertIn("merge_parts (w := 32)", fields.theorem(dag))


class ExplicitExec(unittest.TestCase):
    def test_exec_cannot_be_dropped_as_a_register_constraint(self):
        lines = ["bb.0:", "; CHECK-LABEL: name: f", "; CHECK: SI_IF %0, %bb.1, implicit-def $exec",
                 "%0:sreg_32_xm0_xexec(s1) = COPY $sgpr0", "SI_IF %0, %bb.1, implicit-def $exec"]
        with self.assertRaisesRegex(ValueError, "EXEC dependencies"):
            live_pr.extract("f", lines, "CHECK", arch="amdgcn")


class PointerRoundTrip(unittest.TestCase):
    def test_lds_width_and_nonintegral_layout(self):
        text = """inputs %x:_(s64)
%p:_(p3) = G_INTTOPTR %x
%y:_(s64) = G_PTRTOINT %p
ret %y
=>
ret %x
"""
        for layout in ("", "e-p3:32:32", "e-p3:64:64", "e-p3:32:32-ni:3"):
            row = dict(obligation=text, boundary={})
            live_pr.live_slices.integral_round_trip(row, layout)
            if layout in ("", "e-p3:32:32"):
                self.assertIn("G_TRUNC %x", row["obligation"])
                self.assertIn("G_ZEXT %p", row["obligation"])
                mir.read_rewrite(row["obligation"])
            else:
                self.assertEqual(row["obligation"], text)


class AssemblyAliases(unittest.TestCase):
    def test_riscv_only(self):
        cmd = "llc -mtriple=riscv32 -global-isel -M no-aliases < %s"
        self.assertIn("-M=no-aliases", gisel.options(cmd))
        for bad in (cmd.replace("no-aliases", "other"), cmd + " -M=no-aliases",
                    cmd.replace("riscv32", "arm64")):
            with self.assertRaises(ValueError):
                gisel.options(bad)


class DemandedBits(unittest.TestCase):
    def test_amd_packed_pair_is_expectation_only(self):
        run = ("llc -mtriple=amdgpu9.50-amd-amdhsa -run-pass=amdgpu-postlegalizer-combiner "
               "-amdgpupostlegalizercombiner-only-enable-rule=simplify_demanded_bits,intrinsic_demanded_bits "
               "%s -o - | FileCheck %s")
        self.assertFalse(live_pr.pipeline(run)[-1])
        with self.assertRaises(ValueError):
            gisel.options(run.replace(" -o -", ""), mir=True)
        for bad in (run.replace("only-enable", "disable"), run.replace("intrinsic_", "other_")):
            with self.assertRaises(ValueError):
                live_pr.pipeline(bad)

    def test_pair_requires_explicit_target(self):
        run = ("llc -run-pass=amdgpu-postlegalizer-combiner "
               "-amdgpupostlegalizercombiner-only-enable-rule=simplify_demanded_bits,intrinsic_demanded_bits "
               "%s -o - | FileCheck %s")
        with self.assertRaisesRegex(ValueError, "explicit AMDGPU triple"):
            live_pr.pipeline(run, 'target triple = "amdgcn-amd-amdhsa"')


class FallbackDiagnostics(unittest.TestCase):
    def test_named_fallback(self):
        text = """; RUN: llc -global-isel %s | FileCheck %s --check-prefixes=GI,ALL
; GI-NEXT: warning: Instruction selection used fallback path for second
; OFF: warning: Instruction selection used fallback path for first
; GI: warning: Instruction selection used fallback path for absent
define void @first() { ret void }
define void @second() { ret void }
"""
        owners = live_pr.leading_checks(text, live_ir.module_index(text), {2, 3, 4})
        self.assertEqual(list(owners), ["second"])


class DebugRecords(unittest.TestCase):
    def test_dbg_value_preserves_attribute_references(self):
        text = """define i32 @f(i32 %x) #0 {
  #dbg_value(i32 %x, !9, !DIExpression(), !11)
  ret i32 %x
}
attributes #0 = { nounwind }
"""
        index = live_ir.module_index(text)
        self.assertIn("!9", index.attachments["f"])
        self.assertIn("nounwind", str(index.resolved["f"]))
        for bad in (text.replace("dbg_value", "unknown"), text.replace("#0 {", "#2 {")):
            with self.assertRaises(ValueError):
                live_ir.module_index(bad)


class OverflowOutputs(unittest.TestCase):
    def test_last_write_is_observed(self):
        src = ["bb.0:", "%a:_(i32) = COPY $w0", "%b:_(i32) = COPY $w1",
               "%x:_(i32), %flag:_(i1) = G_UMULO %a, %b", "$w0 = COPY %x(i32)",
               "%z:_(i32) = G_ANYEXT %flag(i1)", "$w0 = COPY %z(i32)", "RET_ReallyLR implicit $w0"]
        dst = src[:3] + ["%x:_(i32) = G_MUL %a, %b", "%z:_(i32) = G_ICMP intpred(ne), %a, %b",
                         src[4], *src[-2:]]
        a, b = live_pr.live_slices.overflow_return(src, dst)
        self.assertIn("COPY %flag(i1)", a[-1])
        self.assertIn("G_TRUNC %z(i32)", b[-2])
        with self.assertRaises(ValueError):
            live_pr.live_slices.overflow_return(src[:5] + ["%r:_(i32) = COPY $w0"] + src[5:], dst)


class LoweringProofs(unittest.TestCase):
    """Check actual Lean goals. A pattern match alone must not certify the rewrite."""

    def check_pair(self, good, bad):
        import proof

        def source(text):
            names, dag, layout = mir.read_rewrite(text)
            return proof.proof_source(names, dag, {"semantics": True}, layout)

        success, failed = proof.run_cases([source(good), source(bad)])
        self.assertIsNone(success[1], success)
        self.assertIsNotNone(failed[1], failed)

    def test_signed_remainder_correction(self):
        text = """inputs %x:_(i64)
%r:_(i64) = G_SREM %x, i64 5
ret %r
=>
%hi:_(i64) = G_SMULH %x, i64 7378697629483820647
%a:_(i64) = G_ASHR %hi, i32 1
%b:_(i64) = G_LSHR %a, i32 63
%q:_(i64) = G_ADD %a, %b
%p:_(i64) = G_MUL %q, i64 -5
%r:_(i64) = G_ADD %x, %p
ret %r
"""
        self.check_pair(text, text.replace("i64 -5", "i64 -4"))

    def test_signed_high_product(self):
        text = """inputs %x:_(i32), %y:_(i32)
%hi:_(i32) = G_SMULH %x, %y
ret %hi
=>
%wide:_(i64) = G_SMULL %x(i32), %y
%top:_(i64) = G_ASHR %wide, i64 32
%hi:_(i32) = G_TRUNC %top(i64)
ret %hi
"""
        self.check_pair(text, text.replace("i64 32", "i64 31"))

    def test_signed_overflow_from_high_word(self):
        text = """inputs %x:_(i32), %y:_(i32)
%p:_(i32), %o:_(i1) = G_SMULO %x, %y
ret %o
=>
%wide:_(i64) = G_SMULL %x(i32), %y
%top:_(i64) = G_ASHR %wide, i64 32
%hi:_(i32) = G_TRUNC %top(i64)
%lo:_(i32) = G_MUL %x, %y
%sign:_(i32) = G_ASHR %lo, i64 31
%o:_(i1) = G_ICMP intpred(ne), %hi, %sign
ret %o
"""
        self.check_pair(text, text.replace("i64 31", "i64 30"))

    def test_unsigned_overflow_from_high_word(self):
        text = """inputs %x:_(i32), %y:_(i32)
%p:_(i32), %o:_(i1) = G_UMULO %x, %y
ret %o
=>
%wide:_(i64) = G_UMULL %x(i32), %y
%top:_(i64) = G_LSHR %wide, i64 32
%hi:_(i32) = G_TRUNC %top(i64)
%o:_(i1) = G_ICMP intpred(ne), %hi, i32 0
ret %o
"""
        self.check_pair(text, text.replace("i32 0", "i32 1"))

    def test_unsigned_overflow_with_24_bit_mask(self):
        text = """inputs %x:_(i32), %y:_(i32)
%a:_(i24) = G_TRUNC %x
%b:_(i24) = G_TRUNC %y
%p:_(i24), %o:_(i1) = G_UMULO %a, %b
ret %o
=>
%a:_(i32) = G_AND %x, i32 16777215
%b:_(i32) = G_AND %y, i32 16777215
%wide:_(i64) = G_UMULL %a(i32), %b
%top:_(i64) = G_LSHR %wide, i64 32
%hi:_(i32) = G_TRUNC %top(i64)
%lo:_(i32) = G_MUL %a, %b
%a1:_(i1) = G_ICMP intpred(ne), %hi, i32 0
%low24:_(i32) = G_AND %lo, i32 16777215
%b1:_(i1) = G_ICMP intpred(ne), %lo, %low24
%o:_(i1) = G_OR %a1, %b1
ret %o
"""
        self.check_pair(text, text.replace("16777215", "16777214"))

    def test_separate_poison_cases_per_observation(self):
        text = """inputs %x:_(<4 x i32>), %y:_(<4 x i32>)
%z:_(<4 x i32>) = G_ADD %x, %y
ret %z
=>
%z:_(<4 x i32>) = G_ADD %y, %x
ret %z
"""
        self.check_pair(text, text.replace("G_ADD %y, %x", "G_ADD %x, %x"))


def closed_observation(text, expression, prefix=""):
    """Define the fixture on both sides and check the unique empty assignment."""
    header, body = text.split("\n", 1)
    definition = prefix + header.removeprefix("inputs ") + " = " + expression + "\n"
    source, target = body.split("\n=>\n")
    _, dag, _ = mir.read_rewrite(definition + source + "\n=>\n" + definition + target)
    return evaluate_row(dag, [])


class PoisonPacking(unittest.TestCase):
    def check_lane(self, text, lanes):
        names, dag, _ = mir.read_rewrite(text)
        self.assertEqual(names, [f"%x[{i}]" for i in range(lanes)])
        self.assertEqual(dag["inputs"], [16] * lanes)
        tail = ", i16 0" * (lanes - 1)
        self.assertTrue(closed_observation(text, "G_BUILD_VECTOR i16 0" + tail)["refines"])
        row = closed_observation(text, "G_BUILD_VECTOR %bad" + tail, "%bad:_(i16) = G_SHL i16 0, i16 16\n")
        self.assertFalse(row["refines"])
        self.assertEqual(row["outputs"][1], ["0000", "poison"])

    def test_shuffle_v2s16_scalar_pack(self):
        self.check_lane("""inputs %x:_(<2 x s16>)
%a:_(<2 x s16>) = G_SHUFFLE_VECTOR %x, %x, shufflemask(0, 1)
ret %a
=>
%w:_(s32) = G_BITCAST %x(<2 x s16>)
%lo:_(s32) = G_AND %w, i32 65535
%hi:_(s32) = G_AND %w, i32 -65536
%z:_(s32) = G_OR %lo, %hi
%b:_(<2 x s16>) = G_BITCAST %z(s32)
ret %b
""", 2)

    def test_keep_low_v4i16(self):
        self.check_lane("""inputs %x:_(<4 x i16>)
%m:_(<4 x i16>) = G_BUILD_VECTOR i16 -1, i16 -1, i16 0, i16 0
%y:_(<4 x i16>) = G_AND %x, %m
ret %y
=>
%w:_(<2 x i32>) = G_BITCAST %x(<4 x i16>)
%lo:_(i32), %hi:_(i32) = G_UNMERGE_VALUES %w
%v:_(<2 x i32>) = G_BUILD_VECTOR %lo, i32 0
%y:_(<4 x i16>) = G_BITCAST %v(<2 x i32>)
ret %y
""", 4)


class PayloadCases(unittest.TestCase):
    def test_masked_shift_packing_keeps_only_the_defined_bit(self):
        words = live_pr.live_slices.routed_words
        lines = ["%c:_(i64) = G_CONSTANT i64 1", "%bit:_(i64) = G_AND %b, %c",
                 "%u:_(i64) = G_IMPLICIT_DEF", "%upper:_(i64) = G_SHL %u, %c(i64)",
                 "%r:_(i64) = G_OR %bit, %upper", "ret %a, %r"]
        self.assertEqual(words(lines, ["%a", "%b"], 1), ("%a", "%b"))
        for bad in (lines[:-2] + ["%r:_(i64) = G_OR %bit, %u", lines[-1]],
                    [s.replace("i64 1", "i64 64") for s in lines]):
            with self.assertRaises(ValueError):
                words(bad, ["%a", "%b"], 1)
        with self.assertRaises(ValueError):
            words(lines, ["%a", "%b"], 2)

    def test_bfloat_integer_producers(self):
        body = """%sh:_(<4 x i32>) = G_SPLAT_VECTOR i32 16
%t:_(<4 x i32>) = G_LSHR %x, %sh
%b:_(<4 x i16>) = G_TRUNC %t
%v:_(<4 x bf16>) = G_BITCAST %b
ret %v
"""
        mir.read_rewrite("inputs %x:_(<4 x i32>)\n" + body + "=>\n" + body)

    def test_vector_lds_and_scalar_global(self):
        for ty, ptr, width in (("<2 x s64>", "<2 x p3>", "<2 x s32>"), ("s128", "p1", "s64")):
            text = (f"inputs %x:_({ty})\n%p:_({ptr}) = G_INTTOPTR %x\n"
                    f"%y:_({ty}) = G_PTRTOINT %p\nret %y\n=>\nret %x\n")
            row = dict(obligation=text, boundary={})
            live_pr.live_slices.integral_round_trip(row, "")
            self.assertIn(f"%p:_({width}) = G_TRUNC %x", row["obligation"])
            mir.read_rewrite(row["obligation"])

    def test_nan_normal_and_signed_zero_predicates(self):
        for mask, bits, expected in ((3, "7f800000", 0), (3, "7f800001", 1),
                                     (264, "007fffff", 0), (264, "00800000", 1),
                                     (264, "7f800000", 0), (96, "8000000000000000", 1),
                                     (96, "0000000000000001", 0)):
            w = len(bits) * 4
            text = (f"inputs %x:_(f{w})\n%p:_(i1) = nofpexcept G_IS_FPCLASS %x(f{w}), {mask}\n"
                    f"%e:_(i{w}) = G_ANYEXT %p(i1)\nret %e\n=>\n"
                    f"%i:_(i{w}) = G_BITCAST %x(f{w})\n"
                    f"%cmp:_(i32) = G_ICMP intpred(eq), %i, i{w} 0\n")
            text += "ret %cmp\n" if w == 32 else "%out:_(i64) = G_ANYEXT %cmp(i32)\nret %out\n"
            row = dict(obligation=text, boundary={})
            live_pr.live_slices.class_predicate(row)
            names, dag, _ = mir.read_rewrite(row["obligation"])
            self.assertEqual((names, dag["inputs"]), (["%x"], [w]))
            literal = f"%bits:_(i{w}) = G_CONSTANT i{w} {int(bits, 16)}\n"
            result = closed_observation(row["obligation"], f"G_BITCAST %bits(i{w})", literal)
            self.assertEqual(result["outputs"][0][0], str(expected))
