"""Small adversarial fixtures for history, compiler diagnostics and typed slices."""
import contextlib
import difflib
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from tests.test_live_pr import gisel, live_ir, live_pr, mir
import live_checks
import live_slices
from families.arithmetic import masked_bits
from symbolic_bits import Circuit, bits, value
from symbolic_ops import operation, Value


class SnapshotTests(unittest.TestCase):
    def snapshot(self, **extra):
        path = "llvm/lib/CodeGen/GlobalISel/T.cpp"
        report = dict(pr=1, base="b"*40, head="c"*40, main="a"*40, **extra)
        def git(*args):
            if args[0] == "rev-parse":
                return b"d"*40
            if args[0] == "fetch":
                return b""
            self.assertIn("diff", args)
            if "--name-only" in args:
                return (path + "\0").encode()
            return b"diff --git a/T b/T\nindex 1..2\n@@ -1 +1 @@\n-a\n+b\n"
        with tempfile.TemporaryDirectory() as root, patch.object(live_pr, "git", git), \
                patch.object(live_pr, "fetch_lock", contextlib.nullcontext), \
                patch.object(gisel, "github", return_value={"merge_base_commit": {"sha": "e"*40}}):
            rows = live_pr.apply_patch(report, [dict(filename=path, status="modified")], Path(root))
            self.assertEqual(rows[0]["deletions"], 1)
        return report

    def test_merge_parent(self):
        result = self.snapshot(mergeCommit="f"*40)
        self.assertEqual((result["main"], result["patchedTree"]), ("d"*40, "f"*40))
        self.assertEqual(result["currentMain"], "a"*40)

    def test_stack_uses_pinned_ancestor(self):
        result = self.snapshot(baseRef="feature")
        self.assertEqual((result["main"], result["patchedTree"]), ("e"*40, "c"*40))

    def test_merge_metadata_drift(self):
        first = dict(base=dict(sha="a"*40), head=dict(sha="b"*40), merged=True, changed_files=0,
                     merge_commit_sha="c"*40)
        with patch.object(gisel, "github", side_effect=[first, dict(first, merge_commit_sha="d"*40)]):
            with self.assertRaisesRegex(ValueError, "merge metadata"):
                gisel.pr_files("1", {})

    def test_shared_test_not_same_compiler(self):
        def run():
            return dict(file="a.ll", input="digest", functions={})
        a, b = dict(pr=2, base="head", runs=[run()]), dict(pr=1, head="head", runs=[run()])
        inv = live_checks.link_reports([a, b])
        self.assertEqual((inv["uniqueInputs"], a["basePR"], b["runs"][0]["sharedInputWith"]), (1, 1, 2))

    def test_tool_digest(self):
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            live_ir.trusted_tool(dict(_tools={"rev": {"RISCV": dict(path=str(Path(__file__).resolve()),
                                                                      sha256="0"*64)}}), "rev", "RISCV")

    def test_unchanged_undefined_attributes(self):
        for attrs in ("declare void @ext() #3\n", ""):
            a = attrs + "define i32 @f() #0 {\n ret i32 1\n}\n"
            b = a.replace("ret i32 1", "ret i32 2")
            diff = "".join(list(difflib.unified_diff(a.splitlines(True), b.splitlines(True)))[2:])
            changed, _ = live_pr.ir_selection(dict(status="modified", patch=diff, additions=1, deletions=1), b)
            self.assertIn(2 + bool(attrs), changed)

    def test_literal_pipeline(self):
        cmd = ("llc -passes='require<libcall-lowering-info>,function(machine-function("
               "aarch64-O0-prelegalizer-combiner))' -mtriple=aarch64 <%s -o -")
        flags = gisel.options(cmd, mir=True, expectation=True)
        self.assertIn("require<libcall-lowering-info>", gisel.llc_tokens(cmd)[1])
        self.assertIn("-passes=aarch64-O0-prelegalizer-combiner", flags)
        for bad in (cmd.replace("require", "load"), cmd.replace("aarch64 -", "x86 -"),
                    cmd.replace("aarch64 <", "x86 <"), cmd + " -load=file"):
            if bad != cmd:
                with self.assertRaises(ValueError):
                    gisel.options(bad, mir=True, expectation=True)

    def test_only_diagnostic_changes(self):
        f = dict(status="modified", patch="+  DBG_VALUE %4, $noreg, !58\n+  !58 = !DILocalVariable(x)")
        self.assertEqual(live_checks.non_value(f, ""), "debug metadata only")
        self.assertIsNone(live_checks.non_value(dict(f, patch=f["patch"] + "\n-  %1 = G_ADD %x, %y"), ""))
        f["patch"] = "+# DEBUG-NEXT: opcode"
        self.assertIsNone(live_checks.non_value(f, ""))
        self.assertTrue(live_checks.non_value(f, "-debug-only=legalizer-info -verbose-gisel-verify-legalizer-info"))

    def test_skipped_unit_test_cannot_pass(self):
        item = dict(filename="Test.cpp", patch="+TEST_F(AArch64GISelMITest, Lower) {")
        with tempfile.TemporaryDirectory() as root, patch.object(live_ir, "trusted_tool", return_value=dict(path="bin")), \
                patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, b"[  SKIPPED ]", b"")):
            r = dict(_tools={}, runs=[], pr=1, patchedTree="rev")
            self.assertTrue(live_checks.unit_tests(item, r, Path(root)))
            self.assertEqual(r["runs"][0]["status"], "TOOL_ERROR")

    def test_debug_regression_cannot_run_arbitrary_pipeline(self):
        report = dict(patchedTree="rev", _tools={"rev": {"FileCheck": {}}})
        old = "llc -global-isel=1 -O0 -run-pass=aarch64-O0-prelegalizer-combiner %s -o -"
        run = dict(reason="debug metadata only", status="SKIPPED",
                   command=old + " | FileCheck %s --check-prefix=CHECK")
        output = subprocess.CompletedProcess([], 0, b"ok", b"")
        with patch.object(live_ir, "trusted_tool", return_value=dict(path="/tool")), \
                patch.object(subprocess, "run", return_value=output) as invoke:
            live_checks.diagnostic_test(report, run, Path("/test.mir"))
            self.assertEqual((invoke.call_count, run["status"], run["regression"]), (2, "SKIPPED", "PASSED"))
            invalid = dict(run, command=run["command"].replace("-O0", "-O0 -extra"))
            live_checks.diagnostic_test(report, invalid, Path("/test.mir"))
            self.assertEqual((invoke.call_count, invalid["status"]), (2, "TOOL_ERROR"))

    def test_zero_field_is_old_diagnostic(self):
        code = ["%w:_(i32) = G_CONSTANT i32 0", "%r:_(i32) = G_UBFX %x, %s(i32), %w"]
        self.assertIn("zero width", live_checks.invalid_field(code))
        comp = dict(oldDiagnostic=live_checks.invalid_field(code), inputToNew=dict(status="NO_GMIR_CHANGE"))
        run = dict(file="t.mir", functions=dict(f=dict(status="NO_GMIR_CHANGE", compilerComparison=comp)))
        report = dict(pr=1, runs=[run, run])
        self.assertEqual(len(live_checks.link_reports([report])["preventedRewrites"]), 1)
        self.assertFalse(any(row["status"] == "PROVED" for row in live_pr.collect(report)))


class Slices(unittest.TestCase):
    def test_maximum_expectation_keeps_nan_inputs(self):
        text = """# RUN: llc -mtriple=aarch64 -run-pass=aarch64-prelegalizer-combiner %s -o - | FileCheck %s
---
name: maximum
body: |
  bb.0:
    ; CHECK-LABEL: name: maximum
    ; CHECK: bb.0:
    ; CHECK-NEXT: %0:_(f32) = COPY $s0
    ; CHECK-NEXT: %1:_(f32) = G_FCONSTANT float 0.0
    ; CHECK-NEXT: %2:_(f32) = G_FMAXIMUM %0, %1
    ; CHECK-NEXT: $s0 = COPY %2(f32)
    ; CHECK-NEXT: RET_ReallyLR implicit $s0
    %0:_(f32) = COPY $s0
    %1:_(f32) = G_FCONSTANT float 0.0
    %2:_(i1) = G_FCMP floatpred(ole), %0, %1
    %3:_(f32) = G_SELECT %2, %1, %0
    $s0 = COPY %3(f32)
    RET_ReallyLR implicit $s0
...
"""
        run, = live_pr.analyze(dict(filename="f.mir", status="added"), text, None, {})
        row = run["functions"]["maximum"]
        self.assertTrue(row.get("obligation", "").startswith("fp32 ieee\n"), row)
        self.assertIn("G_FCMP floatpred(ole)", row["obligation"])
        self.assertIn("G_FMAXIMUM", row["obligation"])

    def test_signed_zeros(self):
        pre = ["bb.0:", "%x:_(f32) = COPY $s0", "%z:_(f32) = G_FCONSTANT float 0.000000e+00"]
        post = ["$s0 = COPY %v(f32)", "RET_ReallyLR implicit $s0"]
        old = pre + ["%c:_(i1) = G_FCMP floatpred(olt), %x, %z", "%v:_(f32) = G_SELECT %c, %z, %x"] + post
        new = pre + ["%v:_(f32) = G_FMAXIMUM %x, %z"] + post
        limited = live_pr.local_comparison(old, new, None, {}, "e", "aarch64")
        self.assertEqual(limited["boundary"]["inputBits"], [0, 2**31])
        _, scope = live_slices.signed_zero(old, new)
        self.assertEqual(scope["beforeBits"], (0, 2**31))
        self.assertEqual(scope["afterBits"], (0, 0))
        old[4] = old[4].replace("G_SELECT", "nsz G_SELECT")
        _, scope = live_slices.signed_zero(old, new)
        self.assertEqual(scope["beforeBits"], scope["afterBits"])
        with self.assertRaises(ValueError):
            live_slices.signed_zero(old, new[:-1] + ["RET_ReallyLR implicit $s1"])

    def test_rvv_vl_and_lane(self):
        src = ["bb.0:", "%x:_(i32) = COPY $x10", "%v:_(<vscale x 2 x i32>) = G_IMPLICIT_DEF",
               "%n:_(i32) = G_CONSTANT i32 -1",
               "%b:_(<vscale x 2 x i32>) = G_VMV_S_X_VL %v, %x(i32), %n(i32)",
               "%y:_(i32) = G_VMV_X_S %b(<vscale x 2 x i32>)",
               "%s:_(<vscale x 2 x i32>) = G_SPLAT_VECTOR %y(i32)"]
        dst = src[:2] + [src[-1].replace("%y", "%x")]
        text, _ = live_slices.riscv_splat(src, dst, "riscv32")
        self.assertIn("G_INSERT_VECTOR_ELT", text)
        src[3] = src[3].replace("-1", "0")
        with self.assertRaises(ValueError):
            live_slices.riscv_splat(src, dst, "riscv32")

    def test_frame_cast(self):
        a = ["%p:_(p0) = G_FRAME_INDEX %stack.0", "%v:_(s64) = G_PTRTOINT %p(p0)",
             "$x10 = COPY %v(s64)", "PseudoCALL @foo, implicit $x10"]
        b = [s.replace("s64", "i64") for s in a]
        self.assertIn("G_PTRTOINT", live_slices.call_argument(a, b, "e")[0])
        b[0] = b[0].replace(".0", ".1")
        with self.assertRaises(ValueError):
            live_slices.call_argument(a, b, "e")

    def test_pointer_payload(self):
        start = ["bb.0:", "liveins: $vgpr0_vgpr1, $vgpr2_vgpr3", "%a:_(p1) = COPY $vgpr0_vgpr1",
                 "%b:_(p1) = COPY $vgpr2_vgpr3"]
        a = start + ["%v:_(<2 x p1>) = G_LOAD %a(p1) :: (load (<2 x p1>), addrspace 1)",
                     "G_STORE %v(<2 x p1>), %b(p1) :: (store (<2 x p1>), addrspace 1)", "S_ENDPGM 0"]
        b = [s.replace("2 x p1", "4 x i32") for s in a]
        self.assertEqual(live_slices.pointer_payload(a, b, "e-p1:64:64")[1]["storedBytes"], 16)
        for layout in ("E-p1:64:64", "e-p1:32:32", "e-p1:64:64-ni:1"):
            with self.assertRaises(ValueError):
                live_slices.pointer_payload(a, b, layout)

    def test_contracted_subtraction(self):
        pre = ["bb.0:", "%x:_(f32) = COPY $vgpr0", "%y:_(f32) = COPY $vgpr1", "%z:_(f32) = COPY $vgpr2"]
        post = ["$vgpr0 = COPY %r(f32)", "SI_RETURN implicit $vgpr0"]
        old = pre + ["%m:_(f32) = contract G_FMUL %x, %y", "%a:_(f32) = G_FABS %m",
                     "%r:_(f32) = contract G_FSUB %z, %a"] + post
        new = pre + ["%a:_(f32) = G_FABS %x", "%b:_(f32) = G_FABS %y", "%c:_(f32) = G_FNEG %a",
                     "%r:_(f32) = contract G_FMA %c, %b, %z"] + post
        text, boundary = live_slices.contraction_signs(old, new)
        self.assertIn("signs only", boundary["scope"])
        self.assertIn("G_XOR %s0, i1 1", text)
        mir.read_rewrite(text)
        wrong = [s.replace("FMA %c", "FMA %a") for s in new]
        self.assertNotEqual(live_slices.contraction_signs(old, wrong)[0], text)
        for source in ([s.replace("contract G_FMUL", "G_FMUL") for s in old],
                       [s.replace("contract G_FSUB", "G_FSUB") for s in old],
                       [s.replace("COPY $vgpr1", "COPY $vgpr4") for s in old]):
            with self.assertRaises(ValueError):
                live_slices.contraction_signs(source, new)

    def test_fmad_and_negated_addend(self):
        pre = ["bb.0:", "%x:_(f64) = COPY $vgpr0_vgpr1", "%y:_(f64) = COPY $vgpr2_vgpr3",
               "%z:_(f64) = COPY $vgpr4_vgpr5"]
        post = ["$vgpr0_vgpr1 = COPY %r(f64)", "SI_RETURN implicit $vgpr0_vgpr1"]
        old = pre + ["%m:_(f64) = G_FMUL %x, %y", "%a:_(f64) = G_FABS %m",
                     "%n:_(f64) = G_FNEG %z", "%r:_(f64) = G_FADD %a, %n"] + post
        new = pre + ["%a:_(f64) = G_FABS %x", "%b:_(f64) = G_FABS %y", "%c:_(f64) = G_FNEG %z",
                     "%r:_(f64) = G_FMAD %a, %b, %c"] + post
        text, boundary = live_slices.contraction_signs(old, new)
        self.assertTrue(boundary["negatedAddend"])
        self.assertIn("ret %abs, %minus", text)
        mir.read_rewrite(text)
        with self.assertRaises(ValueError):
            live_slices.contraction_signs(old, [s.replace("FMAD", "FMA") for s in new])

    def test_bf16_sign_promotion(self):
        pre = ["bb.0:", "liveins: $vgpr0, $vgpr1, $vgpr2"]
        for i in range(3):
            pre += [f"%r{i}:_(i32) = COPY $vgpr{i}", f"%{i}:_(bf16) = G_TRUNC %r{i}(i32)"]
        post = ["%out:_(i32) = G_ANYEXT %r(bf16)", "$vgpr0 = COPY %out(i32)", "SI_RETURN implicit $vgpr0"]
        old = pre + ["%m:_(bf16) = contract G_FMUL %0, %1", "%a:_(bf16) = G_FABS %m",
                     "%r:_(bf16) = contract G_FADD %a, %2"] + post
        signs = ["%a:_(bf16) = G_FABS %0", "%b:_(bf16) = G_FABS %1"]
        wide = pre[:-1] + signs + ["%shift:_(i32) = G_CONSTANT i32 16"]
        for src in ("a", "b"):
            wide += [f"%e{src}:_(i32) = G_ANYEXT %{src}(bf16)",
                     f"%s{src}:_(i32) = G_SHL %e{src}, %shift(i32)",
                     f"%p{src}:_(f32) = G_BITCAST %s{src}(i32)"]
        wide += ["%sc:_(i32) = G_SHL %r2, %shift(i32)", "%pc:_(f32) = G_BITCAST %sc(i32)",
                 "%sum:_(f32) = contract G_FMA %pa, %pb, %pc", "%r:_(bf16) = G_FPTRUNC %sum(f32)"] + post
        packed = pre + signs + ["%u:_(bf16) = G_IMPLICIT_DEF"]
        for src in ("a", "b", "2"):
            packed.append(f"%p{src}:_(<2 x bf16>) = G_BUILD_VECTOR %{src}(bf16), %u(bf16)")
        packed += ["%sum:_(<2 x bf16>) = contract G_FMA %pa, %pb, %p2",
                   "%r:_(bf16), %hi:_(bf16) = G_UNMERGE_VALUES %sum(<2 x bf16>)"] + post
        wide_text, boundary = live_slices.bf16_fma_signs(old, wide)
        self.assertEqual(boundary["promotion"], "f32")
        self.assertEqual(wide_text, live_slices.bf16_fma_signs(old, packed)[0])
        for bad in ([s.replace("i32 16", "i32 15") for s in wide],
                    [s.replace("%r2, %shift", "%r1, %shift") for s in wide],
                    [s.replace("%b(bf16), %u", "%u(bf16), %b") for s in packed]):
            with self.assertRaises(ValueError):
                live_slices.bf16_fma_signs(old, bad)

    def test_vector_round_trip(self):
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
        self.assertTrue(fields.candidate(dag, layout))
        self.assertIn("merge_parts (w := 32)", fields.theorem(dag))
        dag["nodes"].append(["G_ADD", [64], [["in", 0, 64]] * 2])
        self.assertFalse(fields.candidate(dag, layout))

    def test_bit_permutation(self):
        for width in (1, 3, 5):
            for x in range(1 << width):
                for mask in range(1 << width):
                    positions = [i for i in range(width) if mask & (1 << i)]
                    for dep, op in enumerate(("G_PEXT", "G_PDEP")):
                        expected = sum(((x >> (i if dep else p)) & 1) << (p if dep else i)
                                       for i, p in enumerate(positions))
                        self.assertEqual(masked_bits(x, mask, dep), expected)
                        args = [Value(bits(width, v)) for v in (x, mask)]
                        result, = operation(Circuit(), op, [width], args)
                        self.assertEqual(value({1}, result.word), expected)

    def test_bit_permutation_lean(self):
        from tests.test_worker import evaluations
        patterns = (0, 1, 0x8000000080000081, 0xAAAAAAAAAAAAAAAA, 0xCCCCCCCCCCCCCCCC,
                    0x0123456789ABCDEF, 2**64 - 1)
        for width in (1, 5, 8, 32, 64):
            mask = 2**width - 1
            def word(x):
                return f"{x & mask:0{(width+3)//4}x}"
            for deposit, op in enumerate(("G_PEXT", "G_PDEP")):
                operands = [["in", i, width] for i in range(2)]
                ref = ["n", 0, 0]
                dag = dict(inputs=[width]*2, guard=["true"], nodes=[[op, [width], operands]], outputs=[[ref, ref]])
                pairs = [(a & mask, b & mask) for a in patterns for b in patterns]
                rows = [[[word(x), word(0), word(0)] for x in pair] for pair in pairs]
                for pos in (0, 1):
                    sample = [arg[:] for arg in rows[-1]]
                    sample[pos][0] = "poison"
                    rows.append(sample)
                expected = [word(masked_bits(a, b, deposit)) for a, b in pairs] + ["poison"] * 2
                for reply, want in zip(evaluations(dag, rows), expected, strict=True):
                    self.assertEqual(reply["outputs"], [[want, want]])

    def test_bit_intrinsic_maps_only_matching_widths(self):
        from slices import lower_instructions
        for op in ("pext", "pdep"):
            code = f"%r:_(i32) = G_INTRINSIC intrinsic(@llvm.{op}), %a(i32), %b(i32)"
            _, expanded = lower_instructions([code], "aarch64")
            self.assertEqual(expanded, ["G_" + op.upper()])
            _, expanded = lower_instructions([code.replace("b(i32)", "b(i16)")], "aarch64")
            self.assertFalse(expanded)
