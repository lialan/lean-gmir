"""Boundary tests for PR extraction and diagnostic replay."""
import difflib
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import gisel
import live_checks
import live_pr
import live_slices
import mir
import reduction_slice
from verify import verify_batch


class Boundaries(unittest.TestCase):
    def test_bank_cuts(self):
        hints = gisel.pass_hints(["llvm/lib/Target/AMDGPU/AMDGPURegBankLegalizeRules.cpp"])
        self.assertEqual(gisel.cuts(["-mtriple=amdgpu9.42"], "", hints), ["amdgpu-reg-bank-select",
                         "after-amdgpu-reg-bank-select", "after-amdgpu-reg-bank-legalize"])
        self.assertEqual(gisel.cuts(["-mtriple=aarch64"], "", hints), ["reg-bank-select"])
        for boundary in ("-stop-after=amdgpu-reg-bank-legalize", "-stop-before=amdgpu-reg-bank-legalize"):
            args = gisel.options(f"llc -global-isel -mtriple=amdgpu9.42 {boundary} %s")
            self.assertEqual(len(gisel.cuts(args, "", hints)), 1)
            with self.assertRaises(ValueError):
                gisel.cuts(["-mtriple=aarch64", boundary], "")
        body = ("---\nname: f\nlegalized: true\nregBankSelected: true\nselected: false\n"
                "failedISel: false\nbody: |\n  bb.0:\n    S_ENDPGM 0\n...")
        for cut in ("amdgpu-reg-bank-legalize", "after-amdgpu-reg-bank-select", "after-amdgpu-reg-bank-legalize"):
            self.assertIsNotNone(gisel.functions(body, cut)["f"])
            self.assertIsNone(gisel.functions(body.replace("Selected: true", "Selected: false"), cut)["f"])

    def test_banked_implicit(self):
        for bank in ("sgpr", "vgpr"):
            for ty in ("i16", "f16"):
                phys = "$" + bank + "0_" + bank + "1"
                src = ["bb.0:", "liveins: " + phys, "%x:_(i64) = COPY " + phys,
                       f"%r:_({ty}) = G_TRUNC %x", "S_ENDPGM 0, implicit %r"]
                dst = [s.replace(":_(", f":{bank}(") for s in src]
                dst[-1] += f"({ty})"
                self.assertEqual(live_pr.amd_bank(src, dst), bank)
                a = live_slices.endpgm_value(src)
                b = live_slices.endpgm_value(list(live_pr.generic_defs(dst, bank, "i64|f16|i16")))
                self.assertEqual(a, b)
                for tail in ("%r(i32)", "%unknown", "%r, implicit %x"):
                    with self.assertRaises(ValueError):
                        live_slices.endpgm_value(src[:-1] + ["S_ENDPGM 0, implicit " + tail])

    def test_negative(self):
        command = ("not llc -global-isel=1 -global-isel-abort=0 -mtriple=amdgpu9.00-mesa-mesa3d "
                   "-filetype=null %s 2>&1 | FileCheck %s")
        report = dict(patchedTree="t", _tools={"t": {"FileCheck": {}}})
        for code, msg, check, passed in [(1, b"error: no libcall", 0, True), (-6, b"error", 0, False),
                                         (0, b"error", 0, False), (1, b"LLVM ERROR: crash", 0, False),
                                         (1, b"error", 1, False)]:
            row = dict(command=command)
            with patch.object(live_checks.live_ir, "trusted_tool", return_value=dict(path="/tool")), \
                    patch.object(subprocess, "run", side_effect=[subprocess.CompletedProcess([], code, msg),
                                 subprocess.CompletedProcess([], check, b"")]) as call:
                live_checks.negative_test(report, row, Path("test.ll"))
            self.assertIn("-filetype=null", call.call_args_list[0].args[0])
            self.assertEqual(row.get("regression") == "PASSED", passed)
            self.assertEqual(row["status"], "SKIPPED" if passed else "TOOL_ERROR")
        with self.assertRaises(ValueError):
            live_checks.negative_flags(command.replace("-filetype=null", "-o data"), False)
        with patch.object(subprocess, "run") as call:
            live_checks.negative_test(report, dict(command=command.replace("not llc", "not --crash llc")),
                                      Path("test.ll"))
            call.assert_not_called()

    def test_rename_anchor(self):
        old = ("---\nname: original\nbody: |\n  bb.0:\n    %x:_(s32) = COPY $vgpr0\n"
               "    %v:_(<2 x s32>) = G_BUILD_VECTOR %x, %x\n    S_NOP 0, implicit %v\n...\n")
        new = old.replace("original", "widened").replace("S_NOP 0, implicit %v", "$vgpr1 = COPY %x")
        for text, names in [(new, set()), (new.replace("G_BUILD_VECTOR", "G_OTHER"), {"original"})]:
            delta = list(difflib.unified_diff(old.splitlines(), text.splitlines(), lineterm=""))[2:]
            item = dict(status="modified", patch="\n".join(delta),
                        additions=sum(x.startswith("+") for x in delta),
                        deletions=sum(x.startswith("-") for x in delta))
            removed = set()
            self.assertIn("widened", live_pr.changed_functions(item, text, removed=removed))
            self.assertEqual(removed, names)

    def test_undefined_mask_and_index(self):
        for op, returns in [("G_EXTRACT_VECTOR_ELT %v, %i", "i8"),
                            ("G_INSERT_VECTOR_ELT %v, %x, %i", "<2 x i8>"),
                            ("G_SHUFFLE_VECTOR %v, %v, shufflemask(1, undef)", "<2 x i8>")]:
            line = f"%r:_({returns}) = {op}\nret %r\n"
            text = "inputs %v:_(<2 x i8>), %i:_(i32), %x:_(i8)\n" + line + "=>\n" + line
            dag = mir.read_rewrite(text)[1]
            from replay import binding
            from tests.test_worker import evaluate
            result = evaluate(dag, [binding(8, 1), binding(8, 2), binding(32, 2), binding(8, 5)])
            expected = ["02", "poison"] if "undef" in op else ["poison"] * (2 if "<2" in returns else 1)
            self.assertEqual(result["outputs"], [[x, x] for x in expected])
            if "undef" in op:
                with self.assertRaises(ValueError):
                    mir.read_rewrite(text.replace("undef", "4"))

    def test_widening(self):
        text = """inputs %i:_(i32), %j:_(i32), %a:_(s64), %b:_(s64)
%v:_(<2 x s64>) = G_BUILD_VECTOR %a, %b
%r:_(s64) = G_EXTRACT_VECTOR_ELT %v, %i
ret %r
=>
%u:_(s64) = G_IMPLICIT_DEF
%v:_(<3 x s64>) = G_BUILD_VECTOR %a, %b, %u
%r:_(s64) = G_EXTRACT_VECTOR_ELT %v, %i
ret %r
"""
        obligations = []
        for operands in ("%a, %b", "%b, %a"):
            row = dict(obligation=text.replace("%a, %b, %u", operands + ", %u"), boundary={})
            live_slices.widened_extract(row)
            self.assertEqual(row["boundary"]["sourceLanes"], 2)
            self.assertTrue(row["obligation"].endswith("ret " + operands + "\n"))
            obligations.append(row["obligation"])
        with tempfile.TemporaryDirectory() as tmp:
            results = verify_batch(Path(tmp), obligations, {})
            self.assertEqual([(r["status"], r["replay"]) for r in results],
                             [("PROVED", "ACCEPTED"), ("REFUTED", "ACCEPTED")])
        row = dict(obligation=text.replace("%v, %i", "%v, %j", 1), boundary={})
        live_slices.widened_extract(row)
        self.assertEqual(row["boundary"], {})

    def test_multi_result(self):
        common = ["bb.0:", "%v:_(<4 x f32>) = COPY $q0",
                  "%a:_(<2 x f32>), %b:_(<2 x f32>) = G_UNMERGE_VALUES %v(<4 x f32>)",
                  "%zero:_(i64) = G_CONSTANT i64 0"]
        end = ["$s0 = COPY %r(f32)", "RET_ReallyLR implicit $s0"]
        left = common + ["%undef:_(<2 x f32>) = G_IMPLICIT_DEF",
                         "%s:_(<2 x f32>) = G_SHUFFLE_VECTOR %b(<2 x f32>), %undef, shufflemask(1, undef)",
                         "%add:_(<2 x f32>) = G_FADD %b, %s",
                         "%r:_(f32) = G_EXTRACT_VECTOR_ELT %add(<2 x f32>), %zero(i64)"] + end
        for x in ("%a", "%b"):
            right = common + ["%one:_(i64) = G_CONSTANT i64 1",
                              f"%x:_(f32) = G_EXTRACT_VECTOR_ELT {x}(<2 x f32>), %zero(i64)",
                              f"%y:_(f32) = G_EXTRACT_VECTOR_ELT {x}(<2 x f32>), %one(i64)",
                              "%r:_(f32) = G_FADD %x, %y"] + end
            rewrite, _ = live_slices.add_lanes(left, right)
            pairs = mir.read_rewrite(rewrite)[1]["outputs"]
            self.assertEqual(all(a == b for a, b in pairs), x == "%b")

    def test_big_endian(self):
        common = ["bb.0:", "%p:_(p0) = COPY $x0", "%x:_(i64) = COPY $x1"]
        left = common + ["%v:_(i80) = G_SEXT %x", "G_STORE %v(i80), %p(p0) :: (store (i80), align 16)",
                         "RET_ReallyLR"]
        right = common + ["%k:_(i64) = G_CONSTANT i64 2", "%q:_(p0) = G_PTR_ADD %p, %k",
                          "%hi:_(i16) = G_TRUNC %x",
                          "G_STORE %x(i64), %q(p0) :: (store (i64) into unknown-address + 2, align 2)",
                          "G_STORE %hi(i16), %p(p0) :: (store (i16), align 16)", "RET_ReallyLR"]
        def compare(lines):
            return live_pr.local_comparison(left, lines, None, {}, "E", "aarch64_be")
        row = compare(right)
        self.assertEqual(row["boundary"]["memory"]["endian"], "big")
        self.assertIn("G_EXTRACT %vv, 72", row["obligation"])
        for old, new in [("align 2", "align 8"), ("+ 2", "+ 3"), ("i64 2", "i64 4")]:
            self.assertEqual(compare([s.replace(old, new) for s in right])["status"], "UNSUPPORTED")

    def test_wide_sum(self):
        for n in (260, 512):
            common = ["bb.0:", "liveins: $x0", "%p:_(p0) = COPY $x0",
                      f"%v:_(<{n} x i8>) = G_LOAD %p(p0) :: (load (<{n} x i8>), align 1)"]
            end = ["$w0 = COPY %r(i32)", "RET_ReallyLR implicit $w0"]
            left = common + [f"%e:_(<{n} x i32>) = G_ZEXT %v",
                             f"%r:_(i32) = G_VECREDUCE_ADD %e(<{n} x i32>)"] + end
            right = common + [f"%e:_(<{n} x i16>) = G_ZEXT %v",
                              "%s:_(i16) = G_VECREDUCE_ADD %e", "%r:_(i32) = G_ZEXT %s"] + end
            row = reduction_slice.compare(left, right)
            self.assertEqual(row["boundary"]["maxSum"], n * 255)
            self.assertIn("G_TRUNC %sum", row["obligation"])
            mir.read_rewrite(row["obligation"])
            with self.assertRaises(ValueError):
                reduction_slice.compare(left, right[:-2] + ["%z:_(i32) = G_ADD %r, %r"] + end)

    def test_uaddlv_lane_coverage(self):
        n = 272
        common = ["bb.0:", "liveins: $x0", "%p:_(p0) = COPY $x0",
                  f"%v:_(<{n} x i8>) = G_LOAD %p(p0) :: (load (<{n} x i8>), align 1)"]
        parts = [f"%p{i}:_(<4 x i8>)" for i in range(n//4)]
        body = common + [", ".join(parts) + " = G_UNMERGE_VALUES %v", "%idx:_(i64) = G_CONSTANT i64 0"]
        acc = "%s0"
        for i in range(n//16):
            refs = ", ".join(f"%p{4*i+j}" for j in range(4))
            body.extend([f"%g{i}:_(<16 x i8>) = G_CONCAT_VECTORS " + refs,
                         f"%u{i}:_(<4 x i32>) = G_UADDLV %g{i}",
                         f"%x{i}:_(i32) = G_EXTRACT_VECTOR_ELT %u{i}, %idx",
                         f"%s{i}:_(i16) = G_TRUNC %x{i}"])
            if i:
                body.append(f"%a{i}:_(i16) = G_ADD {acc}, %s{i}")
                acc = f"%a{i}"
        body.extend([f"%r:_(i32) = G_ZEXT {acc}", "$w0 = COPY %r(i32)", "RET_ReallyLR implicit $w0"])
        self.assertEqual(reduction_slice.summary(body), (n, 16))
        with self.assertRaisesRegex(ValueError, "exactly once"):
            reduction_slice.summary([s.replace("%p0, %p1,", "%p1, %p1,") for s in body])

    def test_isolation(self):
        body = "---\nname: keep\nbody: |\n  bb.0:\n    RET_ReallyLR\n...\n"
        other = body.replace("keep", "drop")

        def compile_fixture(binary, args, path, stage, dest, **kw):
            self.assertEqual(path.read_text(), body)
            return dict(exit=0), {"keep": ["bb.0:"]}

        with tempfile.TemporaryDirectory() as tmp, patch.object(gisel, "compile_side", compile_fixture):
            def check(text):
                return live_checks.isolated_reduction(Path(tmp)/"two.mir", text, "keep",
                                                      dict(path="llc"), [], "stage", Path(tmp)/"out")
            self.assertEqual(check(body + other)[1], ["bb.0:"])
            for bad in (body + body, "--- |\n  define void @f()\n...\n" + body,
                        body.replace("body:", "legalized: true\nbody:")):
                with self.assertRaises(ValueError):
                    check(bad)

    @unittest.skipUnless(sys.platform == "darwin", "Darwin RSS limits")
    def test_compiler_memory_limit(self):
        import region_capture as rc
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(rc.CaptureLimit, "residentBytes"):
            rc.run_llc(["sleep", "1"], Path(tmp)/"out", Path(tmp)/"log",
                       limits=dict(rc.LIMITS, addressSpaceBytes=1))


class BankLegalization(unittest.TestCase):
    layout = "e-p:64:64-p1:64:64-p3:32:32-p4:64:64-ni:7:8:9"
    models = ("maskReturn1", "maskReturn2", "addStore", "mulStore", "widenFreeze", "splitFreeze", "scalarFreeze")

    def bodies(self, kind):
        path = Path(__file__).parent / "mir" / "banks" / (kind + ".mir")
        lines = path.read_text().splitlines()
        pos = lines.index("=>")
        return lines[1:pos], lines[pos+1:]

    def test_downstream_cuts(self):
        paths = ["llvm/lib/Target/AMDGPU/AMDGPULegalizerInfo.cpp"]
        hints = gisel.pass_hints(paths)
        legal = ["legalizer", "after-legalizer"]
        bank = "after-amdgpu-reg-bank-legalize"
        self.assertEqual(gisel.cuts(["-mtriple=amdgpu6.00"], "", hints), legal + [bank])
        self.assertEqual(gisel.cuts(["-mtriple=aarch64"], "", hints), legal)
        self.assertEqual(gisel.cuts(["-mtriple=amdgcn", "-stop-after=legalizer"], "", hints), legal[1:])
        paths.append("llvm/lib/Target/AMDGPU/AMDGPURegBankLegalizeRules.cpp")
        combined = gisel.cuts(["-mtriple=amdgcn"], "", gisel.pass_hints(paths))
        self.assertEqual(combined, legal + [gisel.BANK_SELECT, "after-" + gisel.BANK_SELECT, bank])

    def test_complete_blocks(self):
        texts = []
        for model in self.models:
            left, right = self.bodies(model)
            row = gisel.compare(left, right, None, None, False, self.layout, triple="amdgpu9.42")
            self.assertEqual(row["status"], "SLICE_PENDING", row)
            self.assertEqual(row["boundary"]["model"], model)
            if model.endswith("Freeze"):
                self.assertEqual(row["boundary"]["storedBytes"], 56)
                self.assertEqual(row["boundary"]["extraReadBytes"], 8 if model == "widenFreeze" else 0)
            texts.append(row["obligation"])
        with tempfile.TemporaryDirectory() as folder:
            rows = verify_batch(Path(folder), texts, {}, reverse_diagnostics=True)
        for model, row in zip(self.models, rows, strict=True):
            self.assertEqual((row["status"], row["replay"]), ("PROVED", "ACCEPTED"))
            self.assertEqual(row["forward"]["assumptions"]["model"], model)

    def test_changed_tail_is_not_a_proof(self):
        import bank_legalize
        for model, old, new in [
                ("maskReturn2", "COPY %10(i32)", "COPY %9(i32)"),
                ("maskReturn2", "$sgpr1 = COPY %12", "$sgpr1 = COPY %11"),
                ("maskReturn1", "vgpr(i32)", "sgpr(i32)"),
                ("addStore", "G_TRUNC %25", "G_TRUNC %26"),
                ("addStore", "G_INTTOPTR %24", "G_INTTOPTR %23"),
                ("addStore", "G_STORE %28", "G_STORE %25"),
                ("addStore", "store (i16)", "store (i32)"),
                ("addStore", "i16 1", "i16 2"),
                ("mulStore", "G_FMUL %31, %32", "G_FMUL %32, %31"),
                ("mulStore", "G_ANYEXT %28", "G_ANYEXT %31"),
                ("mulStore", "S_ENDPGM 0", "S_ENDPGM 0, implicit $exec"),
                ("widenFreeze", "G_FREEZE %53", "G_FREEZE %54"),
                ("scalarFreeze", "G_FREEZE %47", "G_FREEZE %48"),
                ("splitFreeze", "G_CONSTANT i64 48", "G_CONSTANT i64 40"),
                ("splitFreeze", "G_BITCAST %120", "G_BITCAST %121"),
                ("splitFreeze", "G_LOAD", "G_SEXTLOAD"),
                ("splitFreeze", "basealign 64", "basealign 128"),
                ("splitFreeze", "G_STORE %53", "G_STORE %51")]:
            with self.subTest(model=model, old=old):
                a, b = self.bodies(model)
                wrong = [line.replace(old, new) for line in b]
                self.assertNotEqual(b, wrong)
                with self.assertRaises(ValueError):
                    bank_legalize.transition(a, wrong, self.layout)
                with self.assertRaises(mir.Unsupported):
                    mir.read_rewrite("\n".join([bank_legalize.HEADER, *a, "=>", *wrong]))
        for kind in self.models:
            a, b = self.bodies(kind)
            for changed in (b[:-1], b + ["S_ENDPGM 0"], b[:3] + b[2:]):
                with self.assertRaises(ValueError):
                    bank_legalize.transition(a, changed, self.layout)
            for layout in ("", "E" + self.layout[1:], self.layout + "-ni:1", self.layout + "-p1:32:32"):
                with self.assertRaises(ValueError):
                    bank_legalize.transition(a, b, layout)

    def test_missing_main_keeps_primary_and_exact_reference(self):
        import live_ir
        before, after = self.bodies("maskReturn2")
        for error in [dict(exit=1, error="no matching rule"),
                      dict(status="TOOL_ERROR", error="timeout")]:
            target = dict(triple="amdgpu9.42", layout=self.layout)
            rows = [(error, {}), (target, {"f": after}), (target, {"f": before})]
            pair = {k: dict(path=k, trustedLocal=True) for k in ("main", "patchedTree")}
            run = dict(target="AMDGPU")
            with patch.object(gisel, "compile_side", side_effect=rows) as compile_side:
                live_ir.compare(run, Path("x.ll"), ["-stop-after=" + gisel.BANK_LEGALIZE],
                                "after-" + gisel.BANK_LEGALIZE, {"f": "define void @f() {}"},
                                pair, dict(pr=1, runs=[]))
            row = run["functions"]["f"]
            self.assertEqual(run["main"], error)
            self.assertEqual(row["status"], "NO_COMPARABLE_GMIR")
            self.assertEqual(row["reference"]["boundary"]["returnWords"], 2)
            self.assertEqual(compile_side.call_args.args[:4], ("patchedTree", [], Path("x.ll"), gisel.BANK_LEGALIZE))
            if "status" in error:
                self.assertEqual(run["status"], "TOOL_ERROR")

    def test_numeric_isolation_keeps_timeout(self):
        import live_ir
        old, new = self.bodies("scalarFreeze")
        pre, _ = self.bodies("widenFreeze")
        pre = [s.replace("i64>", "f64>") for s in pre]
        definition = """define void @f(ptr addrspace(1) %ptra, ptr addrspace(1) %ptrb) {
  %a = load <7 x double>, ptr addrspace(1) %ptra
  %freeze = freeze <7 x double> %a
  store <7 x double> %freeze, ptr addrspace(1) %ptrb
  ret void
}"""
        target = dict(triple="amdgpu9.42", layout=self.layout)
        rows = [(dict(status="TOOL_ERROR", error="timeout"), {}), (target, {"f": new}),
                (target, {"f": pre}), (target, {"f": old}), (target, {"f": new})]
        pair = {k: dict(path=k, trustedLocal=True) for k in ("main", "patchedTree")}
        run = dict(target="AMDGPU", file="x.ll")
        report = dict(pr=1, runs=[], passHints=["after-" + gisel.BANK_LEGALIZE])
        flags = ["-global-isel", "-mtriple=amdgpu9.42"]
        with tempfile.TemporaryDirectory() as folder, patch.object(gisel, "compile_side", side_effect=rows):
            path = Path(folder) / "x.ll"
            live_ir.compare(run, path, flags, "after-legalizer", {"f": definition}, pair, report)
            for change in ("ptr addrspace(1)", "i32"):
                self.assertIsNone(live_ir.isolated_freeze(definition.replace("double", change),
                                                         "f", path, flags, pair, "test"))
        fn = run["functions"]["f"]
        self.assertEqual(run["status"], "TOOL_ERROR")
        self.assertEqual(fn["reference"]["boundary"]["model"], "widenFreeze")
        self.assertEqual(fn["isolatedLegalizer"]["boundary"]["model"], "scalarFreeze")
        self.assertEqual(len(live_pr.collect(dict(runs=[run]))), 4)
