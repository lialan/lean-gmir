"""Exercise extraction without registered rules, local LLVM trees or a network."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"integration"), str(ROOT/"region-core/python")]
import live_ir
import live_slices
import mir
from verify import verify_batch


class Extraction(unittest.TestCase):
    def test_fixed_division_lowerings(self):
        signed = (Path(__file__).resolve().parents[1]/"examples/sdivfix16.mir").read_text()
        signed = signed.replace("%xor:_(i32) = G_XOR %rem, %b\n"
                                "%negative:_(i1) = G_ICMP intpred(slt), %xor, i32 0",
                                "%sn:_(i1) = G_ICMP intpred(slt), %n, i32 0\n"
                                "%sd:_(i1) = G_ICMP intpred(slt), %b, i32 0\n"
                                "%negative:_(i1) = G_XOR %sn, %sd")
        masked = signed.split("%inexact:")[0] + """%eq:_(i32) = G_ICMP intpred(eq), %rem, i32 0
%ne:_(i32) = G_XOR %eq, i32 -1
%nz:_(i8) = G_TRUNC %ne
%sn:_(i32) = G_ICMP intpred(slt), %n, i32 0
%sd:_(i32) = G_ICMP intpred(slt), %b, i32 0
%s:_(i8) = G_TRUNC %sn
%d:_(i8) = G_TRUNC %sd
%sign:_(i8) = G_XOR %s, %d
%adj:_(i8) = G_AND %nz, %sign
%z:_(i32) = G_ZEXT %adj
%m:_(i32) = G_SEXT_INREG %z, 1
%inv:_(i32) = G_XOR %m, i32 -1
%dec:_(i32) = G_SUB %q, i32 1
%yes:_(i32) = G_AND %dec, %m
%no:_(i32) = G_AND %q, %inv
%floor:_(i32) = G_OR %yes, %no
%r:_(i16) = G_TRUNC_SSAT_S %floor
ret %r
"""
        vector = """inputs %a:_(<2 x i8>), %b:_(<2 x i8>)
%r:_(<2 x i8>) = G_UDIVFIX %a, %b, 0
ret %r
=>
%x:_(i8), %y:_(i8) = G_UNMERGE_VALUES %a
%u:_(i8), %v:_(i8) = G_UNMERGE_VALUES %b
%p:_(i8) = G_UDIV %x, %u
%q:_(i8) = G_UDIV %y, %v
%r:_(<2 x i8>) = G_BUILD_VECTOR %p, %q
ret %r
"""
        promoted = """inputs %a:_(i32), %b:_(i32)
%x:_(i3) = G_TRUNC %a
%y:_(i3) = G_TRUNC %b
%z:_(i3) = G_UDIVFIXSAT %x, %y, 1
%r:_(i32) = G_ANYEXT %z
ret %r
=>
%x:_(i32) = G_AND %a, i32 7
%y:_(i32) = G_AND %b, i32 7
%n:_(i32) = G_SHL %x, i64 1
%q:_(i32) = G_UDIV %n, %y
%k:_(i32) = COPY i32 7
%c:_(i32) = G_ICMP intpred(ult), %q, %k
%r:_(i32) = G_SELECT %c, %q, %k
ret %r
"""
        clamp = """inputs %a:_(i8), %b:_(i8)
%r:_(i8) = G_UDIVFIXSAT %a, %b, 3
ret %r
=>
%x:_(i16) = G_ZEXT %a
%y:_(i16) = G_ZEXT %b
%n:_(i16) = G_SHL %x, i16 3
%q:_(i16) = G_UDIV %n, %y
%p:_(i1) = G_ICMP intpred(ult), %q, i16 255
%v:_(i16) = G_SELECT %p, %q, i16 255
%r:_(i8) = G_TRUNC %v
ret %r
"""
        for text, old, new in ((signed, "G_XOR %sn, %sd", "G_OR %sn, %sd"),
                               (masked, "G_XOR %m, i32 -1", "G_XOR %m, i32 -2"),
                               (vector, "%p, %q", "%q, %p"),
                               (promoted, "i64 1", "i64 2"),
                               (clamp, "255", "254")):
            self.assertIn("model", mir.read_rewrite(text)[1])
            with self.assertRaises(mir.Unsupported):
                mir.read_rewrite(text.replace(old, new))

        with tempfile.TemporaryDirectory() as tmp:
            rows = verify_batch(Path(tmp), [signed, masked, vector, promoted, clamp], {})
            self.assertEqual([(r["status"], r["replay"]) for r in rows],
                             [("PROVED", "ACCEPTED")] * 5)

    def test_ir_whitespace_gates(self):
        def body(value):
            return ["bb.0:", f"%result:_(i32) = G_CONSTANT i32 {value}",
                    "$w0 = COPY %result(i32)", "RET_ReallyLR implicit $w0"]

        def compare(header, triple="aarch64-unknown-linux-gnu"):
            return live_ir.compare_function(header, body(1), body(257), None, dict(triple=triple, layout="e"))

        plain = compare("define i8 @f() {")
        self.assertEqual(plain["obligation"].count("G_TRUNC"), 2)
        for header in ('  define i8 @f() {', 'define\n i8 @"f;oo" () {', 'define /* gap */ i8 @f() {'):
            self.assertEqual(compare(header), plain)
        for ret in ("signext i8", "zeroext i8", "fastcc i8", "i32"):
            self.assertNotIn("G_TRUNC", compare(f" define {ret} @f() {{")["obligation"])
        self.assertNotIn("G_TRUNC", compare(" define i8 @f() {", "aarch64-apple-darwin")["obligation"])

        ty, mask = "<vscale x 2 x i16>", "<vscale x 2 x i1>"
        ir = (f"define {ty} @f({mask} %test, {ty} %p, {ty} %q) {{\n"
              f"%v = select {mask} %test, {ty} %q, {ty} %p\nret {ty} %v\n}}")
        lines = ["bb.1:", f"%1:_({mask}) = COPY $v0", f"%2:_({ty}) = COPY $v8",
                 f"%3:_({ty}) = COPY $v9", f"%4:_({ty}) = G_SELECT %1, %3, %2",
                 f"$v8 = COPY %4({ty})", "PseudoRET implicit $v8"]
        expected = live_slices.riscv_select(ir, lines)
        target = dict(triple="riscv64-unknown-linux-gnu", layout="e")
        binaries = dict(main=dict(path="base"), patchedTree=dict(path="patched"))
        for text in (ir.replace(" = ", " =  "), ir.replace("select ", "select\n "),
                     ir.replace("@f", '@"f"').replace("select ", "select /* comment */ ")):
            run = dict(target="RISCV")
            with patch.object(live_ir.gisel, "compile_side", return_value=(target, {"f": lines})):
                live_ir.compare(run, Path("input.ll"), [], "legalizer", live_ir.functions(text, None),
                                binaries, dict(pr=1, runs=[]))
            ref = run["functions"]["f"]["reference"]
            self.assertEqual((ref["obligation"], ref["boundary"]), expected)
        self.assertFalse(live_ir.has_vector_select('; %v = select <vscale x 2 x i1>'))
        self.assertFalse(live_ir.has_vector_select('!"%v = select <vscale x 2 x i1>"'))
        with self.assertRaises(ValueError):
            live_slices.riscv_select(ir.replace("ret ", "unreachable\nret "), lines)

    def test_auxiliary_dump_isolation(self):
        import live_pr
        target = dict(triple="aarch64-unknown-linux-gnu", layout="e")
        binaries = dict(main=dict(path="base"), patchedTree=dict(path="patched"))
        body = ["bb.0:", "%v:_(i32) = G_CONSTANT i32 1", "$w0 = COPY %v(i32)", "RET_ReallyLR implicit $w0"]
        new = [line.replace("i32 1", "i32 2") for line in body]
        for order in ("abc", "cba"):
            for aux, status in ((ValueError("bad dump"), "UNSUPPORTED"), ((target, {}), "UNSUPPORTED"),
                                ((dict(error="timeout"), {}), "TOOL_ERROR")):
                run = dict(target="AArch64")
                dumps = [(target, {"c": body}), (target, dict(a=body, b=body, c=new)), aux]
                with patch.object(live_ir.gisel, "compile_side", side_effect=dumps) as compile_side:
                    live_ir.compare(run, Path("input.ll"), [], "after-legalizer", dict.fromkeys(order, ""),
                                    binaries, dict(pr=1, runs=[]))
                self.assertEqual(compile_side.call_count, 3)
                self.assertIn("obligation", run["functions"]["c"])
                for name in "ab":
                    ref = run["functions"][name]["reference"]
                    self.assertEqual((ref["status"], ref["stage"]), (status, "preLegalizer"))
                    self.assertTrue(ref["reason"])
                    self.assertNotIn("obligation", ref)
                report = dict(runs=[run])
                live_pr.collect(report)
                self.assertEqual(report["counts"][status], 2)
        with patch.object(live_ir.gisel, "compile_side", side_effect=[*dumps[:2], OSError("disk full")]):
            with self.assertRaisesRegex(OSError, "disk full"):
                live_ir.compare(dict(target="AArch64"), Path("input.ll"), [], "after-legalizer", {"a": ""},
                                binaries, dict(pr=1, runs=[]))

    def test_missing_main_legalization(self):
        target = dict(triple="aarch64-unknown-linux-gnu", layout="e")
        before = ["bb.0:", "%a:_(i32) = COPY $w0", "%b:_(i32) = COPY $w1",
                  "%v:_(i32) = G_UDIVFIX %a, %b, 0", "$w0 = COPY %v(i32)",
                  "RET_ReallyLR implicit $w0"]
        after = before.copy()
        after[3] = "%v:_(i32) = G_UDIV %a, %b"
        binaries = dict(main=dict(path="base"), patchedTree=dict(path="patched"))
        for layout in ("e", "E"):
            run = dict(target="AArch64")
            dumps = [(dict(error="failed"), {}), (target, {"f": after}),
                     (dict(target, layout=layout), {"f": before})]
            with patch.object(live_ir.gisel, "compile_side", side_effect=dumps) as compile_side:
                live_ir.compare(run, Path("input.ll"), [], "after-legalizer",
                                {"f": "define i32 @f() {"}, binaries, dict(pr=1, runs=[]))
                binary, _, _, stage, _ = compile_side.call_args.args
                self.assertEqual((binary, stage), ("patched", "legalizer"))
            row = run["functions"]["f"]
            self.assertEqual(row["status"], "NO_COMPARABLE_GMIR")
            if layout == "e":
                self.assertEqual(row["reference"]["source"], "patched llc before vs after legalizer")
                self.assertEqual(mir.read_rewrite(row["reference"]["obligation"])[1]["model"],
                                 "unsignedZero")
            else:
                self.assertEqual(row["reference"]["status"], "UNSUPPORTED")
                self.assertIn("target", row["reference"]["reason"])

    def test_new_legalization_uses_the_pass_input_for_any_pure_rewrite(self):
        target = dict(triple="riscv64-unknown-linux-gnu", layout="e")
        ty, mask = "<vscale x 8 x f32>", "<vscale x 8 x i1>"
        before = ["bb.0:", f"%a:_({ty}) = COPY $v8", f"%b:_({ty}) = COPY $v9",
                  f"%v:_({mask}) = G_FCMP floatpred(une), %a({ty}), %b",
                  f"$v0 = COPY %v({mask})", "PseudoRET implicit $v0"]
        after = before.copy()
        after[3] = f"%v:_({mask}) = G_FCMP floatpred(une), %b({ty}), %a"
        binaries = dict(main=dict(path="base"), patchedTree=dict(path="patched"))
        run = dict(target="RISCV")
        dumps = [(dict(error="failed"), {}), (target, {"g": after, "same": before}),
                 (target, {"g": before, "same": before})]
        with patch.object(live_ir.gisel, "compile_side", side_effect=dumps) as compile_side:
            live_ir.compare(run, Path("input.ll"), [], "after-legalizer",
                            {"g": "", "same": ""}, binaries, dict(pr=2, runs=[]))
            self.assertEqual(compile_side.call_count, 3)
        row = run["functions"]["g"]
        self.assertEqual(row["status"], "NO_COMPARABLE_GMIR")
        ref = row["reference"]
        self.assertEqual(ref["status"], "PENDING")
        self.assertEqual(ref["source"], "patched llc before vs after legalizer")
        self.assertEqual(mir.read_rewrite(ref["obligation"])[2]["scalable"], 8)
        self.assertEqual(run["functions"]["same"]["reference"]["status"], "NO_GMIR_CHANGE")

    def test_vector_select(self):
        ty, mask = "<vscale x 2 x i16>", "<vscale x 2 x i1>"
        ir = (f"define {ty} @f({mask} %test, {ty} %p, {ty} %q) {{\n"
              f"%v = select {mask} %test, {ty} %q, {ty} %p\nret {ty} %v\n}}")
        lines = ["bb.1:", f"%1:_({mask}) = COPY $v0", f"%2:_({ty}) = COPY $v8",
                 f"%3:_({ty}) = COPY $v9", f"%4:_({ty}) = G_SELECT %1, %3, %2",
                 f"$v8 = COPY %4({ty})", "PseudoRET implicit $v8"]
        self.assertEqual(live_ir.functions(ir, {2}), {"f": ir})
        with self.assertRaises(ValueError):
            live_ir.functions(ir, {8})
        ok, _ = live_slices.riscv_select(ir, lines)
        lines[4] = lines[4].replace("%3, %2", "%2, %3")
        bad, _ = live_slices.riscv_select(ir, lines)
        with tempfile.TemporaryDirectory() as tmp:
            a, b = verify_batch(Path(tmp), [ok, bad], {})
            self.assertEqual(a["status"], "PROVED")
            self.assertEqual(b["status"], "REFUTED")
            self.assertEqual(b["counterexample"]["observed"]["vscale"], 1)

    def test_store_order(self):
        common = ["bb.0:", "%p:_(p0) = COPY $x0", "%a:_(<2 x i32>) = COPY $d2",
                  "%b:_(<2 x i32>) = COPY $d3"]
        suffix = ", %p(p0) :: (store (<4 x i32>))"
        lhs = common + ["%c:_(<4 x i32>) = G_SHUFFLE_VECTOR %a(<2 x i32>), %b, shufflemask(0, 2, 1, 3)",
                        "G_STORE %c(<4 x i32>)" + suffix, "RET_ReallyLR"]
        rhs = common + ["G_INTRINSIC_W_SIDE_EFFECTS intrinsic(@llvm.aarch64.neon.st2), "
                        "%a(<2 x i32>), %b(<2 x i32>)" + suffix, "RET_ReallyLR"]
        _, info = live_slices.interleave(lhs, rhs)
        self.assertEqual(info["source"], info["target"])
        target = dict(triple="aarch64-unknown-linux-gnu", layout="e")
        dumps = [(target, {"f": rhs}), (target, {"f": rhs}), (dict(error="timeout"), {}), (target, {"f": lhs})]
        run = dict(target="AArch64")
        with patch.object(live_ir.gisel, "compile_side", side_effect=dumps):
            live_ir.compare(run, Path("input.ll"), [], "legalizer", {"f": ""},
                            dict(main=dict(path="base"), patchedTree=dict(path="patched")), dict(pr=1, runs=[]))
        row = run["functions"]["f"]
        self.assertEqual(row["mainStore"]["status"], "TOOL_ERROR")
        self.assertIn("obligation", row["patchedTreeStore"])
        rhs[-2] = rhs[-2].replace("%b(", "%a(")
        _, info = live_slices.interleave(lhs, rhs)
        self.assertNotEqual(info["source"], info["target"])
        with self.assertRaises(ValueError):
            live_slices.interleave(lhs, rhs[:-1])

    def test_anyext_observer(self):
        text = """inputs %x:_(i32), %y:_(i8)
%a:_(i32) = G_ANYEXT %y
%r:_(i32) = G_ROTR %x, %a
ret %r
=>
%b:_(i32) = G_ZEXT %y
%s:_(i32) = G_ROTR %x, %b
ret %s
"""
        mir.read_rewrite(text)
        for old, new in (("i8", "i4"), ("G_ROTR", "G_ADD")):
            with self.assertRaises(mir.Unsupported):
                mir.read_rewrite(text.replace(old, new))

    def test_anyext_sign_bit(self):
        text = """inputs %x:_(i1)
%a:_(i16) = G_ANYEXT %x
%r:_(i16) = G_SEXT_INREG %a, 1
ret %r
=>
%r:_(i16) = G_SEXT %x
ret %r
"""
        mir.read_rewrite(text)
        with self.assertRaisesRegex(mir.Unsupported, "observable G_ANYEXT"):
            mir.read_rewrite(text.replace("%a, 1", "%a, 2"))

    def test_anyext_mask(self):
        text = """inputs %v:_(i8)
%w:_(i16) = G_ANYEXT %v
%r:_(i16) = G_AND %w, i16 165
ret %r
=>
%w:_(i16) = G_ZEXT %v
%r:_(i16) = G_AND %w, i16 165
ret %r
"""
        mir.read_rewrite(text)
        mir.read_rewrite(text.replace("%w, i16 165", "i16 165, %w"))
        for bad in (text.replace("165", "256"), text.replace("ret %r", "ret %r, %w"),
                    text.replace("ret %r", "%b:_(i16) = G_ADD %w, %r\nret %b")):
            with self.assertRaisesRegex(mir.Unsupported, "observable G_ANYEXT"):
                mir.read_rewrite(bad)

    def test_anyext_low_and_terminal(self):
        source = """inputs %x:_(i8)
%a:_(i16) = G_ANYEXT %x
%b:_(i16) = G_OR %a, i16 512
%r:_(i8) = G_TRUNC %b
ret %r
=>
ret %x
"""
        paired = """inputs %x:_(i8)
%a:_(i16) = G_ANYEXT %x
ret %a
=>
%b:_(i8) = G_XOR %x, i8 0
%c:_(i16) = G_ANYEXT %b
ret %c
"""
        for invalid in (source.replace("G_TRUNC", "nuw G_TRUNC"),
                        source.replace("G_OR", "disjoint G_OR"),
                        source.replace("i8) = G_TRUNC", "i12) = G_TRUNC").replace("=>\nret %x", "=>\n%z:_(i12) = G_ZEXT %x\nret %z"),
                        paired.replace("G_ANYEXT", "G_ZEXT", 1)):
            with self.assertRaises(mir.Unsupported):
                mir.read_rewrite(invalid)
        assertion = """inputs %x:_(i16), %y:_(i16)
%a:_(i16) = G_ASSERT_ZEXT %x, 5
%b:_(i16) = G_OR %a, %y
%r:_(i16) = G_LSHR %b, i16 5
ret %r
=>
%z:_(i16) = G_LSHR %y, i16 5
ret %z
"""
        cases = [source, paired, assertion, source.replace("512", "513"),
                 paired.replace("i8 0", "i8 1"), assertion.replace("i16 5", "i16 0")]
        with tempfile.TemporaryDirectory() as tmp:
            rows = verify_batch(Path(tmp), cases, {})
            self.assertEqual([r["status"] for r in rows], ["PROVED"]*3 + ["REFUTED"]*3)

    def test_narrowed_shift_operands(self):
        shift = """inputs %x:_(i16)
%a:_(i16) = G_ASHR %x, i16 5
%r:_(i8) = G_TRUNC %a
ret %r
=>
%a:_(i16) = G_LSHR %x, i16 5
%r:_(i8) = G_TRUNC %a
ret %r
"""
        field = """inputs %x:_(i16)
%a:_(i16) = G_UBFX %x, i16 2, i16 7
%r:_(i16) = G_LSHR %a, i16 3
ret %r
=>
%r:_(i16) = G_UBFX %x, i16 5, i16 4
ret %r
"""
        count = """inputs %x:_(i16), %s:_(i16)
%a:_(i16) = G_XOR %s, i16 -1
%b:_(i16) = G_AND %a, i16 15
%r:_(i16) = G_SHL %x, %b
ret %r
=>
%t:_(i8) = G_TRUNC %s
%u:_(i8) = G_XOR %t, i8 -1
%a:_(i16) = G_ZEXT %u
%b:_(i16) = G_AND %a, i16 15
%r:_(i16) = G_SHL %x, %b
ret %r
"""
        cases = [shift, field, count, shift.replace("i16 5", "i16 9"),
                 field.replace("i16 4", "i16 3"), count.replace("i8 -1", "i8 -2")]
        with tempfile.TemporaryDirectory() as tmp:
            rows = verify_batch(Path(tmp), cases, {})
            self.assertEqual([r["status"] for r in rows], ["PROVED"]*3 + ["REFUTED"]*3)

    def test_return_bits(self):
        def body(value):
            return ["bb.0:", f"%result:_(i32) = G_CONSTANT i32 {value}",
                    "$w0 = COPY %result(i32)", "RET_ReallyLR implicit $w0"]

        def compare(ret, value, triple="aarch64-unknown-linux-gnu"):
            return live_ir.compare_function(f"define {ret} @f() {{", body(1), body(value),
                                            None, dict(triple=triple, layout="e"))

        plain = compare("i8", 257)
        self.assertEqual(plain["status"], "SLICE_PENDING")
        self.assertIn("low bits", plain["boundary"]["scope"])
        for ret in ("signext i8", "zeroext i8", "i32"):
            self.assertNotIn("G_TRUNC", compare(ret, 257)["obligation"])
        self.assertNotIn("G_TRUNC", compare("i8", 257, "aarch64-apple-darwin")["obligation"])
        with tempfile.TemporaryDirectory() as tmp:
            rows = [plain, compare("i8", 258), compare("i16", 257), compare("zeroext i8", 257)]
            answers = verify_batch(Path(tmp), [row["obligation"] for row in rows], {})
            self.assertEqual([a["status"] for a in answers],
                             ["PROVED", "REFUTED", "REFUTED", "REFUTED"])


class ReadFirstLane(unittest.TestCase):
    target = dict(triple="amdgcn-amd-amdpal", layout="e")

    def body(self, op="COPY %a(i32)", value=3):
        return ["bb.0:", "liveins: $sgpr2", "%a:_(i32) = COPY $sgpr2",
                f"%b:_(i32) = {op}", f"%c:_(i32) = G_CONSTANT i32 {value}",
                "%d:_(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %b(i32)",
                "$sgpr0 = COPY %d(i32)",
                "%e:_(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %c(i32)",
                "$sgpr1 = COPY %e(i32)",
                "SI_RETURN_TO_EPILOG implicit $sgpr0, implicit $sgpr1"]

    def compare(self, old, new, name="f"):
        return live_ir.compare_function(f"define void @{name}() {{", old, new, None, self.target)

    def test_boundary(self):
        old = self.body()
        # Bypassing the first call leaves the same copies after naive projection.
        mixed = old[:-5] + ["$sgpr0 = COPY %b(i32)"] + old[-3:]
        reordered = old[:-5] + old[-3:-1] + old[-5:-3] + old[-1:]
        for label, left, right in [
            ("removed", old, mixed),
            ("added", mixed, old),
            ("mixed", mixed, [s.replace("i32 3", "i32 4") for s in mixed]),
            ("reordered", old, reordered),
            ("reordered returns", old, reordered[:-1] + [
                "SI_RETURN_TO_EPILOG implicit $sgpr1, implicit $sgpr0"]),
            ("extra call", old, old[:5] + [old[5].replace("%d:", "%x:")] + old[5:]),
            ("store", old, old[:5] + ["%ptr:_(p0) = COPY $sgpr4_sgpr5",
                                      "G_STORE %a(i32), %ptr(p0) :: (store (i32))"] + old[5:]),
            ("freeze only", old, self.body("G_FREEZE %a")),
            ("wrong copy", old, old[:-2] + ["$sgpr1 = COPY %d(i32)", old[-1]]),
            ("other intrinsic", old, [s.replace("readfirstlane", "other") for s in old]),
            ("computed freeze", old, old[:5] + ["%x:_(i32) = G_FREEZE %b"] + old[5:]),
        ]:
            with self.subTest(label):
                row = self.compare(left, right)
                self.assertEqual(row["status"], "UNSUPPORTED")
                self.assertNotIn("obligation", row)

    def test_load(self):
        def loaded(value):
            return ["bb.0:", "%ptr:_(p0) = COPY $sgpr4_sgpr5",
                    "%a:_(i32) = G_LOAD %ptr(p0) :: (load (i32))", *self.body(value=value)[3:]]

        row = self.compare(loaded(3), loaded(4))
        self.assertEqual(row["status"], "SLICE_PENDING")
        self.assertEqual(row["boundary"]["memory"][0][0], "load")
        self.assertIn("readfirstlane", row["boundary"]["scope"])

    def test_arguments(self):
        old = self.body()
        new = self.body("G_OR %a, %a")
        good = self.compare(old, new)
        self.assertEqual(good, self.compare(old, new, "renamed"))
        self.assertEqual(good["status"], "SLICE_PENDING")
        self.assertEqual(good["boundary"]["outputs"], ["$sgpr0", "$sgpr1"])
        self.assertIn("readfirstlane", good["boundary"]["scope"])
        self.assertNotIn("pre ", good["obligation"])
        frozen = self.body("G_FREEZE %a")
        bad = self.compare(frozen, self.body("G_OR %a, %a", 4))
        for row in (bad, self.compare(new, frozen)):
            self.assertIn("defined $sgpr2", row["boundary"]["scope"])
            self.assertIn("pre %in0 defined", row["obligation"])
        swapped = self.compare(old, [s.replace(", %b(i32)", ", %c(i32)") if "%d:" in s
                                     else s.replace(", %c(i32)", ", %b(i32)") for s in old])
        with tempfile.TemporaryDirectory() as tmp:
            rows = verify_batch(Path(tmp), [r["obligation"] for r in (good, bad, swapped)], {})
            self.assertEqual([r["status"] for r in rows], ["PROVED", "REFUTED", "REFUTED"])
