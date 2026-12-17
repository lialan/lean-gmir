"""Exercise extraction without registered rules, local LLVM trees or a network."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
import live_ir
import live_slices
import mir
from verify import verify_batch


class Extraction(unittest.TestCase):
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
