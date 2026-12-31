"""Exercise extraction without registered rules, local LLVM trees or a network."""
from pathlib import Path
import sys
import tempfile
import unittest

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
