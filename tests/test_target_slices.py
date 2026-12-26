"""Independent positive and negative examples for live target projections."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"integration"), str(ROOT/"region-core/python")]
import mir
import proof
import slices
import target_slices


PACK = """inputs %p:_(<2 x i8>)
%u:_(i64) = G_CONSTANT i64 1
%v:_(i8) = G_EXTRACT_VECTOR_ELT %p(<2 x i8>), %u
ret %v
=>
%q:_(<2 x i8>) = G_FREEZE %p
%x:_(i16) = G_BITCAST %q(<2 x i8>)
%z:_(i16) = G_LSHR %x, i16 8
%t:_(i8) = G_TRUNC %z(i16)
ret %t
"""

LOAD = """narrow BE
bb.2:
liveins: $x2
%a:_(p0) = COPY $x2
%k:_(s32) = G_CONSTANT i32 65535
%x:_(s32) = G_LOAD %a(p0) :: (load (s32) from %ir.src - 2, basealign 4, !tbaa !3)
%y:_(s32) = G_AND %x, %k
$w2 = COPY %y(s32)
RET_ReallyLR implicit $w2
=>
bb.2:
liveins: $x2
%p:_(p0) = COPY $x2
%j:_(s64) = G_CONSTANT i64 2
%q:_(p0) = G_PTR_ADD %p, %j(s64)
%r:_(s32) = G_ZEXTLOAD %q(p0) :: (load (s16) from %ir.src, align 4)
$w2 = COPY %r(s32)
RET_ReallyLR implicit $w2
"""

STACK = """stackpair LE
bb.2:
%4:_(p0) = G_FRAME_INDEX %fixed-stack.6
%8:_(s32) = G_LOAD %4(p0) :: (invariant load (s32) from %fixed-stack.6, align 8)
%2:_(s32) = G_CONSTANT i32 4
%1:_(p0) = nuw inbounds G_PTR_ADD %4, %2(s32)
%9:_(s32) = G_LOAD %1(p0) :: (invariant load (s32) from %fixed-stack.6 + 4, basealign 8)
%7:_(s64) = G_MERGE_VALUES %8(s32), %9(s32)
G_BR %bb.3
bb.3:
%3:_(s64) = G_PHI %7(s64), %bb.2
=>
bb.2:
%4:_(p0) = G_FRAME_INDEX %fixed-stack.6
%0:_(s64) = G_LOAD %4(p0) :: (invariant load (s64) from %fixed-stack.6)
G_BR %bb.3
bb.3:
%1:_(s64) = G_PHI %0(s64), %bb.2
"""

MSA = """mips msa BE
bb.2:
liveins: $r4
%a:gprb(p0) = COPY $r4
%b:gprb(s32) = G_CONSTANT i32 -1024
%p:gprb(p0) = G_PTR_ADD %a, %b(s32)
%v:fprb(<8 x s16>) = G_LOAD %p(p0) :: (volatile load (<8 x s16>))
G_STORE %v(<8 x s16>), %p(p0) :: (volatile store (<8 x s16>))
RetRA
=>
bb.2:
liveins: $r4
%n:gpr32 = COPY $r4
%x:msa128h = LD_H %n, -1024 :: (volatile load (<8 x s16>))
ST_H %x, %n, -1024 :: (volatile store (<8 x s16>))
RetRA
"""

RTZ = """rvvcast 64
bb.3:
liveins: $v8
%6:_(<vscale x 2 x f32>) = COPY $v8
%7:_(<vscale x 2 x i32>) = G_FPTOSI %6(<vscale x 2 x f32>)
$v8 = COPY %7(<vscale x 2 x i32>)
PseudoRET implicit $v8
=>
bb.3:
liveins: $v8
%3:vr = COPY $v8
%9:vr = IMPLICIT_DEF
%4:vr = nofpexcept PseudoVFCVT_RTZ_X_F_V_M1 %9, %3, -1 /* vl=VLMAX */, 5 /* e32 */, 3 /* ta, ma */
$v8 = COPY %4
PseudoRET implicit $v8
"""

ROD = """rvvcast 64
bb.4:
liveins: $v8
%6:_(<vscale x 1 x f64>) = COPY $v8
%7:_(<vscale x 1 x bf16>) = G_FPTRUNC %6(<vscale x 1 x f64>)
$v8 = COPY %7(<vscale x 1 x bf16>)
PseudoRET implicit $v8
=>
bb.4:
liveins: $v8
%1:_(<vscale x 1 x f64>) = COPY $v8
%2:_(i64) = G_CONSTANT i64 -1
%3:_(<vscale x 1 x i1>) = G_VMSET_VL %2(i64)
%4:_(<vscale x 1 x f32>) = G_VFNCVT_ROD_VL %1(<vscale x 1 x f64>), %3(<vscale x 1 x i1>), %2(i64)
%5:_(<vscale x 1 x bf16>) = G_FPROUND_VL %4(<vscale x 1 x f32>), %3(<vscale x 1 x i1>), %2(i64)
$v8 = COPY %5(<vscale x 1 x bf16>)
PseudoRET implicit $v8
"""


def source(text):
    names, dag, layout = mir.read_rewrite(text)
    return proof.proof_source(names, dag, proof.direct(names, dag, layout), layout)


class TargetSlices(unittest.TestCase):
    def check_model(self, text, name, changes):
        self.assertEqual(mir.read_rewrite(text)[1]["model"], name)
        for old, new in changes:
            self.assertIn(old, text)
            with self.subTest(change=old), self.assertRaises(ValueError):
                mir.read_rewrite(text.replace(old, new))

    def test_memory(self):
        self.check_model(LOAD, "narrow", [("i64 2", "i64 1"), ("BE", "LE"),
            ("src, align", "src + 2, align"), ("align 4)", "align 8)"),
            ("align 4)", "align 4, !tbaa !3)"), ("load (s32)", "volatile load (s32)"),
            ("%ir.src", "unknown-address"), ("65535", "255")])
        self.check_model(STACK, "stackpair", [("i32 4", "i32 8"), ("%0(s64), %bb.2", "%0(s64), %bb.1"),
            ("%8(s32), %9(s32)", "%9(s32), %8(s32)"), ("stack.6 + 4", "stack.5 + 4")])
        self.check_model(MSA, "msa", [("-1024", "1024"), ("-1024", "-3"),
            ("%n, -1024", "%n, 0"), ("ST_H", "ST_W")])

    def test_scalable(self):
        self.check_model(RTZ, "rvv.rtz", [("RTZ_X", "RTZ_XU"), ("-1", "0"),
            ("M1", "MF2"), ("%9, %3", "%3, %9")])
        self.check_model(ROD, "rvv.bfloat", [("ROD", "RNE"), ("i64 -1", "i64 1"),
            ("G_VMSET_VL", "G_VMCLR_VL"), ("%3(<vscale", "%2(<vscale")])

    def test_kernel(self):
        cases = [PACK, LOAD, STACK, MSA, RTZ, ROD, PACK.replace("i16 8", "i16 0")]
        *good, bad = proof.run_cases([source(text) for text in cases])
        for result in good:
            self.assertIsNone(result[1], result)
        self.assertIsNotNone(bad[1], bad)

    def test_packed(self):
        self.assertEqual(source(PACK), source(PACK.replace("%p", "%other")))
        self.assertNotEqual(source(PACK), source(PACK.replace("i16 8", "i16 0")))
        with self.assertRaises(ValueError):
            source(PACK.replace("i16 8", "i16 16"))
        self.assertNotIn("packed", mir.read_rewrite(PACK.replace("G_FREEZE", "COPY"))[1])

    def test_registers(self):
        code = ["%v:gpr(i32) = COPY $w2"]
        self.assertEqual(slices.lower_instructions(code, "aarch64")[0], ["%v:_(i32) = COPY $w2"])
        self.assertEqual(slices.lower_instructions(code, "arm")[0], code)
        text = """inputs %a:_(<2 x p0>)
ret %a
=>
%v:_(<2 x i64>) = G_BITCAST %a(<2 x p0>)
%p:_(<2 x p0>) = G_BITCAST %v(<2 x i64>)
ret %p
"""
        mir.read_rewrite(text)
        with self.assertRaises(ValueError):
            mir.read_rewrite(text.replace("2 x i64", "4 x i32"))

    def test_successor(self):
        left = ["%c:_(s1) = G_ICMP intpred(eq), %i(s16), %j",
                "G_BRCOND %c(s1), %bb.4", "G_BR %bb.5"]
        right = [left[0].replace("eq", "ne"), "G_BRCOND %c(s1), %bb.5", "G_BR %bb.4"]
        self.assertTrue(target_slices.inverted_branch(left, right))
        self.assertIsNone(target_slices.inverted_branch(left, [right[0], *left[1:]]))
        self.assertIsNone(target_slices.inverted_branch(left + ["use %c"], right + ["use %c"]))
