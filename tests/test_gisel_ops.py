from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"integration"))
from test_worker import explicit
from mir import Invalid, Unsupported, evaluate_inputs, read_rewrite


class Operations(unittest.TestCase):
    def row(self, text, bindings):
        with explicit(bindings):
            return evaluate_inputs(*read_rewrite(text), bindings)

    def test_regroup(self):
        text = """%a:_(<2 x i16>) = G_BITCAST %x(<4 x i8>)
%b:_(i16), %c:_(i16) = G_UNMERGE_VALUES %a
ret %b, %c
=>
%b:_(i16), %c:_(i16) = G_UNMERGE_VALUES %x
ret %b, %c"""
        row = self.row(text, {"%x":["11","22","poison","ff"]})
        self.assertEqual(row["outputs"], [["2211"]*2, ["poison"]*2])
        with self.assertRaises(Invalid):
            read_rewrite(text.replace("<2 x i16>", "<3 x i16>"))

    def test_split(self):
        text = """%a:_(<4 x i8>) = G_BITCAST %x(i32)
%b:_(<2 x i8>), %c:_(<2 x i8>) = G_UNMERGE_VALUES %a
ret %c
=>
%a:_(<4 x i8>) = G_BITCAST %x
%r:_(<2 x i8>) = G_EXTRACT_SUBVECTOR %a, 2
ret %r"""
        self.assertEqual(self.row(text, {"%x":"12345678"})["outputs"], [["34"]*2, ["12"]*2])
        with self.assertRaises(Invalid):
            read_rewrite(text.replace("%a, 2", "%a, 3"))

    def test_full_subvector(self):
        text = """%a:_(<2 x i8>) = G_INSERT_SUBVECTOR %x(<2 x i8>), %y(<2 x i8>), 0
%r:_(<2 x i8>) = G_EXTRACT_SUBVECTOR %a, 0
ret %r
=>
ret %y"""
        row = self.row(text, {"%x":["poison","22"], "%y":["11","poison"]})
        self.assertEqual(row["outputs"], [["11"]*2, ["poison"]*2])
        for line in ("%y(<2 x i8>), 0", "%a, 0"):
            with self.assertRaises(Invalid):
                read_rewrite(text.replace(line, line[:-1] + "2"))

    def test_copy_kinds(self):
        text = """%r:_(f32) = COPY %x(i32)
ret %r
=>
%r:_(f32) = G_BITCAST %x
ret %r"""
        with self.assertRaises(Invalid):
            read_rewrite(text)
        read_rewrite(text.replace("i32", "s32"))
        with self.assertRaises(Unsupported):
            read_rewrite(text.replace("i32", "s8").replace("f32", "f8"))

    def test_live_out_kinds(self):
        text = """%r:_(f32) = G_BITCAST %x(i32)
ret %r
=>
ret %x"""
        for ty in ("i32", "<2 x i32>"):
            with self.assertRaisesRegex(Invalid, "live-out type mismatch"):
                read_rewrite(text.replace("i32", ty).replace("f32", ty.replace("i", "f")))
        read_rewrite(text.replace("i32", "s32"))
        read_rewrite(text.replace("ret %x", "ret i32 0"))

    def test_mull(self):
        text = """%r:_(<2 x i16>) = G_UMULL %x(<2 x i8>), %x
ret %r
=>
%r:_(<2 x i16>) = G_SMULL %x, %x
ret %r"""
        row = self.row(text, {"%x":["ff","poison"]})
        self.assertEqual(row["outputs"], [["fe01","0001"], ["poison"]*2])
        with self.assertRaises(Invalid):
            read_rewrite(text.replace("i16","i32"))

    def test_sign(self):
        text = """%r:_(<2 x f32>) = G_FABS %x(<2 x f32>)
ret %r
=>
ret %x"""
        row = self.row(text, {"%x":["ff800001","80000000"]})
        self.assertEqual(row["outputs"], [["7f800001","ff800001"],["00000000","80000000"]])
        with self.assertRaises(Unsupported):
            read_rewrite(text.replace("f32","f80"))
