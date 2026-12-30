import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"integration"))
import gisel
import mir
from region_fixtures import check_slice
from slices import project

BODY = """bb.0:
%0:_(p0) = COPY $x0
%1:_(p0) = COPY $x1
%2:_(i32) = G_LOAD %0(p0) :: (load (i32))
%3:_(i32) = G_CONSTANT i32 0
%4:_(i32) = G_ADD %2, %3
G_STORE %4(i32), %1(p0) :: (store (i32))
RET_ReallyLR"""
HEAD = BODY.replace("%4(i32)", "%2(i32)").replace("%0", "%12")


WIDE = """bb.0:
%0:_(p0) = COPY $x0
%1:_(i24) = G_LOAD %0(p0) :: (load (i24), align 4)
$w0 = COPY %1(i24)
RET_ReallyLR implicit $w0"""

SPLIT = """bb.0:
%0:_(p0) = COPY $x0
%2:_(i16) = G_LOAD %0(p0) :: (load (i16), align 4)
%3:_(i64) = G_CONSTANT i64 2
%4:_(p0) = G_PTR_ADD %0, %3(i64)
%5:_(i8) = G_LOAD %4(p0) :: (load (i8), align 2)
%6:_(i24) = G_ZEXT %2(i16)
%7:_(i24) = G_ZEXT %5(i8)
%8:_(i24) = G_CONSTANT i24 8
%9:_(i24) = G_SHL %6, %8(i24)
%1:_(i24) = G_OR %9, %7(i24)
$w0 = COPY %1(i24)
RET_ReallyLR implicit $w0"""


STORE = """bb.0:
%0:_(p0) = COPY $x0
%1:_(i32) = COPY $w1
G_STORE %1(i32), %0(p0) :: (store (s24), align 4)
RET_ReallyLR"""

STORE_PARTS = """bb.0:
%0:_(p0) = COPY $x0
%1:_(i32) = COPY $w1
%2:_(i32) = G_LSHR %1, i64 8
%3:_(i64) = G_CONSTANT i64 2
%4:_(p0) = G_PTR_ADD %0, %3(i64)
G_STORE %2(i32), %0(p0) :: (store (s16), align 4)
G_STORE %1(i32), %4(p0) :: (store (s8), align 2)
RET_ReallyLR"""


def dump(body):
    return "---\nname: f\nbody: |\n  " + body.replace("\n", "\n  ") + "\n...\n"


class FrontendSlices(unittest.TestCase):
    @staticmethod
    def compare(left, right):
        return gisel.compare(["bb.0:", *left], ["bb.0:", *right], None, {}, False, "e",
                             fixture=True, forward=True)

    def test_integer_output_spelling(self):
        start = ["%x:_(s64) = COPY $vgpr0_vgpr1"]
        left = start + ["%hi:_(s32) = G_EXTRACT %x, 32", "$vgpr0 = COPY %hi(s32)"]
        right = start + ["%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %x(s64)", "$vgpr0 = COPY %b(i32)"]
        for a, b in ((left, right), (right, left)):
            row = self.compare(a, b)
            self.assertEqual(row["status"], "PENDING")
            self.assertEqual(row["boundary"]["integerOutput"]["register"], "$vgpr0")
            self.assertIn("%vhi:_(s32)", row["obligation"])
            self.assertIn("%vb:_(i32)", row["obligation"])
        for bad in (right[:-1] + ["$vgpr1 = COPY %b(i32)"],
                    ["%v:_(i64) = G_CONSTANT i64 0", "$vgpr0 = COPY %v(i64)"],
                    ["%v:_(f32) = G_FCONSTANT float 0.0", "$vgpr0 = COPY %v(f32)"],
                    ["%v:_(i32) = COPY $vgpr0", "$vgpr0 = COPY %v(i32)"],
                    ["%v:_(p0) = COPY $x0", *right],
                    ["%v:_(<2 x i32>) = COPY $x0", *right],
                    ["%v:_(s32) = G_FCONSTANT float 0.0", *right],
                    ["%p:_(p0) = COPY $x0", "%v:_(i32) = G_LOAD %p(p0) :: (load (i32))", *right],
                    [*right, "$vgpr1 = COPY %a(i32)"], [*right, "SI_RETURN implicit $vgpr0"]):
            with self.subTest(bad=bad):
                self.assertEqual(self.compare(left, bad)["status"], "UNSUPPORTED")
        for width in (16, 32, 64):
            def constant(ty):
                return [f"%x:_({ty}) = G_CONSTANT i{width} 0", f"$x0 = COPY %x({ty})"]
            row = self.compare(constant(f"s{width}"), constant(f"i{width}"))
            self.assertEqual(row["status"], "UNSUPPORTED" if width == 16 else "PENDING")

    def test_bitfield_integer_output(self):
        start = ["%x:_(i64) = COPY $vgpr0_vgpr1"]
        left = start + ["%a:_(i32) = G_CONSTANT i32 0", "%b:_(i32) = G_CONSTANT i32 8",
                        "%y:_(i64) = G_UBFX %x, %a(i32), %b", "$vgpr0_vgpr1 = COPY %y(i64)"]
        right = start + ["%c:_(s64) = G_CONSTANT i64 255", "%z:_(s64) = G_AND %x, %c",
                         "$vgpr0_vgpr1 = COPY %z(s64)"]
        row = self.compare(left, right)
        self.assertEqual(row["status"], "PENDING")
        mir.read_rewrite(row["obligation"])

    def test_adjacent_identical_live_ins(self):
        first = "%x:_(s64) = COPY $vgpr0_vgpr1"
        second = "%y:_(s64) = COPY $vgpr0_vgpr1"
        tail = ["%z:_(s64) = G_ADD %x, %y", "$vgpr2_vgpr3 = COPY %z(s64)"]
        left = [first, second, *tail]
        right = [first, "$vgpr2_vgpr3 = COPY %x(s64)"]
        same = self.compare(left, right)
        self.assertEqual(same["boundary"]["inputs"], ["$vgpr0_vgpr1"])
        self.assertIn("%vy:_(s64) = COPY %in0(s64)", same["obligation"])
        different = self.compare([first, "%y:_(s64) = COPY $vgpr4_vgpr5", *tail], right)
        self.assertEqual(len(different["boundary"]["inputs"]), 2)
        self.assertIn("G_ADD %in0, %in1", different["obligation"])
        for prefix in ([first, first], [first, second.replace("s64", "i64")],
                       [first, second.replace("$vgpr0_vgpr1", "$vgpr0")],
                       [first, second.replace("COPY ", "COPY killed ")],
                       [first, second.replace("COPY ", "COPY undef ")],
                       [first, "%t:_(i32) = G_CONSTANT i32 0", second],
                       [first, "%t:_(i32) = COPY $vgpr4", second],
                       [first, "$vgpr0_vgpr1 = COPY %x(s64)", second]):
            with self.subTest(prefix=prefix):
                self.assertEqual(self.compare([*prefix, *tail], right)["status"], "UNSUPPORTED")

    def test_freeze_sharing_and_rejections(self):
        import frozen
        first = ["%x:_(i32) = COPY $w0", "%a:_(i32) = G_FREEZE %x"]
        shared = first + ["$w0 = COPY %a(i32)", "$w1 = COPY %a(i32)"]
        split = first + ["%b:_(i32) = G_FREEZE %x", "$w0 = COPY %a(i32)", "$w1 = COPY %b(i32)"]

        def decode(a, b):
            row = self.compare(a, b)
            self.assertEqual(row["status"], "PENDING", row)
            return mir.read_rewrite(row["obligation"])[1]

        self.assertEqual(frozen.search(decode(shared, split)["outputs"]), {"witness": [0, 1]})
        self.assertIn("choices", frozen.search(decode(split, shared)["outputs"]))
        self.assertEqual(self.compare(shared, shared)["status"], "NO_GMIR_CHANGE")
        trunc = ["%r:_(i16) = G_TRUNC %a", "$w1 = COPY %r(i16)"]
        nested = first + ["%b:_(i32) = G_FREEZE %a", trunc[0].replace("%a", "%b"), trunc[1]]
        self.assertEqual(decode(nested, first + trunc)["low"], 16)
        ambiguous = ["%x:_(i32) = G_IMPLICIT_DEF", *split[1:]]
        self.assertIn("ambiguous-undefined-value", self.compare(ambiguous, shared)["reason"])
        arithmetic = first + ["%b:_(i32) = G_ADD %a, i32 1", *split[-2:]]
        self.assertIn("unsupported freeze region", self.compare(arithmetic, shared)["reason"])


class Slices(unittest.TestCase):
    def test_fp_bits(self):
        for ty, fmt, text, bits in (
                ("f16", "half", "0xH0000", "0000"),
                ("f16", "half", "0.000000e+00", "0000"),
                ("f32", "float", "+0.0", "00000000"),
                ("f32", "float", "-0.0", "80000000"),
                ("s32", "float", "1.0", "3f800000"),
                ("f32", "float", "0x3FF0000000000000", "3f800000"),
                ("f32", "float", "+nan(0x124)", "7fc00124"),
                ("f64", "double", "-0.0", "8000000000000000"),
                ("f64", "double", "0x7FF8000000000001", "7ff8000000000001")):
            with self.subTest(text=text):
                code, _ = gisel.lower_instructions([f"%r:_({ty}) = G_FCONSTANT {fmt} {text}"], "")
                self.assertEqual(code, [f"%r:_({ty}) = G_CONSTANT i{ty[1:]} 0x{bits}"])
        for ty, literal in (("f16", "half f0x00000000"), ("f32", "double 0.0"),
                            ("f32", "float 0xH0000"), ("f24", "float 1.0"),
                            ("bf16", "half 0.0"), ("s16", "half 0.0")):
            with self.subTest(ty=ty, literal=literal), self.assertRaisesRegex(gisel.Unsupported, "G_FCONSTANT"):
                gisel.lower_instructions([f"%r:_({ty}) = G_FCONSTANT {literal}"], "")

    def test_fp_unchanged(self):
        src = """bb.0:
%x:_(f32) = COPY $s0
%c:_(f32) = G_FCONSTANT float 0.0
%p:_(i1) = G_FCMP floatpred(olt), %x(f32), %c
%r:_(f32) = G_SELECT %p, %c, %x
$s0 = COPY %r(f32)
RET_ReallyLR implicit $s0"""
        dst = src.replace("%c", "%constant").replace("0.0", "f0x00000000")

        def status(text):
            return gisel.compare(src.splitlines(), text.splitlines(), None, {}, False, "",
                                 fixture=True, forward=True)["status"]

        self.assertEqual(status(dst), "NO_GMIR_CHANGE")
        for pattern, replacement in (("f0x00000000", "-0.0"), ("f0x00000000", "+nan(0x123)"),
                                     ("olt", "ole"), ("G_FCMP", "nsz G_FCMP"),
                                     ("%constant, %x", "%x, %constant")):
            self.assertEqual(status(dst.replace(pattern, replacement)), "PENDING")
        self.assertEqual(status(dst.replace("f0x00000000", "bad")), "UNSUPPORTED")
        self.assertEqual(status(dst.replace("$s0 = COPY", "$s1 = COPY")), "UNSUPPORTED")

    def test_fp_with_target_expansion(self):
        src = ["bb.0:", "%x:_(i32) = COPY $w0", "%c:_(f32) = G_FCONSTANT float 0.0",
               "%r:_(f32) = G_AMDGPU_CVT_F32_UBYTE1 %x", "$s0 = COPY %r(f32)", "$s1 = COPY %c(f32)"]
        dst = [line.replace("0.0", "f0x00000000") for line in src]
        row = gisel.compare(src, dst, None, {}, False, "", triple="amdgcn", fixture=True, forward=True)
        self.assertEqual(row["status"], "PENDING")

    def test_diff(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            a, b = d/"a.mir", d/"b.mir"
            a.write_text(dump(BODY))
            b.write_text(dump(HEAD))
            # The native importer rejects incomplete MIR before comparing the effects.
            cmd = [gisel.BIN, "diff", a, b, "--output"]
            incomplete = subprocess.run([*cmd, d/"incomplete"], capture_output=True, text=True)
            self.assertEqual(incomplete.returncode, 2)
            self.assertIn("LLVM_MIR_INPUT", incomplete.stderr)
            header = '--- |\n  target triple = "aarch64"\n  define void @f() { ret void }\n...\n'
            for path, body in ((a, BODY), (b, HEAD)):
                path.write_text(header + dump(body.replace("bb.0:", "bb.0:\n  liveins: $x0, $x1")))
            data = json.loads(subprocess.check_output([*cmd, d/"out"], stderr=subprocess.PIPE))
            self.assertEqual(data["engine"], "llvm-cpp")
            self.assertEqual(data["counts"], {"UNSUPPORTED": 1})
            self.assertEqual(data["runs"][0]["functions"]["f"]["reason"], "effects or flags")
            # The projected value slice is checked separately from the full function.
            row = gisel.compare(BODY.splitlines(), HEAD.splitlines(), None, None, False, "e")
            self.assertEqual(row["boundary"]["inputs"], ["load1"])
            result = check_slice(d, row)
            self.assertEqual(result["scope"], "ValueSlice")
            self.assertEqual(result["status"], "PROVED")
            for direction in ("forward", "reverse"):
                self.assertEqual(result[direction]["replay"], "ACCEPTED")

    def test_slice(self):
        decl, a, b, info = project(BODY.splitlines(), HEAD.splitlines(), False)
        self.assertEqual(decl, "inputs %in0:_(i32)\n")
        self.assertIn("G_ADD", a)
        self.assertEqual(b, "ret %in0\n")
        self.assertEqual([x[0] for x in info["memory"]], ["load", "store"])

    def test_memory_boundary(self):
        changes = [
            HEAD.replace("%1(p0)", "%12(p0)"),
            HEAD.replace("%12(p0)", "%1(p0)"),
            HEAD.replace("load (", "volatile load ("),
            HEAD.replace("load (", "monotonic load ("),
            HEAD.replace("store (i32)", "store (i16)"),
            HEAD.replace("RET_", "G_STORE %2(i32), %1(p0) :: (store (i32))\nRET_"),
            HEAD.replace("G_ADD", "G_UNKNOWN"),
            HEAD.replace("G_ADD", "G_UDIV"),
            HEAD.replace("%4:_", "%3:_"),
            HEAD.replace("%1:_", "%5:_"),
        ]
        for head in changes:
            with self.subTest(head=head), self.assertRaises(gisel.Unsupported):
                project(BODY.splitlines(), head.splitlines(), False)

    def test_volatile_events(self):
        left = BODY.replace("load (", "volatile load (").splitlines()
        right = HEAD.replace("load (", "volatile load (").splitlines()
        _, _, _, info = project(left, right, False)
        self.assertEqual(info["memory"][0][0], "volatile load")
        vector = WIDE.replace("i24", "<3 x i16>").replace("load (", "volatile load (")
        for other in (vector.replace("3 x", "4 x"), vector.replace("volatile ", ""),
                      SPLIT.replace("load (", "volatile load (")):
            with self.subTest(other=other), self.assertRaisesRegex(gisel.Unsupported, "volatile events"):
                project(vector.splitlines(), other.splitlines(), False, little=True)

    def test_anyext_address(self):
        shared = """bb.0:
liveins: $x0
%p:_(p0) = COPY $x0
%u:_(i32) = G_CONSTANT i32 0
%a:_(i64) = G_ANYEXT %u(i32)
%k:_(i64) = G_CONSTANT i64 63
%x:_(i64) = G_LSHR %a, %k(i64)
%q:_(p0) = G_PTR_ADD %p, %x(i64)
%v:_(i8) = G_LOAD %q(p0) :: (volatile load (i8))
%w:_(i8) = G_LOAD %q(p0) :: (volatile load (i8))
%z:_(i32) = G_ZEXT %w(i8)
$w0 = COPY %z(i32)
RET_ReallyLR implicit $w0"""
        split = shared.replace("%w:_(i8) = G_LOAD %q", """%b:_(i64) = G_ANYEXT %u(i32)
%y:_(i64) = G_LSHR %b, %k(i64)
%r:_(p0) = G_PTR_ADD %p, %y(i64)
%w:_(i8) = G_LOAD %r""")
        with self.assertRaisesRegex(gisel.Unsupported, "volatile events"):
            project(shared.splitlines(), split.splitlines(), False)
        project(shared.replace("G_ANYEXT", "G_ZEXT").splitlines(),
                split.replace("G_ANYEXT", "G_ZEXT").splitlines(), False)

    def test_split_load(self):
        for order, expected in [("E", "SLICE_PROVED"), ("e", "SLICE_REFUTED")]:
            with self.subTest(order=order), tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                row = gisel.compare(WIDE.splitlines(), SPLIT.splitlines(), None, None, False, order)
                self.assertEqual(row["boundary"]["inputs"], ["byte0", "byte1", "byte2"])
                result = check_slice(d, row)
                self.assertEqual(result["status"], expected.removeprefix("SLICE_"))
                for direction in ("forward", "reverse"):
                    self.assertEqual(result[direction]["replay"], "ACCEPTED")

    def test_split_store(self):
        for little, expected in [(False, "SLICE_PROVED"), (True, "SLICE_REFUTED")]:
            with self.subTest(little=little), tempfile.TemporaryDirectory() as tmp:
                result = gisel.compare(STORE.splitlines(), STORE_PARTS.splitlines(),
                                       Path(tmp), {}, False, "e" if little else "E")
                result = check_slice(Path(tmp), result)
                self.assertEqual(result["status"], expected.removeprefix("SLICE_"), result)
                for direction in ("forward", "reverse"):
                    self.assertEqual(result[direction]["replay"], "ACCEPTED")
        for old, new in [("i64 2", "i64 1"), ("align 2", "align 4"),
                         ("store (s8)", "volatile store (s8)")]:
            with self.assertRaises(gisel.Unsupported):
                project(STORE.splitlines(), STORE_PARTS.replace(old, new).splitlines(),
                        False, little=False)

    def test_split_offsets(self):
        parts = STORE_PARTS.replace("= G_PTR_ADD", "= nuw inbounds G_PTR_ADD").replace(
            "(s8), align", "(s8) into unknown-address + 2, align")
        def compare(text, order):
            return gisel.compare(STORE.splitlines(), text.splitlines(), None, None, False,
                                 order, forward=True)
        good = compare(parts, "E")
        self.assertEqual(good["status"], "SLICE_PENDING", good)
        self.assertIn("defined", good["boundary"]["memory"]["assumption"])
        self.assertEqual(compare(parts.replace("+ 2", "+ 1"), "E")["status"], "UNSUPPORTED")
        self.assertEqual(compare(parts.replace("into", "from"), "E")["status"], "UNSUPPORTED")
        from verify import verify_batch
        with tempfile.TemporaryDirectory() as tmp:
            results = verify_batch(Path(tmp), [good["obligation"], compare(parts, "e")["obligation"]], {})
            self.assertEqual([r["status"] for r in results], ["PROVED", "REFUTED"])

    def test_split_index_width(self):
        result = gisel.compare(WIDE.splitlines(), SPLIT.splitlines(), None, {}, False,
                               "e-p:64:64:64:32")
        self.assertEqual(result["status"], "UNSUPPORTED")
        self.assertIn("p0", result["reason"])

    def test_split_boundary(self):
        with self.assertRaises(gisel.Unsupported):
            project(WIDE.splitlines(), SPLIT.splitlines(), False)
        for old, new in [("i64 2", "i64 1"), ("i64 2", "i64 3"), ("$x0", "$x1"),
                         ("align 2", "align 4"), ("load (i8)", "volatile load (i8)"),
                         ("load (i8)", "load (i8) from %ir.p")]:
            with self.subTest(new=new), self.assertRaises(gisel.Unsupported):
                project(WIDE.splitlines(), SPLIT.replace(old, new).splitlines(), False, little=False)

    def test_extending_load(self):
        from mir import read_rewrite
        for ext in ("SEXT", "ZEXT"):
            folded = WIDE.replace("G_LOAD", "G_"+ext+"LOAD").replace("load (i24)", "load (i16)")
            plain = folded.replace("%1:_(i24) = G_"+ext, "%2:_(i16) = G_")
            plain = plain.replace("$w0 =", f"%1:_(i24) = G_{ext} %2(i16)\n$w0 =")
            decl, a, b, info = project(plain.splitlines(), folded.splitlines(), False)
            self.assertEqual(info["memory"][0][1], "i16")
            _, dag, _ = read_rewrite(decl + a + "=>\n" + b)
            self.assertEqual(*dag["outputs"][0])
            self.assertEqual(dag["nodes"][0][0], "G_"+ext)
            for bad in (folded.replace("i16", "i24"), folded.replace("align 4", "align 2"),
                        folded.replace("load (", "volatile load (")):
                with self.assertRaises(gisel.Unsupported):
                    project(plain.splitlines(), bad.splitlines(), False)

    def test_multiple_memory_operands(self):
        for op in ("G_LOAD", "G_SEXTLOAD", "G_ZEXTLOAD", "G_STORE"):
            kind = "store" if op == "G_STORE" else "load"
            ty = "i16" if "EXT" in op else "i32"
            mmo = f"({kind} ({ty}), align 4)"

            def duplicate(body):
                if kind == "load":
                    body = body.replace("G_LOAD", op)
                return body.replace(f"({kind} (i32))", f"{mmo}, {mmo}").splitlines()

            with self.subTest(op=op), self.assertRaisesRegex(gisel.Unsupported, "one memory operand"):
                project(duplicate(BODY), duplicate(HEAD), False)

    def test_mmo(self):
        left = BODY.splitlines()
        right = BODY.replace("load (i32)", "load (i32), align 16").splitlines()
        result = gisel.compare(left, right, None, {}, False, "e")
        self.assertEqual(result["status"], "MEMORY_OPERAND_CHANGE")
        self.assertEqual(result["changes"][0]["line"], 4)

    def test_division_normalization(self):
        signed = """undefined division
inputs %x:_(i32), %y:_(i32)
%a:_(i32) = G_AND %x, i32 2147483647
%b:_(i32) = G_AND %y, i32 2147483647
%q:_(i32) = G_SDIV %a, %b
ret %q
=>
%a:_(i32) = G_AND %x, i32 2147483647
%b:_(i32) = G_AND %y, i32 2147483647
%q:_(i32) = G_UDIV %a, %b
ret %q
"""
        power = """undefined division
inputs %x:_(i32), %y:_(i8)
%d:_(i32) = G_SHL i32 16, %y
%q:_(i32) = G_UDIV %x, %d
ret %q
=>
%s:_(i8) = G_ADD %y, i8 4
%q:_(i32) = G_LSHR %x, %s
ret %q
"""
        with tempfile.TemporaryDirectory() as tmp:
            for good, bad in [(signed, signed.replace("G_AND %x, i32 2147483647", "G_AND %x, i32 4294967295")),
                              (power, power.replace("i8 4", "i8 5"))]:
                ok = check_slice(tmp, dict(obligation=good))["forward"]
                self.assertEqual((ok["status"], ok["replay"]), ("PROVED", "ACCEPTED"))
                failed = check_slice(tmp, dict(obligation=bad))["forward"]
                self.assertEqual((failed["status"], failed["replay"]), ("REFUTED", "ACCEPTED"))
                observed = failed["proof"]["observed"]
                self.assertTrue(observed["guard"])
                quotient, defined = observed["outputs"]
                self.assertEqual(defined[0], "1")
                self.assertNotEqual(quotient[0], "poison")
                self.assertNotEqual(*quotient)

    def test_population_legalization(self):
        scalar = """inputs %x:_(i32)
%a:_(i16) = G_TRUNC %x
%b:_(i16) = G_CTPOP %a
%r:_(i32) = G_ZEXT %b
ret %r
=>
%m:_(i32) = G_AND %x, i32 65535
%r:_(i32) = G_CTPOP %m
ret %r
"""
        lanes = """inputs %v:_(<2 x i16>)
%r:_(<2 x i16>) = G_CTPOP %v
ret %r
=>
%x:_(i16), %y:_(i16) = G_UNMERGE_VALUES %v
%a:_(i32) = G_ZEXT %x
%b:_(i32) = G_ZEXT %y
%c:_(i32) = G_CTPOP %a
%d:_(i32) = G_CTPOP %b
%e:_(i16) = G_TRUNC %c
%f:_(i16) = G_TRUNC %d
%r:_(<2 x i16>) = G_BUILD_VECTOR %e, %f
ret %r
"""
        with tempfile.TemporaryDirectory() as tmp:
            for good, bad in [(scalar, scalar.replace("65535", "32767")),
                              (lanes, lanes.replace("%e, %f", "%f, %e"))]:
                result = check_slice(tmp, dict(obligation=good))
                self.assertEqual(result["status"], "PROVED")
                self.assertEqual(result["forward"]["replay"], "ACCEPTED")
                failed = check_slice(tmp, dict(obligation=bad))["forward"]
                self.assertEqual((failed["status"], failed["replay"]), ("REFUTED", "ACCEPTED"))
                outputs = failed["proof"]["observed"]["outputs"]
                if good == scalar:
                    self.assertTrue(int(failed["proof"]["witness"]["%x"][0], 16) & 0x8000)
                else:
                    (a, b), (c, d) = outputs
                    self.assertNotEqual(a, b)
                    self.assertEqual((a, b), (d, c))

    def test_bit_equalities(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            for a,b in [("G_MUL %x, i32 8", "G_SHL %x, i16 3"),
                        ("G_UBFX %x, i32 0, i32 8", "G_AND %x, i32 255")]:
                text = (f"inputs %x:_(i32)\n%a:_(i32) = {a}\nret %a\n=>\n"
                        f"%b:_(i32) = {b}\nret %b\n")
                result = check_slice(d, dict(obligation=text))
                self.assertEqual(result["status"], "PROVED")

    def test_vector_index_width(self):
        from mir import GFX1100, read_rewrite
        for op, ty, args in [("G_EXTRACT_VECTOR_ELT", "i32", "%v"),
                             ("G_INSERT_VECTOR_ELT", "<2 x i32>", "%v, i32 7")]:
            def lines(width):
                return ["bb.0:", "%v:_(<2 x i32>) = COPY $d0",
                        f"%i:_(i{width}) = G_CONSTANT i{width} 1",
                        f"%r:_({ty}) = {op} {args}, %i", f"$d0 = COPY %r({ty})"]

            for triple, width, other in [("aarch64-linux-gnu", 64, 32), ("amdgcn-amd-amdhsa", 32, 64)]:
                good, bad = lines(width), lines(other)
                gisel.lower_instructions(good, triple)
                for a, b in [(good, bad), (bad, good)]:
                    result = gisel.compare(a, b, None, {}, False, "e", fixture=True, triple=triple)
                    self.assertEqual(result["status"], "UNSUPPORTED")
                    self.assertIn("vector index", result["reason"])
            for width in (32, 64):
                side = "\n".join([*lines(width)[2:4], "ret %r", ""])
                text = f"target {GFX1100}\ninputs %v:_(<2 x i32>)\n" + side + "=>\n" + side
                if width == 32:
                    read_rewrite(text)
                else:
                    with self.assertRaisesRegex(gisel.Unsupported, "vector index"):
                        read_rewrite(text)

    def test_target_expansion(self):
        from mir import read_rewrite
        for op in ("ASHR", "LSHR"):
            ty = "<4 x i32>"
            body = [f"%1:_({ty}) = G_V{op} %0({ty}), 1"]
            code, ops = gisel.lower_instructions(body, "aarch64-linux-gnu")
            self.assertEqual(ops, ["G_V" + op])
            expected = f"%n:_({ty}) = G_SPLAT_VECTOR i32 1\n%r:_({ty}) = G_{op} %0, %n\nret %r"
            text = f"inputs %0:_({ty})\n" + "\n".join(code) + "\nret %1\n=>\n" + expected
            _, dag, _ = read_rewrite(text)
            self.assertEqual(*dag["outputs"][0])
            for triple, amount in [("amdgcn", 1), ("", 1), ("aarch64", 0), ("aarch64", 32)]:
                with self.assertRaises(gisel.Unsupported):
                    gisel.lower_instructions([body[0][:-1]+str(amount)], triple)

        for byte in range(4):
            op = f"G_AMDGPU_CVT_F32_UBYTE{byte}"
            body = [f"%1:_(f32) = {op} %0(i32)"]
            code, ops = gisel.lower_instructions(body, "amdgpu8.03-amd-amdhsa")
            self.assertEqual(ops, [op])
            expected = (f"%n:_(i32) = G_UBFX %0, i32 {8*byte}, i32 8\n"
                        "%r:_(f32) = G_UITOFP %n\nret %r")
            text = "inputs %0:_(i32)\n" + "\n".join(code) + "\nret %1\n=>\n" + expected
            _, dag, _ = read_rewrite(text)
            self.assertEqual(*dag["outputs"][0])
            with self.assertRaises(gisel.Unsupported):
                gisel.lower_instructions(body, "aarch64")

        code, ops = gisel.lower_instructions(["%1:_(f32) = G_FCONSTANT float f0x80000000"], "")
        self.assertEqual(ops, ["G_FCONSTANT"])
        self.assertEqual(code, ["%1:_(f32) = G_CONSTANT i32 0x80000000"])
