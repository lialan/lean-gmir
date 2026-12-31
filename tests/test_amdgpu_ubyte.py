"""gfx1250 opcode batch Ubyte. Check the four byte selectors against the frozen pass output."""
import json
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import families
import region_program
from test_choice_production import run_texts
from test_smin3 import TARGET
from tests.gfx1250.capture import verify

BYTE = "G_AMDGPU_CVT_F32_UBYTE"
RETURN = ["$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"]


def pairs():
    live = ["%x = COPY $vgpr0"]
    byte = [*live, f"%r = {BYTE}0 %x"]
    yield ("sign", [*live, "%b:_(i8) = G_TRUNC %x(i32)", "%s = G_SEXT %b(i8)", "%r = G_SITOFP %s(i32)"],
           byte, "REFUTED")
    yield "mask", [*live, "%b = G_AND %x, #127", "%r = G_UITOFP %b(i32)"], byte, "REFUTED"
    yield ("direction", [*live, "%s = G_SHL %x, #8", f"%r = {BYTE}0 %s"],
           [*live, f"%r = {BYTE}1 %x"], "REFUTED")
    use = ["G_BR %bb.1", "bb.1:", "%r = G_ADD %s, #1"]
    yield ("blocks", [*live, "%a = G_LSHR %x, #24", "%s = G_UITOFP %a(i32)", *use],
           [*live, f"%s = {BYTE}3 %x", *use], "PROVED")
    yield "poison", byte, [*live, "%p = G_LSHR %x, #32", f"%r = {BYTE}0 %p"], "REFUTED"
    # Every defined conversion would agree with the source after this mask.
    yield ("masked_poison", [*live, "%r = G_AND %x, #0"],
           [*live, "%p = G_LSHR %x, #32", f"%b = {BYTE}0 %p", "%r = G_AND %b, #0"], "REFUTED")

    narrow = [*live, "%n:_(i16) = G_TRUNC %x(i32)"]
    zext, anyext = ([*narrow, f"%z = {op} %n(i16)"] for op in ("G_ZEXT", "G_ANYEXT"))
    yield ("low", [*zext, "%b = G_AND %z, #255", "%r = G_UITOFP %b(i32)"],
           [*anyext, f"%r = {BYTE}0 %z"], "PROVED")
    yield "high", [*zext, f"%r = {BYTE}2 %z"], [*anyext, f"%r = {BYTE}2 %z"], "REFUTED"
    both = [f"%b = {BYTE}0 %z", "%r = G_XOR %b, %z"]
    yield "other_use", [*zext, *both], [*anyext, *both], "REFUTED"

    # Two original reads have independent choices. Each expansion reads the chosen word once.
    undef = "%u:vgpr_32(i32) = IMPLICIT_DEF"
    combine = "%r = G_XOR %s, %t"
    reads = [undef, f"%s = {BYTE}0 %u", f"%t = {BYTE}0 %u", combine]
    yield ("picks", [undef, "%a = G_AND %u, #255", "%s = G_UITOFP %a(i32)",
                     "%b = G_AND %u, #255", "%t = G_UITOFP %b(i32)", combine], reads, "PROVED")
    yield "shared", ["%r = G_CONSTANT i32 0"], reads, "REFUTED"


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name) / "pairs"
        texts = [fx.module({name: fx.number(body[side] + RETURN) for name, *body, _ in pairs()})
                 for side in (0, 1)]
        for text in texts:
            verify(fx.LLC, TARGET, text.encode())
        cls.rows, checked = run_texts(cls.root, texts)
        cls.again = {r["name"]: r for r in checked}

    def evidence(self, name):
        path, = self.root.glob(f"out/evidence/*-{name}")
        return path

    def test_results(self):
        for name, _, _, expected in pairs():
            with self.subTest(name=name):
                row, again = self.rows[name], self.again[name]
                self.assertEqual((row["status"], row["scope"], row["function"]["status"]),
                                 (expected, "Function", expected))
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                 ("ACCEPTED", expected, expected))
                self.assertEqual(row["semanticExtensions"], again["semanticExtensions"])
                model, = row["semanticExtensions"]
                self.assertTrue(all(op.startswith(BYTE) for op in model["operations"]))
        for name in ("sign", "mask"):
            self.assertTrue(self.rows[name]["function"]["inputs"]["$vgpr0"] & 128)
        self.assertTrue(self.rows["direction"]["function"]["inputs"]["$vgpr0"] & 0xff00)
        composition = json.loads((self.evidence("blocks") / "composition.json").read_bytes())
        self.assertEqual(len(composition["blocks"]), 2)

    def test_typed_conversion_and_scan(self):
        # Keep both physical observations across a block edge. Only the selector changes in the refutation.
        def body(k, after):
            convert = [f"%r:_(f32) = {BYTE}{k} %x"] if after else ["%s = G_LSHR %x, #24", "%r:_(f32) = G_UITOFP %s(i32)"]
            count = ["%n = G_AMDGPU_FFBH_U32 %y", "%c = G_UMIN %n, #32"] if after else ["%c = G_CTLZ %y"]
            return fx.number(["%x = COPY $vgpr0", "%y = COPY $vgpr1", *convert, "G_BR %bb.1", "bb.1:", *count,
                              "$vgpr0 = COPY %r(f32)", "$vgpr1 = COPY %c(i32)", "S_ENDPGM 0, implicit $vgpr0, implicit $vgpr1"])

        cases = {"high_byte": (3, "PROVED", region_program.RESTRICTED),
                 "wrong_byte": (2, "REFUTED", region_program.REFUTATION)}
        texts = [fx.module({name: body(k, after) for name, (k, _, _) in cases.items()}) for after in (False, True)]
        for text in texts:
            verify(fx.LLC, TARGET, text.encode())
        rows, checked = run_texts(self.root.parent / "typed", texts)
        replay = {r["name"]: r for r in checked}
        for name, (k, expected, theorem) in cases.items():
            row, again = rows[name], replay[name]
            self.assertEqual((row["status"], row["scope"], row["direction"]), (expected, "Function", "new_refines_old"))
            self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", expected))
            for result in (row, again):
                self.assertEqual((result["function"]["status"], result["function"]["theorem"]), (expected, theorem))
                self.assertEqual(result["semanticExtensions"], [
                    families.dependency("amdgpu-gmir-v1", {BYTE + str(k), "G_AMDGPU_FFBH_U32"})])
            for side in ("old", "new"):
                self.assertEqual([obs[side]["loc"] for obs in row["observations"]], ["$vgpr0", "$vgpr1"])
        x = rows["wrong_byte"]["function"]["inputs"]["$vgpr0"]
        self.assertNotEqual(x >> 24, (x >> 16) & 255)
