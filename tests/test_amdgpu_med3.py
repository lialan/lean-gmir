"""gfx1250 opcode batch E. Function checks in addition to the frozen pairs."""
import unittest

import region_fixtures as fx
from test_smin3 import VGPRPairs


def pairs():
    x = "%x = COPY $vgpr0"
    live = [x, "%y = COPY $vgpr1", "%z = COPY $vgpr2"]
    undef = "%u:vgpr_32(i32) = IMPLICIT_DEF"
    use = ["G_BR %bb.1", "bb.1:", "%r = G_ADD %s, #1"]
    for order, lo in (("S", -12), ("U", 12)):
        op = f"G_AMDGPU_{order}MED3"
        yield ("blocks" + order, [x, f"%v = G_{order}MIN %x, #17", f"%s = G_{order}MAX %v, #{lo}", *use],
               [x, f"%s = {op} %x, #{lo}, #17", *use], "PROVED")
        yield ("exchange" + order, [*live, f"%r = {op} %x, %y, %z"],
               [*live, f"%r = {op} %x, %z, %y"], "PROVED")
        overflow = [x, "%a = nsw G_ADD %x, #1"]
        yield ("overflow" + order, [*overflow, f"%b = G_{order}MAX %a, #{lo}", f"%r = G_{order}MIN %b, #17"],
               [*overflow, f"%r = {op} %a, #{lo}, #17"], "PROVED")
        yield ("added_nsw" + order, [x, "%a = G_ADD %x, #1", f"%r = {op} %a, #{lo}, #17"],
               [*overflow, f"%r = {op} %a, #{lo}, #17"], "REFUTED")
        repeated = [undef, f"%r = {op} %u, #1, %u"]
        yield "pick" + order, [undef, "%r = G_OR %u, #0"], repeated, "PROVED"
        yield "escape" + order, ["%r = G_CONSTANT i32 0"], repeated, "REFUTED"
    # The two bounds are ordered only in the signed interpretation.
    yield ("invertedU", [x, "%v = G_UMAX %x, #-12", "%r = G_UMIN %v, #17"],
           [x, "%r = G_AMDGPU_UMED3 %x, #-12, #17"], "REFUTED")


@fx.real_library_check
class Production(VGPRPairs, unittest.TestCase):
    pairs = staticmethod(pairs)

    def test_functions(self):
        for name, _, _, expected in pairs():
            with self.subTest(name=name):
                row, again = self.rows[name], self.again[name]
                self.assertEqual((row["status"], row["scope"], (row["function"] or {}).get("status")),
                                 (expected, "Function", expected))
                self.assertEqual((again["status"], again["claim"]["status"], (again["function"] or {}).get("status")),
                                 ("ACCEPTED", expected, expected))
        self.assertGreater(self.rows["invertedU"]["function"]["inputs"]["$vgpr0"], 17)
        for order in "SU":
            self.assertEqual(self.rows["added_nsw" + order]["function"]["inputs"]["$vgpr0"], 0x7fffffff)
