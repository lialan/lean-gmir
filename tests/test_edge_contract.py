"""Phase 2.10.4. Only the raw function entry supplies defined physical live-ins."""
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
import legal_mir
import memory_cases
from test_region_compose import diamonds, spin
from test_region_lean_binding import joined
from test_region_report import replay
from test_regions import RETURN, gmir


def cut(flag):
    return ["bb.0:", "%0:_(i32) = COPY $vgpr0", "%3:_(i32) = G_CONSTANT i32 1", "%4:_(i32) = G_CONSTANT i32 255",
            f"%1:_(i32) = {flag}G_ADD %0, %3", "G_BR %bb.1", "bb.1:", "%2:_(i32) = G_AND %1, %4",
            "$vgpr0 = COPY %2(i32)", RETURN]


def unreachable(new):
    # bb.1 would distinguish the masks, but its guard requires x != x.
    return [s.replace("%0(i32), %2", "%0(i32), %0").replace("i32 15", "i32 14" if new else "i32 15")
            for s in diamonds(1, new)]


def inverted(pred):
    return ["bb.0:", "%0:_(i32) = COPY $vgpr0", "%1:_(i32) = G_CONSTANT i32 0",
            f"%2:_(i1) = G_ICMP intpred({pred}), %0(i32), %1", "G_BRCOND %2(i1), %bb.1", "G_BR %bb.1",
            "bb.1:", "$vgpr0 = COPY %0(i32)", RETURN]


def examples():
    common = cut("nsw ")[:-2]
    suffix = ["$vgpr0 = COPY %5(i32)", RETURN]
    return dict(
        single=([*fx.block("%r = G_ADD %x, %x", "%r", entry=1), RETURN],
                [*fx.block("%r = G_SHL %x, #1", "%r", entry=1), RETURN], "PROVED"),
        inverted=(inverted("eq"), inverted("ne"), "PROVED"),
        diamond=(diamonds(1, False), diamonds(1, True), "PROVED"),
        loop=(spin(False, True), spin(True, True), "PROVED"),
        stores=memory_cases.build()["loop"],
        swapped=(joined(False), joined(True, swapped=True), "REFUTED"),
        overflow=(cut(""), cut("nsw "), "REFUTED"),
        boundary=([*common, "%5:_(i32) = G_CONSTANT i32 0", *suffix],
                  [*common, "%5:_(i32) = G_XOR %2, %2", *suffix], "REFUTED"),
        dead_arm=(unreachable(False), unreachable(True), "PROVED"))


class Edge(unittest.TestCase):
    @fx.real_library_check
    def test_functions(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = [root / name for name in ("old.mir", "new.mir")]
            pairs = examples()
            for k, path in enumerate(paths):
                text = fx.module({name: pair[k] for name, pair in pairs.items()}, legalized=False)
                self.assertIsNone(legal_mir.errors(fx.LLC, text))
                path.write_text(text)
            out = root / "out"
            run = gmir("diff", *paths, "--forward", "--output", out)
            native_report.completed(run)
            rows = native_report.functions(out)
            again = {x["name"]: x for x in native_report.accepted(out, replay(out))}
            for name, (_, _, want) in pairs.items():
                with self.subTest(name=name):
                    row = rows[name]
                    self.assertEqual((row["status"], row["scope"]), (want, "Function"), row.get("reason"))
                    self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
                    self.assertEqual(again[name]["function"], row["function"])
                    if name in ("overflow", "boundary"):
                        # The only register value whose sum with 1 has a signed overflow.
                        self.assertEqual(row["function"]["inputs"], {"$vgpr0": 0x7fffffff})
