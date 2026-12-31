"""gfx1250 opcode batch C. Additional function checks outside the frozen denominator."""
import json
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_region_report import replay
from test_regions import gmir
from test_smin3 import RETURN, VGPRPairs, PIN, TARGET
import test_scalar_pairs
from gfx1250.capture import verify

HIGH, LOW = "G_AMDGPU_FFBH_U32", "G_AMDGPU_FFBL_B32"


def pairs():
    live = ["%x = COPY $vgpr0"]
    yield "swap", [*live, f"%r = {HIGH} %x"], [*live, f"%r = {LOW} %x"], "REFUTED"
    wide = ["%x:_(i64) = COPY $vgpr0_vgpr1"]
    use = ["G_BR %bb.1", "bb.1:", "%r = G_ADD %s, #1"]
    yield ("blocks", [*wide, "%s = G_CTTZ %x(i64)", *use],
           [*wide, f"%n = {LOW} %x(i64)", "%s = G_UMIN %n, #64", *use], "PROVED")
    for op, count in ((HIGH, "G_CTLZ"), (LOW, "G_CTTZ")):
        yield ("zero_" + count, ["%r = G_CONSTANT i32 -1"],
               ["%x = G_CONSTANT i32 0", f"%r = {op} %x"], "PROVED")
        for kind, source in (("pick", ["%x:vgpr_32(i32) = IMPLICIT_DEF"]),
                             ("overflow", ["%a = COPY $vgpr0", "%x = nsw G_ADD %a, #1"])):
            yield (kind + "_" + count, [*source, f"%r = {count} %x"],
                   [*source, f"%n = {op} %x", "%r = G_UMIN %n, #32"], "PROVED")
        yield ("wrong_" + count, ["%r = G_CONSTANT i32 0"],
               ["%x:vgpr_32(i32) = IMPLICIT_DEF", f"%r = {op} %x"], "REFUTED")


def zero_poison_pairs():
    for op, count in ((HIGH, "G_CTLZ_ZERO_POISON"), (LOW, "G_CTTZ_ZERO_POISON")):
        for width, reg in ((32, "$vgpr0"), (64, "$vgpr0_vgpr1")):
            live = f"%x:_(i{width}) = COPY {reg}"
            generic = [live, f"%r = {count} %x(i{width})"]
            scan = f"{op} %x(i{width})"
            for kind, body in (("raw", [live, f"%r = {scan}"]),
                               ("cap", [live, f"%n = {scan}", f"%r = G_UMIN %n, #{width}"])):
                name = f"{kind}_{count}_{width}"
                yield name, (generic, body), "PROVED", reg
                yield name + "_back", (body, generic), "REFUTED", reg


@fx.real_library_check
class ZeroPoison(unittest.TestCase):
    def test_both_directions_and_strict_replay(self):
        # The synthetic capture names the commit required by revision-sensitive counts.
        # The pinned llc checks both modules independently of that declaration.
        compiler = test_scalar_pairs.Pinned.COMPILER
        self.assertEqual(compiler["commit"], PIN)
        cases = list(zero_poison_pairs())
        texts = {key: fx.module({name: fx.number(pair[side] + RETURN) for name, pair, _, _ in cases})
                 for side, key in enumerate(("before", "after"))}
        for text in texts.values():
            verify(fx.LLC, TARGET, text.encode())
        with tempfile.TemporaryDirectory() as tmp:
            source = fx.offline(Path(tmp) / "pair", dict(base=texts), compiler=compiler, name="legalizer")
            out = Path(tmp) / "out"
            run = gmir("offline", source, "--output", out, "--no-cache", "--kernel-only")
            self.assertEqual(run.returncode, 0, run.stderr)
            rows = native_report.functions(out)
            checked = {r["name"]: r for r in native_report.accepted(out, replay(out))}
            self.assertEqual(len(checked), 16)
            self.assertEqual(json.loads((out / "capture.json").read_bytes())["captureCompiler"], compiler)
            for name, _, expected, reg in cases:
                with self.subTest(name=name):
                    row, again = rows[name], checked[name]
                    self.assertEqual((row["status"], row["scope"], (row["function"] or {}).get("status")),
                                     (expected, "Function", expected))
                    self.assertEqual((again["status"], again["claim"]["status"], (again["function"] or {}).get("status")),
                                     ("ACCEPTED", expected, expected))
                    if expected == "REFUTED":
                        self.assertEqual(row["function"]["inputs"], {reg: 0})
                        self.assertEqual(again["function"]["inputs"], {reg: 0})


@fx.real_library_check
class Production(VGPRPairs, unittest.TestCase):
    pairs = staticmethod(pairs)

    def test_results(self):
        for name, _, _, expected in pairs():
            with self.subTest(name=name):
                row, again = self.rows[name], self.again[name]
                self.assertEqual((row["status"], row["scope"], (row["function"] or {}).get("status")),
                                 (expected, "Function", expected))
                self.assertEqual((again["status"], again["claim"]["status"], (again["function"] or {}).get("status")),
                                 ("ACCEPTED", expected, expected))
        row = self.rows["swap"]
        x = row["function"]["inputs"]["$vgpr0"]
        self.assertNotEqual(x, 0)
        self.assertNotEqual(32 - x.bit_length(), (x & -x).bit_length() - 1)
