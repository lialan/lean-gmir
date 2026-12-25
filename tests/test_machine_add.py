"""Reproduce the two gfx1250 snapshots underlying the isolated add proof."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import unittest

LLC = os.environ.get("LLC") or shutil.which("llc")
INPUT = Path(__file__).with_name("machine") / "add.ll"
ARGS = ["-mcpu=gfx1250", "-global-isel", "-global-isel-abort=1", "-verify-machineinstrs"]
RETURN = "SI_RETURN implicit $vgpr0, implicit $vgpr1, implicit $vgpr2"


class Snapshots(unittest.TestCase):
    def capture(self, stop, expected):
        mir = subprocess.check_output([LLC, *ARGS, "-stop-after=" + stop, INPUT, "-o", "-"], text=True)
        subprocess.run([LLC, "-x=mir", "-mcpu=gfx1250", "-run-pass=none", "-verify-machineinstrs",
                        "-o", os.devnull, "-"], input=mir, text=True, check=True)
        self.assertIn('"target-cpu"="gfx1250"', mir)
        body = mir.split("body:", 1)[1].splitlines()[1:]
        lines = [line.strip() for line in body if line.strip()]
        self.assertRegex(lines[0], r"^bb\.\d+ \(%ir-block.0\):$")
        self.assertEqual(lines[1:], ["liveins: $vgpr0, $vgpr1", *expected, RETURN, "..."])

    def test_isa(self):
        from machine.isa import Isa
        Isa("test_gfx1250").test_gfx1250()

    def test_add(self):
        self.assertTrue(LLC, "requires the pinned LLC")
        self.capture("legalizer", [
            "%0:_(i32) = COPY $vgpr0",
            "%1:_(i32) = COPY $vgpr1",
            "%10:_(i32) = G_ADD %0, %1",
            "$vgpr0 = COPY %0(i32)",
            "$vgpr1 = COPY %1(i32)",
            "$vgpr2 = COPY %10(i32)",
        ])
        self.capture("virt-reg-rewriter,2", [
            "renamable $vgpr2 = V_ADD_U32_e32 $vgpr0, $vgpr1, implicit $exec",
        ])
        asm = subprocess.check_output([LLC, *ARGS, "-show-mc-encoding", INPUT, "-o", "-"], text=True)
        self.assertEqual([line.split() for line in re.findall(r"^\s*(v_add.*)$", asm, re.M)],
                         ["v_add_nc_u32_e32 v2, v0, v1 ; encoding: [0x00,0x03,0x04,0x4a]".split()])
