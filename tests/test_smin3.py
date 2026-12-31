"""Phase 2.11 A and F. Real, bank-selected GMIR at the function verifier boundary."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import native_report
import region_fixtures as fx
from test_region_report import replay
from test_regions import gmir

FIXTURE = fx.ROOT / "tests/gmir/fixtures/phase211-smin3"
TARGET = ["-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-mattr=+wavefrontsize32"]
PIN = "37a1706d0eac1774701a0a44d9fb4fa542f56fde"
RETURN = ["$vgpr0 = COPY %r(i32)", "S_ENDPGM 0, implicit $vgpr0"]


class VGPRPairs:
    """Run and replay both sides of a gfx1250 pair returning one i32 in vgpr0."""
    @classmethod
    def setUpClass(cls):
        from gfx1250.capture import verify
        from test_choice_production import run_texts

        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name) / "pairs"
        cls.texts = [fx.module({name: fx.number(body[side] + RETURN) for name, *body, _ in cls.pairs()})
                     for side in (0, 1)]
        for text in cls.texts:
            verify(fx.LLC, TARGET, text.encode())
        cls.rows, checked = run_texts(cls.root, cls.texts)
        cls.again = {r["name"]: r for r in checked}


class Baseline(unittest.TestCase):
    def test_regbank_combiner(self):
        header = Path(fx.LLC).resolve().parents[1] / "include/llvm/Support/VCSRevision.h"
        self.assertIn(PIN, header.read_text())
        for side in ("before", "after"):
            path = FIXTURE / f"{side}.mir"
            run = subprocess.check_output(
                [fx.LLC, *TARGET, "-global-isel=1", f"-stop-{side}=amdgpu-regbank-combiner",
                 "input.ll", "-o", "-"], cwd=FIXTURE)
            self.assertEqual(run, path.read_bytes())
            subprocess.run([fx.LLC, *TARGET, "-run-pass=none", "-verify-machineinstrs",
                            path, "-o", os.devnull], check=True)
            for width in (16, 32):
                self.assertEqual(run.count(f":vgpr(i{width}) = G_SMIN ".encode()), 2 if side == "before" else 0)
                self.assertEqual(run.count(f":vgpr(i{width}) = G_AMDGPU_SMIN3 ".encode()), int(side == "after"))
            self.assertEqual(run.count(b"SI_RETURN implicit $vgpr0"), 2)

    @fx.real_library_check
    def test_function_limit(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "result"
            run = gmir("diff", FIXTURE / "before.mir", FIXTURE / "after.mir", "--forward", "--output", out)
            native_report.completed(run)
            report = json.loads((out / "report.json").read_bytes())
            self.assertEqual(report["counts"], {"PROVED": 2})
            self.assertEqual(report["summary"]["attempted"], 2)
            checked = {r["name"]: r for r in native_report.accepted(out, replay(out))}
            self.assertEqual(checked.keys(), {"min16", "min32"})
            for name, row in native_report.functions(out).items():
                with self.subTest(name):
                    self.assertEqual((row["captureSource"], row["pairCheck"]), ("supplied", "not-run"))
                    self.assertEqual((row["status"], row["scope"], row["basis"]), ("PROVED", "Function", "function-theorem"))
                    self.assertTrue(native_report.stated(row["function"]), row["function"]["theorem"])
                    again = checked[name]
                    self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                     ("ACCEPTED", "PROVED", "PROVED"))
