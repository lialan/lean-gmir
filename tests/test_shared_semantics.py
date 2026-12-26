"""Exercise the same MIR through PR expectation and whole-function verification."""
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import float_env
import live_pr
import region_replay
import regions
from test_choice_production import run_texts


def pairs():
    vec = ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
           "%2:_(<2 x i32>) = G_BUILD_VECTOR %0(i32), %1(i32)"]
    one = "%3:_(i32) = G_CONSTANT i32 1"
    for key, step, value in [
            ("valid", "G_ADD %3, %4", 0), ("outside", "G_ADD %3, %4", 1),
            ("poison", "G_SHL %3, %4", 32)]:
        left = [*vec, one, f"%4:_(i32) = G_CONSTANT i32 {value}", f"%5:_(i32) = {step}",
                "%6:_(i32) = G_EXTRACT_VECTOR_ELT %2(<2 x i32>), %5(i32)", "$vgpr2 = COPY %6(i32)"]
        right = vec[:2] + ["$vgpr2 = COPY %1(i32)"]
        yield key, (left, right)
        yield key + "_reverse", (right, left)
    fp = ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = G_FCONSTANT float 0.0"]
    yield "strict_zero", ([*fp, "%2:_(i1) = G_FCMP floatpred(olt), %0(f32), %1",
                           "%3:_(f32) = G_SELECT %2(i1), %1, %0", "$vgpr1 = COPY %3(f32)"],
                          [*fp, "%2:_(f32) = G_FMAXIMUM %0, %1", "$vgpr1 = COPY %2(f32)"])


def local(name, old, new):
    checks = ["; CHECK-LABEL: name: " + name, "; CHECK: bb.0:", *["; CHECK-NEXT: " + s for s in new]]
    text = "# RUN: llc -mtriple=amdgcn-amd-amdhsa -run-pass=legalizer %s -o - | FileCheck %s\n" + fx.module({name: [*checks, *old]})
    run, = live_pr.analyze(dict(filename="s.mir", status="added"), text, None, {})
    return run.get("functions", {}).get(name, run)


@fx.real_library_check
class SharedSemantics(unittest.TestCase):
    def test_default_environment(self):
        text = fx.module({"f": ["%0:_(f32) = COPY $vgpr0"]})
        self.assertIsNone(float_env.expectation_gap(text, "f", "amdgcn"))
        for bad in (text.replace("@f()", "@g()"), text.replace("= { ", "= { strictfp "),
                    text.replace("= { ", "= { denormal_fpenv(preservesign) ")):
            reason = float_env.gap(bad, "f")
            self.assertTrue(reason)
            self.assertEqual(float_env.expectation_gap(bad, "f", "amdgcn"), reason)

    def test_projections(self):
        expected = dict(valid="PROVED", valid_reverse="PROVED", outside="PROVED", outside_reverse="REFUTED",
                        poison="PROVED", poison_reverse="REFUTED", strict_zero="REFUTED")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rows = {}
            batch = regions.Batch(root, "verify", cache=False)
            for name, pair in pairs():
                row = local(name, *pair)
                self.assertEqual(row["status"], "PENDING", row)
                batch.local(row["obligation"], name, name, rows.setdefault(name, {}).update)
            batch.finish()
            self.assertEqual({k: (r["scope"], r["status"]) for k, r in rows.items()},
                             {k: ("ValueSlice", v) for k, v in expected.items()})
            answer = region_replay.strict(root)
            self.assertEqual(answer["summary"]["skipped"], 0)
            self.assertEqual([x["status"] for x in answer["manifests"]], ["ACCEPTED"] * len(expected))
            texts = [fx.module({k: p[i] for k, p in pairs()}) for i in (0, 1)]
            functions, manifests = run_texts(root / "functions", texts)
            self.assertEqual({k: (r["scope"], r["status"]) for k, r in functions.items()},
                             {k: ("Function", v) for k, v in expected.items()})
            self.assertEqual([x["status"] for x in manifests], ["ACCEPTED"] * len(expected))
