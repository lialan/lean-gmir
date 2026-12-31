"""Pairs that need the meaning of a vector index, of poison and of a floating-point comparison."""
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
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


EXPECTED = dict(valid="PROVED", valid_reverse="PROVED", outside="PROVED", outside_reverse="REFUTED",
                poison="PROVED", poison_reverse="REFUTED", strict_zero="REFUTED")


@fx.real_library_check
class SharedSemantics(unittest.TestCase):
    def test_verdicts(self):
        with tempfile.TemporaryDirectory() as tmp:
            texts = [fx.module({k: p[i] for k, p in pairs()}) for i in (0, 1)]
            functions, manifests = run_texts(Path(tmp) / "functions", texts)
            self.assertEqual({k: (r["scope"], r["status"]) for k, r in functions.items()},
                             {k: ("Function", v) for k, v in EXPECTED.items()})
            self.assertEqual([x["status"] for x in manifests], ["ACCEPTED"] * len(EXPECTED))
