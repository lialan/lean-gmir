"""Phase 2.10.3 vector-to-word store proofs and legal counterexamples in one sequential context."""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import legal_mir
import native_report
import region_fixtures as fx
import region_replay
from pass_captures import functions
from test_regions import gmir

FIXTURES = fx.ROOT / "tests/gmir/fixtures/memory/packing"
TARGET = ["-mtriple=amdgcn-amd-amdhsa", "-mcpu=gfx1250"]
PACKED_THEOREM = "GMIR.MemoryProgram.RefinesOn ⟨[]⟩ Memory.old Memory.new (GMIR.EntryContract.Holds Memory.inputs)"
PIN = "37a1706d0eac1774701a0a44d9fb4fa542f56fde"
SOURCE = "llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-store.mir"
REAL = {f"test_store_global_v4s8_align{a}": "PROVED" for a in (1, 2, 4)}
CONTROLS = {
    "shift9": ("REFUTED", dict(second=9)),
    "swap01": ("REFUTED", dict(swap=True)),
    "mask254": ("REFUTED", dict(mask=254)),
    "strict_nsw": ("REFUTED", dict(nsw=True)),
    "freeze_lanes": ("PROVED", dict(nsw=True, early=True)),
    "freeze_word": ("REFUTED", dict(nsw=True, late=True)),
}


def control(after, *, second=8, swap=False, mask=255, nsw=False, early=False, late=False):
    """Build a pair before legalization. Only the target packs or freezes."""
    code = ["%ptr:_(p1) = COPY $vgpr0_vgpr1", *[f"%x{i} = COPY $vgpr{i + 2}" for i in range(4)]]
    lanes = [f"%x{i}" for i in range(4)]
    if nsw:
        code.append("%sum = nsw G_ADD %x1, #1")
        lanes[1] = "%sum"
    if not after:
        operands = ", ".join(x + "(i32)" for x in lanes)
        return fx.number([*code, "%v:_(<4 x i32>) = G_BUILD_VECTOR " + operands,
                          "%b:_(<4 x i8>) = G_TRUNC %v(<4 x i32>)",
                          "G_STORE %b(<4 x i8>), %ptr(p1) :: (store (<4 x i8>), align 1, addrspace 1)"])
    if swap:
        lanes[0], lanes[1] = lanes[1], lanes[0]
    if early:
        code.extend(f"%f{i} = G_FREEZE {x}" for i, x in enumerate(lanes))
        lanes = [f"%f{i}" for i in range(4)]
    code.append(f"%p0 = G_AND {lanes[0]}, #{mask}")
    for i, shift in enumerate((second, 16, 24), 1):
        code.extend([f"%b{i} = G_AND {lanes[i]}, #255", f"%s{i} = G_SHL %b{i}, #{shift}",
                     f"%p{i} = G_OR %p{i - 1}, %s{i}"])
    if late:
        code.append("%word = G_FREEZE %p3")
    value = "%word" if late else "%p3"
    return fx.number([*code, f"G_STORE {value}(i32), %ptr(p1) :: (store (i32), align 1, addrspace 1)"])


def controls(after):
    return fx.module({name: control(after, **opts) for name, (_, opts) in CONTROLS.items()})


def capture(llc, llvm, run_pass):
    """Run one pass of llc with a stable input filename and the same document split."""
    source = subprocess.check_output(["git", "-C", llvm, "show", f"{PIN}:{SOURCE}"])
    data = subprocess.check_output([llc, *TARGET, "-global-isel-abort=0",
                                    f"-run-pass={run_pass}", "-x", "mir", "-", "-o", "-"], input=source)
    header, docs = functions(data.decode())
    return header + "".join(docs[k] for k in REAL)


class Stores(unittest.TestCase):
    def test_controls(self):
        for side in ("before", "after"):
            self.assertEqual((FIXTURES / f"controls.{side}.mir").read_text(), controls(side == "after"))

    def test_store_theorems(self):
        subprocess.run(["lake", "env", "lean", "tests/packing/Store.lean"], cwd=fx.ROOT, check=True)

    def test_real_captures(self):
        for side, sha in (("before", "17e7ec5ccd19fc9e05c62c60664ca682e138452ffcc2d96aa2ca512bf24e4cdf"),
                          ("after", "7b4b527ebc867c166c64e17c81cace8475c99a2b13a5d68a0553f1b2686f8798")):
            self.assertEqual(hashlib.sha256((FIXTURES / f"real.{side}.mir").read_bytes()).hexdigest(), sha)
        if not os.environ.get("LLVM_SRC") or not fx.LLC:
            if os.getenv("GMIR_LONG") or os.getenv("GITHUB_ACTIONS"):
                self.fail("requires LLVM_SRC and LLC")
            self.skipTest("capture regeneration needs LLVM_SRC and LLC")
        header = Path(fx.LLC).resolve().parents[1] / "include/llvm/Support/VCSRevision.h"
        self.assertIn(PIN, header.read_text())
        for side, run_pass in (("before", "none"), ("after", "legalizer")):
            expected = capture(fx.LLC, os.environ["LLVM_SRC"], run_pass)
            self.assertEqual((FIXTURES / f"real.{side}.mir").read_bytes(), expected.encode())

    def test_machine_verifier(self):
        self.assertTrue(fx.LLC, "requires LLC")
        for group, names in (("real", REAL), ("controls", CONTROLS)):
            for side in ("before", "after"):
                with self.subTest(group=group, side=side):
                    text = (FIXTURES / f"{group}.{side}.mir").read_text()
                    self.assertEqual(set(functions(text)[1]), set(names))
                    self.assertIsNone(legal_mir.errors(fx.LLC, text))


@fx.real_library_check
class Production(unittest.TestCase):

    def test_two_bytes(self):
        """The prefix rule at another word width, with separate narrowings of physical copies."""
        before = ["%5:_(<2 x i16>) = G_BUILD_VECTOR %2(i16), %4(i16)",
                  "%6:_(<2 x i8>) = G_TRUNC %5(<2 x i16>)",
                  "G_STORE %6(<2 x i8>), %0(p1) :: (store (<2 x i8>), align 1, addrspace 1)"]
        after = ["%5:_(i16) = G_FREEZE %2", "%6:_(i16) = G_FREEZE %4",
                 "%7:_(i16) = G_CONSTANT i16 255", "%8:_(i16) = G_AND %5, %7", "%9:_(i16) = G_AND %6, %7",
                 "%10:_(i16) = G_CONSTANT i16 8", "%11:_(i16) = G_SHL %9, %10(i16)", "%12:_(i16) = G_OR %8, %11",
                 "G_STORE %12(i16), %0(p1) :: (store (i16), align 1, addrspace 1)"]
        with tempfile.TemporaryDirectory() as tmp:
            paths = [Path(tmp) / f"{side}.mir" for side in ("old", "new")]
            for path, code in zip(paths, (before, after)):
                body = ["%0:_(p1) = COPY $vgpr6_vgpr7",
                        "%1:_(i32) = COPY $vgpr9", "%2:_(i16) = G_TRUNC %1(i32)",
                        "%3:_(i32) = COPY $vgpr8", "%4:_(i16) = G_TRUNC %3(i32)", *code]
                lds = [line.replace("p1)", "p3)").replace("addrspace 1", "addrspace 3")
                       .replace("$vgpr6_vgpr7", "$vgpr6").replace("G_AND %5, %7", "G_AND %7, %5")
                       .replace("G_OR %8, %11", "G_OR %11, %8") for line in body]
                text = fx.module({"two": body, "lds": [*lds, "%13:_(i32) = G_CONSTANT i32 7"]})
                self.assertIsNone(legal_mir.errors(fx.LLC, text))
                path.write_text(text)
            out = Path(tmp) / "out"
            run = gmir("diff", *paths, "--forward", "--output", out)
            native_report.completed(run)
            rows = native_report.functions(out)
            self.assertEqual(set(rows), {"two", "lds"})
            for row in rows.values():
                self.assertEqual((row["scope"], row["status"]), ("Function", "PROVED"), row.get("function"))
            answers = region_replay.strict(out)["manifests"]
            self.assertEqual(len(answers), 2)
            for answer in answers:
                self.assertEqual(answer["status"], "ACCEPTED")
                self.assertEqual(answer["function"]["theorem"], PACKED_THEOREM)
