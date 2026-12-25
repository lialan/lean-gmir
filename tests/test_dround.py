"""Pre-ISel verification of integral rounding and AMDGPU floating-point selection."""
import json
import os
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import region_fixtures as fx
import families
import float_verdicts
import float_wide
import mode_cases
import region_program
import region_replay
from docs.gfx1250.capture import PIN, verify
from families import _amdgpu_float
from float_verdicts import PROVED, REFUTED
from mir import Unsupported
from region_core.canon import digest
from test_smin3 import TARGET

# Independent expected results of the prelegalizer on +2.5.
TIES = {"G_FCEIL": 3, "G_FFLOOR": 2, "G_FRINT": 2, "G_FNEARBYINT": 2,
        "G_INTRINSIC_TRUNC": 2, "G_INTRINSIC_ROUND": 3, "G_INTRINSIC_ROUNDEVEN": 2}
MED, CLAMP = "G_AMDGPU_FMED3", "G_AMDGPU_CLAMP"
ONE, TWO, THREE, HALF, TIE = 0x3F800000, 0x40000000, 0x40400000, 0x3F000000, 0x40200000
EXIT = "S_ENDPGM 0, implicit $vgpr0"


def const(k, bits):
    return f"%{k}:_(f32) = G_FCONSTANT float f0x{bits:08X}"


def result(*lines, reg=1):
    return [*lines, f"$vgpr0 = COPY %{reg}(f32)", EXIT]


def literal(bits):
    return result(const(0, bits), reg=0)


def unary(op, bits):
    return result(const(0, bits), f"%1:_(f32) = {op} %0")


def med3(x, y, z, chain=False):
    args = [const(0, x), const(1, y), const(2, z)]
    if chain:
        return result(*args, "%3:_(f32) = G_FMAXNUM_IEEE %0, %1", "%4:_(f32) = G_FMINNUM_IEEE %3, %2", reg=4)
    return result(*args, "%3:_(f32) = G_AMDGPU_FMED3 %0, %1, %2", reg=3)


def shared(copy):
    lines = ["%0:vgpr_32(f32) = IMPLICIT_DEF", "%1:_(f32) = G_AMDGPU_FMED3 %0, %0, %0"]
    if copy:
        lines.append("%2:_(f32) = COPY %1(f32)")
    return result(*lines, reg=2 if copy else 1)


def lanes(split):
    lines = ["%0:_(<2 x f16>) = COPY $vgpr0"]
    if split:
        lines += ["%1:_(f16), %2:_(f16) = G_UNMERGE_VALUES %0(<2 x f16>)",
                  "%3:_(f16) = G_FCEIL %1", "%4:_(f16) = G_FCEIL %2",
                  "%5:_(<2 x f16>) = G_BUILD_VECTOR %3(f16), %4(f16)"]
    else:
        lines += ["%5:_(<2 x f16>) = G_FCEIL %0"]
    return [*lines, "$vgpr0 = COPY %5(<2 x f16>)", EXIT]


def controls():
    cases = {}
    for op, want in TIES.items():
        name = op.lower()
        cases[name + "_wrong_tie"] = (), unary(op, TIE), literal(TWO if want == 3 else THREE), REFUTED
        cases[name + "_dynamic"] = (), unary(op, TIE), literal(THREE if want == 3 else TWO), "fp-environment: a dynamic"
    # max(min(qNaN,1),0) is 1. A DX10 clamp of that NaN is +0.
    maximum = result(const(0, 0x7FC00005), const(1, ONE), const(2, 0),
                     "%3:_(f32) = G_FMINNUM_IEEE %0, %1", "%4:_(f32) = G_FMAXNUM_IEEE %3, %2", reg=4)
    cases.update(
        negative_zero=((), unary("G_FCEIL", 0xBE800000), literal(0x80000000), PROVED),
        positive_zero=((), unary("G_INTRINSIC_TRUNC", HALF), literal(0), PROVED),
        negative_infinity=((), unary("G_FFLOOR", 0xFF800000), literal(0xFF800000), PROVED),
        positive_infinity=((), unary("G_FRINT", 0x7F800000), literal(0x7F800000), PROVED),
        quiet_payload=((), unary("G_INTRINSIC_ROUNDEVEN", 0x7FC00005), literal(0x7FC00005), PROVED),
        signal_quieted=((), unary("G_FNEARBYINT", 0x7F800005), literal(0x7FC00005), PROVED),
        negative_tie=((), unary("G_INTRINSIC_ROUND", 0xC0200000), literal(0xC0400000), PROVED),
        gradual=((), unary("G_FCEIL", 1), literal(ONE), PROVED),
        flushed=((), unary("G_FCEIL", 1), literal(0), PROVED),
        vector_split=((), lanes(False), lanes(True), PROVED),
        ordered=((), med3(HALF, 0, TWO, True), med3(HALF, 0, TWO), PROVED),
        reversed_bounds=((), med3(HALF, TWO, 0, True), med3(HALF, TWO, 0), REFUTED),
        clamp_order=((), maximum, unary(CLAMP, 0x7FC00005), REFUTED),
        clamp_negative_zero=((), unary(CLAMP, 0x80000000), literal(0), PROVED),
        median_zero=((), med3(0x80000000, ONE, 0), literal(0x80000000), REFUTED),
        median_output_only=((), literal(0), med3(1, 0, ONE), REFUTED),
        clamp_output_only=((), literal(0), unary(CLAMP, 1), REFUTED),
        median_input_only=((), literal(0), med3(1, 0, ONE), PROVED),
        clamp_input_only=((), literal(0), unary(CLAMP, 1), PROVED),
        shared_pick=((), shared(False), shared(True), PROVED),
        wrong_shared_pick=((), literal(0), shared(False), REFUTED),
        median_dynamic=((), literal(HALF), med3(HALF, 0, TWO), "target-model: " + MED + ": fp-environment"),
        clamp_dynamic=((), literal(HALF), unary(CLAMP, HALF), "target-model: " + CLAMP + ": fp-environment"),
    )
    return cases


def checked(test, row, replay, want):
    test.assertEqual((row["status"], row["scope"], row["function"]["status"]), (want, "Function", want), row)
    test.assertEqual((replay["status"], replay["claim"]["status"], replay["function"]["status"]),
                     ("ACCEPTED", want, want))
    test.assertEqual(row["function"]["axioms"], float_verdicts.AXIOMS)
    theorem = (float_verdicts.TOP.format("FPProgram") if want == PROVED else
               "GMIR.FPProgram.RefutedOn Refutation.old Refutation.new (GMIR.EntryContract.Holds Refutation.inputs)")
    test.assertEqual(row["function"]["theorem"], theorem)
    test.assertEqual(replay["function"]["theorem"], theorem)
    if want == REFUTED:
        test.assertEqual(row["function"]["inputs"], replay["function"]["inputs"])


@fx.real_library_check
class Production(float_verdicts.Verdicts, unittest.TestCase):
    cases = controls()

    @staticmethod
    def texts(cases):
        def mode(name):
            if name.endswith("_output_only"):
                return "float: preservesign|ieee"
            if name.endswith("_input_only"):
                return "float: ieee|preservesign"
            return "dynamic" if name.endswith("_dynamic") else "preservesign" if name == "flushed" else None
        texts = [mode_cases.moded({n: (row[k], mode(n)) for n, row in cases.items()}) for k in (1, 2)]
        for text in texts:
            verify(os.environ["GMIR_LLC"], TARGET, text.encode())
        return texts

    def test_controls(self):
        self.assertIsNotNone(float_verdicts.compiler())
        self.assertEqual(TIES.keys(), float_wide.ROUNDING.keys())
        self.assertEqual(self.rows.keys(), self.cases.keys())
        for name, (_, _, _, want) in self.cases.items():
            with self.subTest(name):
                if want in (PROVED, REFUTED):
                    checked(self, self.rows[name], self.replays[name], want)
                else:
                    self.refused(name)

    def test_shared_operand_binding(self):
        for name, file, sides in (("shared_pick", "function.json", ("old", "new")),
                                  ("wrong_shared_pick", "refutation.json", ("new",))):
            path = self.evidence(name)
            graphs = {s: json.loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}
            programs = region_program.programs(graphs)
            record = json.loads((path / file).read_bytes())
            self.assertEqual(record["programs"], {s: digest(p.echo()) for s, p in programs.items()})
            self.assertIn("composition" if name == "shared_pick" else "refutation", self.replays[name]["rechecked"])
            for side in sides:
                (insts, _), = programs[side].blocks
                pick, = (i for i in insts if i[0] == "pick")
                median, = (i for i in insts if i[0] == "wideIn")
                self.assertEqual(median[3], float_wide.TARGET[MED])
                self.assertEqual(median[-3:], (pick[2],) * 3)

    def test_pass_changes(self):
        llc = os.environ["GMIR_LLC"]
        header = Path(llc).resolve().parents[1] / "include/llvm/Support/VCSRevision.h"
        self.assertIn(f'#define LLVM_REVISION R"({PIN})"', header.read_text().splitlines())
        for stage, ops in (("amdgpu-prelegalizer-combiner", {op.lower(): op for op in TIES}),
                           ("amdgpu-regbank-combiner", {"median": MED, "clamped": CLAMP})):
            def capture(run):
                return subprocess.check_output([llc, *TARGET, "-verify-machineinstrs", "-run-pass=" + run,
                                                f"tests/dround/{stage}.mir", "-o", "-"], text=True, cwd=fx.ROOT)
            pair = [capture("none"), capture(stage)]
            for text in pair:
                self.assertFalse(float_verdicts.undeclared(text))
                verify(llc, TARGET, text.encode())
            rows, again = float_verdicts.run_texts(self.root / stage, pair)
            replays = {Path(x["evidence"]).name.split("-", 1)[1]: x for x in again}
            self.assertEqual(rows.keys(), ops.keys())
            self.assertEqual(replays.keys(), ops.keys())
            for name, op in ops.items():
                with self.subTest(name):
                    before, after = [text.split(f"name:            {name}\n")[1].split("...")[0] for text in pair]
                    if op in TIES:
                        self.assertIn(f"%1:_(f32) = {op} %0", before)
                        self.assertIn("G_FCONSTANT float 2.500000e+00", before)
                        self.assertIn(f"%1:_(f32) = G_FCONSTANT float {TIES[op]}.000000e+00", after)
                        self.assertNotIn(op, after)
                    else:
                        self.assertIn("G_FMINNUM_IEEE %3, %2", before)
                        self.assertIn("G_FMAXNUM_IEEE %0, %1", before)
                        self.assertIn("%4:vgpr(f32) = " + op + (" %0, %1, %2" if op == MED else " %0"), after)
                        self.assertEqual(rows[name]["semanticExtensions"][0]["operations"], [op])
                    for body in (before, after):
                        self.assertIn("$vgpr0 = COPY %" + ("1" if op in TIES else "4") + "(f32)", body)
                    checked(self, rows[name], replays[name], PROVED)


@fx.real_library_check
class Replay(float_verdicts.Forged, unittest.TestCase):
    cases = Production.cases

    def test_changed_result(self):
        def wrong(doc):
            self.step(doc, "newFold")["result"] = TWO
        self.forged("ordered", "composition.json", wrong, lean=(wrong,))

    def test_operand_order(self):
        raw = _amdgpu_float.application

        def swapped(*args):
            (row,), modes = raw(*args)
            return [dict(row, reads=row["reads"][::-1])], modes

        text = fx.module({"median": med3(HALF, 0, TWO)})
        with patch.object(_amdgpu_float, "application", swapped), self.assertRaisesRegex(Unsupported, "rejected target expansion"):
            region_replay.project(text, "median", "new")


class Modes(unittest.TestCase):
    def test_no_fallback(self):
        for op, body in ((MED, med3(HALF, 0, TWO)), (CLAMP, unary(CLAMP, HALF))):
            self.assertNotIn(op, families.OPERATIONS)
            text = fx.module({"mode": body})
            for field in ("ieee", "dx10-clamp"):
                disabled = text.replace("body:", f"machineFunctionInfo:\n  mode:\n    {field}: false\nbody:")
                with self.subTest(op=op, field=field):
                    graph = region_replay.project(disabled, "mode", "old")[2]
                    ins, = (i for i in graph.instrs if i["opKey"] == op)
                    self.assertIn("fp-environment: " + field, ins["effects"]["unknowns"][0])
            with self.assertRaisesRegex(Unsupported, "operand shape"):
                region_replay.project(text.replace("f32", "i32"), "mode", "new")
            with self.assertRaisesRegex(Unsupported, "flag"):
                region_replay.project(text.replace("= " + op, "= nnan " + op), "mode", "new")
