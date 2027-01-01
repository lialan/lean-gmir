"""Pre-ISel verification of integral rounding and AMDGPU floating-point selection."""
import os
from pathlib import Path
import subprocess
import unittest

import region_fixtures as fx
import float_verdicts
import mode_cases
from gfx1250.capture import PIN, verify
from float_verdicts import PROVED, REFUTED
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


def ordered(*order):
    """The operands are 0 and 1 for the first two registers, and an input for the third one."""
    args = [const(0, 0), const(1, ONE), "%2:_(f32) = COPY $vgpr0"]
    return result(*args, "%3:_(f32) = G_AMDGPU_FMED3 " + ", ".join(f"%{k}" for k in order), reg=3)


def ordered_half(*order):
    return ["%0:_(f16) = G_FCONSTANT half f0x0000", "%1:_(f16) = G_FCONSTANT half f0x3C00", "%5:_(i32) = COPY $vgpr0",
            "%6:_(i16) = G_TRUNC %5(i32)", "%2:_(f16) = G_BITCAST %6(i16)",
            "%3:_(f16) = G_AMDGPU_FMED3 " + ", ".join(f"%{k}" for k in order), "%7:_(i16) = G_BITCAST %3(f16)",
            "%4:_(i32) = G_ZEXT %7(i16)", "$vgpr0 = COPY %4(i32)", EXIT]


def three_inputs(*order):
    return result(*(f"%{k}:_(f32) = COPY $vgpr{k}" for k in range(3)),
                  "%3:_(f32) = G_AMDGPU_FMED3 " + ", ".join(f"%{k}" for k in order), reg=3)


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


def packed_clamp(reverse=False, *, apply=False):
    a, b = ("BC00", "4000") if apply else ("3C00", "0000") if reverse else ("0000", "3C00")
    return [f"%0:_(f16) = G_FCONSTANT half f0x{a}", f"%1:_(f16) = G_FCONSTANT half f0x{b}",
            "%2:_(<2 x f16>) = G_BUILD_VECTOR %0(f16), %1(f16)",
            *(["%3:_(<2 x f16>) = G_AMDGPU_CLAMP %2"] if apply else []),
            f"$vgpr0 = COPY %{3 if apply else 2}(<2 x f16>)", EXIT]


def half_selection(op):
    args = [f"%{k}:_(f16) = G_FCONSTANT half f0x{v}" for k, v in enumerate(("0000", "3C00", "4000"))]
    if op == MED:
        args.append("%3:_(f16) = G_AMDGPU_FMED3 %0, %1, %2")
    elif op == CLAMP:
        args.append("%3:_(f16) = G_AMDGPU_CLAMP %2")
    return [*args, f"%4:_(i32) = G_ZEXT %{3 if op in (MED, CLAMP) else op}(f16)", "$vgpr0 = COPY %4(i32)", EXIT]


def double_clamp(bits, apply=False):
    return [f"%0:_(f64) = G_FCONSTANT double f0x{bits:016X}",
            *(["%1:_(f64) = G_AMDGPU_CLAMP %0"] if apply else []),
            f"$vgpr0_vgpr1 = COPY %{int(apply)}(f64)", "S_ENDPGM 0, implicit $vgpr0_vgpr1"]


def mixed(body):
    return [*body[:-2], "%4:_(i32) = G_CONSTANT i32 -1", "%5:_(i32) = G_CONSTANT i32 1",
            "%6:_(i32) = G_CONSTANT i32 2", "%7:_(i32) = G_AMDGPU_SMED3 %4, %5, %6",
            body[-2], "$vgpr1 = COPY %7(i32)", EXIT + ", implicit $vgpr1"]


def controls():
    cases = {}
    for op, want in TIES.items():
        name = op.lower()
        cases[name + "_wrong_tie"] = (), unary(op, TIE), literal(TWO if want == 3 else THREE), REFUTED
        cases[name + "_dynamic"] = (), unary(op, TIE), literal(THREE if want == 3 else TWO), "fp-environment: a dynamic"
    # max(min(qNaN,1),0) is 1. A DX10 clamp of that NaN is +0.
    maximum = result(const(0, 0x7FC00005), const(1, ONE), const(2, 0),
                     "%3:_(f32) = G_FMINNUM_IEEE %0, %1", "%4:_(f32) = G_FMAXNUM_IEEE %3, %2", reg=4)
    for name, op in (("half_median", MED), ("half_clamp", CLAMP)):
        cases[name] = (), half_selection(op), half_selection(1), PROVED
        cases[name + "_wrong"] = (), half_selection(op), half_selection(0), REFUTED
    wide = double_clamp(0x4000000000000000, True)
    cases.update(
        double_clamped=((), wide, double_clamp(0x3FF0000000000000), PROVED),
        double_wrong=((), wide, double_clamp(0), REFUTED),
        packed_half=((), packed_clamp(apply=True), packed_clamp(), PROVED),
        packed_reversed=((), packed_clamp(apply=True), packed_clamp(True), REFUTED),
        packed_dynamic=((), packed_clamp(apply=True), packed_clamp(), "target-model: " + CLAMP + ": fp-environment"),
        mixed_medians=((), mixed(literal(HALF)), mixed(med3(HALF, 0, TWO)), PROVED),
        mixed_dynamic=((), mixed(literal(HALF)), mixed(med3(HALF, 0, TWO)), "target-model: " + MED + ": fp-environment"),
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
        # One of the first two operands is a number, so they can change places. A signaling NaN in the last place is different.
        median_exchanged=((), ordered(0, 2, 1), ordered(2, 0, 1), PROVED),
        median_exchanged_input_only=((), ordered(0, 2, 1), ordered(2, 0, 1), PROVED),
        median_half_exchanged=((), ordered_half(0, 2, 1), ordered_half(2, 0, 1), PROVED),
        # Three NaNs give the payload of the first operand.
        median_inputs_exchanged=((), three_inputs(0, 1, 2), three_inputs(1, 0, 2), REFUTED),
        median_last_exchanged=((), ordered(0, 1, 2), ordered(2, 0, 1), "proof: a signaling NaN"),
        median_zero=((), med3(0x80000000, ONE, 0), literal(0x80000000), REFUTED),
        median_output_only=((), literal(0), med3(1, 0, ONE), REFUTED),
        clamp_output_only=((), literal(0), unary(CLAMP, 1), REFUTED),
        median_input_only=((), literal(0), med3(1, 0, ONE), PROVED),
        clamp_input_only=((), literal(0), unary(CLAMP, 1), PROVED),
        # Each use of an undefined register can read another value, and no model of this IMPLICIT_DEF has that.
        shared_pick=((), shared(False), shared(True), "undefined: %0 has three uses"),
        wrong_shared_pick=((), literal(0), shared(False), "undefined: %0 has three uses"),
        median_dynamic=((), literal(HALF), med3(HALF, 0, TWO), "target-model: " + MED + ": fp-environment"),
        clamp_dynamic=((), literal(HALF), unary(CLAMP, HALF), "target-model: " + CLAMP + ": fp-environment"),
    )
    return cases


def checked(test, row, replay, want):
    test.assertEqual((row["status"], row["scope"], row["function"]["status"]), (want, "Function", want), row)
    test.assertEqual((replay["status"], replay["claim"]["status"], replay["function"]["status"]),
                     ("ACCEPTED", want, want))
    test.assertEqual(row["function"]["axioms"], float_verdicts.AXIOMS)
    # The text of the claim in the evidence. A proof names the entry contract only if the row does. A counterexample always has it.
    contract = " (GMIR.EntryContract.Holds inputs)"
    theorem = ("beforeP.RefutedOn afterP" + contract if want == REFUTED else
               "beforeP.RefinesOn afterP" + contract if row.get("entryPolicy") else "beforeP.Refines afterP")
    test.assertEqual(row["function"]["theorem"], theorem)
    test.assertEqual(replay["function"]["theorem"], row["function"]["theorem"])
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
        self.assertEqual(self.rows.keys(), self.cases.keys())
        for name, (_, _, _, want) in self.cases.items():
            with self.subTest(name):
                if want in (PROVED, REFUTED):
                    checked(self, self.rows[name], self.replays[name], want)
                else:
                    self.refused(name)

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
            replays = {x["name"]: x for x in again}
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
                    for body in (before, after):
                        self.assertIn("$vgpr0 = COPY %" + ("1" if op in TIES else "4") + "(f32)", body)
                    checked(self, rows[name], replays[name], PROVED)
