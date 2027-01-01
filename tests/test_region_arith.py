"""Comparison, classes, sign operations and basic arithmetic in the function pipeline (Phase 2.9, 29B01 to 29B09).

`Import` uses Python only. `Lean` runs tests/RegionArith.lean and compares the Lean definitions with stated results. `Production` runs `gmir diff` and strict replay on each pair of float_arith_cases.py. A method `test_29bNN` has
the acceptance ID 29BNN. `Environments` has functions with another mode. `Memory` has functions with an access.
"""
import json
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import float_arith_cases
import float_cases
import memory_cases
import native_report
from float_arith_cases import (arithmetic_cases, comparison_cases, roots, CLASSES, NEEDS_ENVIRONMENT)
from float_cases import INFINITY, LEAN, WIDTH
from float_verdicts import PROVED, REFUTED, REJECTED, Verdicts, modules, run_lean, run_legal
from slots import slot
from test_flags import AXIOMS

CASES = float_arith_cases.build()
IDS = [f"29B{n:02}" for n in range(1, 10)]
DEFAULT = "attributes #0 = { "
# A known limit (docs/supported.md, "Assumptions behind a `PROVED` result"): the pair does not depend on the mode, and the tool has no verdict.
ENVIRONMENT_LIMITS = {"class_union": native_report.Limit(PROVED, "UNSUPPORTED", "unsupported floating-point environment")}


class Import(unittest.TestCase):
    def test_every_case_of_the_ledger(self):
        """Each case of 29B01 to 29B08 has a pair for each direction that its kind names, and no pair names another case."""
        items = json.loads((fx.ROOT / "tests/data/float-ledger.json").read_text())["items"]
        found = {}
        for ids, _, _, want in CASES.values():
            for x in ids:
                found.setdefault(x, set()).add(want)
        for item in IDS[:8]:
            for case, row in items[item]["cases"].items():
                with self.subTest(f"{item}.{case}"):
                    self.assertLessEqual({dict(P=PROVED, R=REFUTED)[k] for k in row["kind"].split()}, found.get(f"{item}.{case}", set()))
        self.assertLessEqual(set(found), {f"{i}.{c}" for i in IDS for c in items[i]["cases"]})


class Lean(unittest.TestCase):
    def test_theorems(self):
        """29B01 to 29B09: the theorems, and their axioms."""
        self.assertEqual(run_lean(self, "tests/RegionArith.lean").strip(), "6 theorems here, 32 in the library")

    def test_half_and_bfloat_classes_and_roots(self):
        """Check both class encodings, the invalid-root condition and every finite positive rounding threshold."""
        run_lean(self, text="""\
import GMIR.FPProgram
import GMIR.FPCompare
open GMIR

example (f : FPFormat) (x : BitVec 16) :
    f.classBit x.toNat ∈ [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] := by
  simp only [FPFormat.classBit]
  repeat' split
  all_goals decide

example (f : FPFormat) (x : BitVec 16) :
    f.rootExact x.toNat = none ↔ f.isNaN x.toNat = true ∨
      (f.isZero x.toNat = false ∧ f.sign x.toNat = 1) := by
  unfold FPFormat.rootExact FPFormat.root
  repeat' split
  all_goals simp_all

example (f : FPFormat) (x : BitVec 16) (c : Nat)
    (h : f.isNaN x.toNat = false) (z : f.isZero x.toNat = false)
    (s : f.sign x.toNat ≠ 1) (i : f.isInf x.toNat = false) :
    let n := 4 * (f.units x.toNat * f.one)
    f.rootExact x.toNat = some (f.roundSign 0 (rootProxy n) 4) ∧
    (rootProxy n < 2 * c ↔ n < c * c) ∧ (rootProxy n = 2 * c ↔ n = c * c) := by
  exact ⟨by simp [FPFormat.rootExact, FPFormat.root, h, z, s, i], rootProxy_order _ _⟩

example (x : BitVec 16) :
    FPBits.classBit x = FPFormat.half.classBit x.toNat ∧
    FPBits.classBit (x.setWidth 32 <<< 16) = FPFormat.bfloat.classBit x.toNat := by
  exact ⟨classBit_half x, FPBits.class_bfloat x⟩
""")

    def test_the_lean_functions_give_the_stated_results(self):
        """29B09: the results that `arithmetic_cases`, `roots` and `comparison_cases` state."""
        rows = []
        for ty, f in LEAN.items():
            for op, x, y, want in arithmetic_cases(ty).values():
                rows.append((f"FPFormat{f}.arith .{op} {x} {y}", want, "some "))
                if want is not None:
                    rows.append((f"arithRun .none .{op} {f} {x} {y} 0", want, ""))
            for x, want in roots(ty).values():
                rows.append((f"FPFormat{f}.root {x}", want, "some "))
                if want is not None:
                    rows.append((f"rootRun .none {f} {x} 0", want, ""))
            if ty != "bf16":
                bits = f"BitVec.ofNat {WIDTH[ty]}"
                rows += [(f"FPBits.orderBit ({bits} {x}) ({bits} {y})", bit, "") for x, y, bit in comparison_cases(ty).values()]
        rows += [(f"FPBits.classBit ({x}#32)", 1 << k, "") for k, x in enumerate(CLASSES.values())]
        tests = [f"({a} == {'none' if b is None else some + str(b)})" for a, b, some in rows]
        run_lean(self, text="import GMIR.FPProgram\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(tests[k:k + 100])}] : List Bool).all id = true := by decide +kernel\n" for k in range(0, len(tests), 100)))


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases, shards = CASES, 6

    def test_no_counterexample_for_a_correct_pair(self):
        tested = 0
        for name, (*_, want) in CASES.items():
            if want == PROVED:
                with self.subTest(name):
                    self.assertNotEqual(self.rows[name]["status"], REFUTED)
                    self.assertNotEqual(self.replays[name]["claim"]["status"], REFUTED)
                    tested += 1
        self.assertGreater(tested, 60)

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES) - set(REJECTED))
        for want in (PROVED, REFUTED):
            self.decided(want, *(n for n, c in CASES.items() if c[3] == want))
        self.refused(*(n for n, c in CASES.items() if c[3] not in (PROVED, REFUTED)))
        self.assertEqual({n for n, c in CASES.items() if c[3] is None}, float_arith_cases.OPEN)

    def item(self, item, proved, refuted):
        """All pairs of a ledger item. The numbers are written here, so a lost pair is an error."""
        for want, count in ((PROVED, proved), (REFUTED, refuted)):
            names = [n for n, c in CASES.items() if c[3] == want and any(x.startswith(item + ".") for x in c[0])]
            self.assertEqual(len(names), count, (item, want))
            self.decided(want, *names)

    def test_29b01(self):
        self.item("29B01", 10, 18)

    def test_29b02(self):
        self.item("29B02", 41, 38)

    def test_29b03(self):
        self.item("29B03", 3, 2)
        self.assertGreater(self.witness("self_equal") % 0x80000000, INFINITY["f32"])

    def test_29b04(self):
        self.item("29B04", 19, 24)

    def test_29b05(self):
        self.item("29B05", 14, 10)
        self.assertEqual(self.witness("add_plus_zero_f32"), 0x80000000)
        # An infinity or a NaN. `sub_infinity` has the infinity alone.
        self.assertGreaterEqual(self.witness("cancel") % 0x80000000, 0x7f800000)

    def test_29b06(self):
        self.item("29B06", 20, 8)

    def test_29b07(self):
        """29B07.defined: the source of `div_new_trap` returns, and the target has undefined behavior."""
        self.item("29B07", 8, 5)
        if "div_new_trap" not in self.gaps:
            self.assertEqual(self.rows["div_new_trap"]["function"]["ends"], dict(old="returns", new="undefined"))
        x = self.witness("div_self") % 0x80000000      # `div_self_zero` has the zero alone.
        self.assertTrue(x == 0 or x >= 0x7f800000, hex(x))

    def test_29b08(self):
        self.item("29B08", 12, 5)
        self.assertEqual(self.witness("sqrt_of_abs") >> 31, 1)

    def test_29b09(self):
        """One exact and one rounded result in each format. f32 has its cases in the other items."""
        self.item("29B09", 9, 3)
        self.decided(PROVED, "mul_exact_f16", "div_third_bf16")

    def witness(self, name):
        """The first input of the refutation."""
        return self.inputs(name)["$vgpr0"]

    def test_a_larger_function(self):
        """An operation with a partner, equal operations, a chain, dead operations, and the wrong form of each."""
        self.decided(PROVED, "sum_operands", "sum_merge", "root_merge", "chain", "dead_removed_arith", "dead_added_arith", "compare_of_sum")
        self.decided(REFUTED, "sum_changed", "sum_is_difference", "sum_split", "root_split", "chain_wrong", "other_format_arith")


@fx.real_library_check
class Environments(unittest.TestCase):
    def test_no_verdict_with_another_mode(self):
        """The inserted attribute contradicts the machine mode. Strict replay must also refuse the inconsistent environment."""
        texts = [text.replace(DEFAULT, DEFAULT + "denormal_fpenv(preservesign) ") for text in modules(
            {n: CASES[n] for n in NEEDS_ENVIRONMENT})]
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, manifests = run_legal(Path(tmp) / "0", texts)
        replays = {x["name"]: x for x in manifests}
        for name, needed in NEEDS_ENVIRONMENT.items():
            with self.subTest(name):
                if name in ENVIRONMENT_LIMITS:
                    self.assertFalse(needed)
                    native_report.at_limit(self, rows[name], ENVIRONMENT_LIMITS[name], replays[name])
                    continue
                self.assertEqual(rows[name]["status"], replays[name]["claim"]["status"])
                if needed:
                    self.assertIn(rows[name]["status"], native_report.OPEN, rows[name])
                else:
                    self.assertEqual(rows[name]["status"], PROVED, rows[name])
                    self.assertTrue(native_report.stated(rows[name]["function"]), rows[name]["function"]["theorem"])
                    self.assertEqual(rows[name]["function"]["axioms"], AXIOMS)


@fx.real_library_check
class Memory(unittest.TestCase):
    """The memory program imports addition. Its site rule requires related operands in the same order."""

    @staticmethod
    def body(*code, value):
        return ["bb.0:", "liveins: $vgpr0_vgpr1, $vgpr4, $vgpr5", "%0:_(p1) = COPY $vgpr0_vgpr1", "%1:_(f32) = COPY $vgpr4", "%2:_(f32) = COPY $vgpr5", *code,
                f"G_STORE {value}, %0(p1) :: (store (s32), addrspace 1)", "S_ENDPGM 0"]

    def test_verdicts_and_strict_replay(self):
        def compare(p, a, b):
            return self.body(f"%3:_(i1) = G_FCMP floatpred({p}), {a}(f32), {b}", "%4:_(i32) = G_ZEXT %3(i1)", value="%4(i32)")

        def add(a, b):
            return self.body(f"%3:_(f32) = G_FADD {a}, {b}", value="%3(f32)")
        pairs = dict(
            exchanged=(compare("ogt", "%1", "%2"), compare("olt", "%2", "%1"), PROVED),
            other_relation=(compare("ogt", "%1", "%2"), compare("olt", "%1", "%2"), REFUTED),
            addition=(add("%1", "%2"), add("%2", "%1"), "UNKNOWN"))
        texts = [float_cases.declared(memory_cases.module({n: p[side] for n, p in pairs.items()})) for side in (0, 1)]
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, manifests = run_legal(Path(tmp) / "0", texts)
        replays = {x["name"]: x for x in manifests}
        for name, (_, _, want) in pairs.items():
            with self.subTest(name):
                self.assertEqual(rows[name]["status"], replays[name]["claim"]["status"])
                if want == "UNKNOWN":
                    self.assertIn(rows[name]["status"], native_report.OPEN, rows[name])
                else:
                    self.assertEqual(rows[name]["status"], want, rows[name])
                    self.assertTrue(native_report.stated(rows[name]["function"]), rows[name]["function"]["theorem"])


if __name__ == "__main__":
    unittest.main()
