"""G_FMA, G_FMAD, the minimum and maximum operations and products with two uses in the function pipeline (Phase 2.9, 29B10 to 29B13).

`Import` uses Python only. `Lean` compares the Lean definitions with stated results. The theorems and
their axioms are in tests/RegionFused.lean, which is a test of its own. `Snapshots` runs the MachineVerifier of llc on both
sides of each pair. `Production` runs `gmir diff` and strict replay on each pair of float_wide_cases.py. `HostFused` and
`Extrema` test the executor of region_float.py, and `Ledger` tests float_ledger.py. A method `test_29bNN` has the acceptance
ID 29BNN. `Environments` has functions without a known environment. test_float_minmax.py has the denormal modes. `Forgery`
changes evidence and expects a rejection.
"""
import json
from pathlib import Path
import re
import tempfile
import unittest

import region_fixtures as fx
import float_minmax_cases
import float_wide_cases
import native_report
from float_cases import FRACTION, INFINITY, LEAN, WIDTH
from float_ledger import AXIOM_LISTS, LEDGER
from float_verdicts import PROVED, REFUTED, REJECTED, Verdicts, modules, rejected, run_lean, run_legal, undeclared
from float_wide_cases import EXTREMA, FUSED, FUSION, NEEDS_ENVIRONMENT, OPEN
from slots import each, slot
from test_float_inventory import compiler, need

CASES = float_wide_cases.build()
IDS = [f"29B{n}" for n in range(10, 14)]
DEFAULT = "attributes #0 = { "


def lean_name(op):
    """The name of a minimum or maximum operation in `GMIR.FPExtreme`."""
    return op.removeprefix("G_F").lower()


def site_cases(ty, op):
    """For each named expression give operands, reading, choice, result, fixed result and exact result."""
    one = float_wide_cases.one(ty)
    sign = 1 << WIDTH[ty] - 1
    inf = INFINITY[ty]
    preferred = inf | 1 << FRACTION[ty] - 1
    if op == "fma":
        xs, value = float_wide_cases.fusion(ty)
        yield "cancellation", xs, {}, 0, value, value, value
        yield "invalid", (inf, 0, one), {}, 0, preferred, preferred, None
        yield "negative_zero", (sign, one, sign), {}, 0, sign, sign, sign
        if ty == "bf16":
            yield "one_rounding", float_wide_cases.BF16_OPEN, {}, 0, 0x3f91, None, None
            yield "through_single", float_wide_cases.BF16_OPEN, {"doubled": True}, 0, 0x3f90, None, None
    else:
        low = op.startswith("min")
        smaller, larger = one | sign, one
        value = smaller if low else larger
        yield "ordered", (smaller, larger, larger), {}, 0, value, value, value
        zero = sign if low else 0
        loose = op in ("minnum", "maxnum")
        yield "zero_tie", (sign, 0, 0), {}, 0, zero, zero, None if loose else zero
        yield "two_nans", (inf | 1, preferred, preferred), {}, 0, preferred, preferred, None
        if loose:
            yield "signaling_number", (inf | 1, one, one), {}, 0, one, one, None


# The second reference: the C library and the host processor, and a table that was written from the texts of the pin. `Ledger` tests
# tests/float_ledger.py.


class Import(unittest.TestCase):
    def test_the_constants_of_the_ledger(self):
        """29B10: a = 1 + 2^-23, b = 1 - 2^-23, c = -1 and the two results."""
        forms = json.loads((fx.ROOT / "tests/data/float-forms.json").read_text())
        self.assertEqual(([*FUSION], FUSED), ([0x3F800001, 0x3F7FFFFE, 0xBF800000], 0xA8800000))
        case = next(p for p in forms["openPoints"] if p["id"] == "bf16-fused")["case"]
        self.assertEqual([int(x, 16) for x in case["operands"]], [*float_wide_cases.BF16_OPEN])
        self.assertEqual((int(case["once"], 16), int(case["throughF32"], 16)), (float_wide_cases.BF16_ONCE, float_wide_cases.BF16_TWICE))

    def test_every_case_of_the_ledger(self):
        """Each case of 29B10 to 29B13 has a pair for each direction that its kind names, and no pair names another case."""
        items = json.loads((fx.ROOT / "tests/data/float-ledger.json").read_text())["items"]
        found = {}
        for ids, _, _, want in CASES.values():
            for x in ids:
                found.setdefault(x, set()).add(want)
        for item in IDS:
            for case, row in items[item]["cases"].items():
                with self.subTest(f"{item}.{case}"):
                    self.assertLessEqual({dict(P=PROVED, R=REFUTED, G=None, T=PROVED)[k] for k in row["kind"].split()},
                                         found.get(f"{item}.{case}", set()))
        self.assertEqual(set(found), {f"{i}.{c}" for i in IDS for c in items[i]["cases"]})

    def test_all_ordered_pairs(self):
        """29B12.pairs: 56 pairs of different operations. Two are refinements, and four depend on an open point."""
        wants = [CASES[f"{float_wide_cases.short(a)}_to_{float_wide_cases.short(b)}"][3] for a in EXTREMA for b in EXTREMA if a != b]
        self.assertEqual([len(wants), *map(wants.count, (PROVED, REFUTED, None))], [56, 2, 50, 4])


class Lean(unittest.TestCase):
    def test_the_lean_functions_give_the_stated_results(self):
        rows = []
        for ty, f in LEAN.items():
            for op in ("fma", *map(lean_name, EXTREMA)):
                lean = f"(FPWide.{'fma' if op == 'fma' else 'extreme .' + op} {f})"
                for _, xs, reading, n, want, fixed, exact in site_cases(ty, op):
                    args = " ".join(map(str, xs))
                    env = "{ FPEnv.none with doubled := true }" if reading else "FPEnv.none"
                    rows.append((f"{lean}.run {env} {args} {n}", str(want)))
                    for call, value in ((f"{lean}.fixed {args} {n}", fixed), (f"{lean}.exact {args}", exact)):
                        rows.append((call, "none" if value is None else f"some {value}"))
        tests = [f"({a} == {b})" for a, b in rows]
        run_lean(self, text="import GMIR.FPWideRules\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(tests[k:k + 100])}] : List Bool).all id = true := by decide +kernel\n" for k in range(0, len(tests), 100)))

    def test_the_lean_functions_use_the_extra_payload(self):
        """`fmaRun`, `fmadRun` and `extremeRun` for a target that has the extra payload 5."""
        rows = []
        # Choice 46 asks for the extra payload of the target. Both halves of FMAD use this choice.
        for ty, f in LEAN.items():
            x, y, z = INFINITY[ty] | 1, 0, 0
            extra = 8 * 5 + 6
            want = INFINITY[ty] | 1 << FRACTION[ty] - 1 | 5
            target = "{ FPEnv.none with extra := fun _ _ p => p == 5 }"
            n = f"({extra} + {extra} * 2 ^ FPFormat.coins {f})"
            rows += [(f"fmaRun {target} {f} {x} {y} {z} {extra}", want), (f"fmadRun {target} {f} {x} {y} {z} {n}", want)]
            for op in map(lean_name, EXTREMA):
                rows.append((f"extremeRun {target} .{op} {f} {x} {x} {extra}", want))
        tests = [f"({a} == {b})" for a, b in rows]
        run_lean(self, text="import GMIR.FPWideRules\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(tests[k:k + 100])}] : List Bool).all id = true := by decide +kernel\n" for k in range(0, len(tests), 100)))


class Snapshots(unittest.TestCase):
    """The MachineVerifier of the model pin accepts each function before the legalizer. A pair that LLVM rejects is no evidence.
    The class of test_float_minmax.py has other cases."""
    cases = CASES

    @classmethod
    def setUpClass(cls):
        need(compiler(), "the compiler of tests/data/float-captures.json (GMIR_TEST_FLOAT_LLC)")

    def test_the_snapshots_are_valid_mir(self):
        names = list(self.cases)
        parts = [{n: self.cases[n] for n in names[k:k + 32]} for k in range(0, len(names), 32)]
        texts = {(k, side): text for k, part in enumerate(parts) for side, text in enumerate(float_minmax_cases.texts(part))}
        # llc stops at the first function that it rejects. The error names the function.
        self.assertEqual({k: v for k, v in each(lambda k: (k, rejected(texts[k])), texts) if v}, {})

    def test_a_wrong_function_in_a_module_is_rejected(self):
        """The form of the reviewed `undef_` cases: a generic register without a class. The other functions of the module are correct."""
        part = {n: self.cases[n] for n in list(self.cases)[:3]}
        wrong = ["%1:_(f32) = G_FCONSTANT float f0x3F800000", "%4:_(f32) = G_FMINNUM %1, undef %7:_(f32)", "$vgpr0 = COPY %4(f32)"]
        text, _ = float_minmax_cases.texts({**part, "wrong": ((), wrong, wrong, None)})
        self.assertIn("Generic virtual register use cannot be undef", rejected(text))

    def test_each_read_register_is_a_live_in(self):
        """The function and its entry block declare each physical register that the function reads."""
        declared = 0
        for name, c in self.cases.items():
            for text in float_minmax_cases.texts({name: c}):
                self.assertEqual(undeclared(text), {})
                declared += "= COPY $" in text
        self.assertGreater(declared, 40)

    def test_a_read_without_a_live_in_is_rejected(self):
        """The checks see the defects that they are for, and no such text comes to `gmir diff`."""
        lines = [s for s in CASES["fuse"][1] if not s.startswith("liveins")]
        without = fx.module({"f": lines}, legalized=False, inputs=False)
        self.assertIn("Using an undefined physical register", rejected(without))
        # The MachineVerifier accepts a function that has the live-ins in its entry block only.
        entry = fx.module({"f": CASES["fuse"][1]}, legalized=False)
        self.assertIsNone(rejected(entry))
        good = modules({"f": CASES["fuse"]})[0]
        rows = "".join(f"  - {{ reg: '$vgpr{k}', virtual-reg: '' }}\n" for k in range(3))
        self.assertIn(rows, good)
        self.assertEqual(undeclared(entry), {})
        self.assertEqual(undeclared(good.replace(rows, rows.split("\n", 1)[1])), {})
        for bad in (without, good.replace("liveins: $vgpr0, ", "liveins: ")):
            self.assertEqual(list(undeclared(bad)), ["f"])
            for texts in ((bad, good), (good, bad)):
                with self.assertRaisesRegex(AssertionError, "is no legal MIR: no live-in"):
                    run_legal(Path("unused"), texts)
        code = ["%1:_(f32) = G_FCONSTANT float 1.0", "%2:_(f32) = G_FNEG undef %7:_(f32)", "$vgpr0 = COPY %1(f32)"]
        with self.assertRaisesRegex(AssertionError, "(?s)is no legal MIR: .*use cannot be undef"):
            run_legal(Path("unused"), modules({"f": ((), code, code)}))


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases, shards = CASES, 8
    texts = staticmethod(float_minmax_cases.texts)

    def test_no_counterexample_for_a_pair_that_is_correct_in_a_reading(self):
        tested = 0
        for name, (*_, want) in CASES.items():
            if want == PROVED or name in OPEN:
                with self.subTest(name):
                    self.assertNotEqual(self.rows[name]["status"], REFUTED)
                    self.assertNotEqual(self.replays[name]["claim"]["status"], REFUTED)
                    tested += 1
        self.assertGreater(tested, 180)

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES) - set(REJECTED))
        for want in (PROVED, REFUTED):
            self.decided(want, *(n for n, c in CASES.items() if c[3] == want))
        self.refused(*(n for n, c in CASES.items() if c[3] not in (PROVED, REFUTED)))
        self.assertEqual({n for n, c in CASES.items() if c[3] is None}, set(OPEN))

    def item(self, item, proved, refuted, undecided=0):
        """All pairs of a ledger item. The numbers are written here, so a lost pair is an error."""
        for want, count in ((PROVED, proved), (REFUTED, refuted), (None, undecided)):
            names = [n for n, c in CASES.items() if c[3] == want and any(x.startswith(item + ".") for x in c[0])]
            self.assertEqual(len(names), count, (item, want))
            self.refused(*names) if want is None else self.decided(want, *names)

    def test_29b10(self):
        """Each refutation has operands for which one rounding and two give different numbers."""
        self.item("29B10", 0, 16)

    def test_29b11(self):
        self.item("29B11", 18, 10, 2)

    def test_29b12(self):
        self.item("29B12", 106, 133, 16)

    def test_29b13(self):
        """The refutation of `second_use` returns the same product and another sum."""
        self.item("29B13", 2, 4)


@fx.real_library_check
class Environments(unittest.TestCase):
    def test_no_verdict_without_a_known_environment(self):
        """The attribute and the machine mode of the second text do not agree. Strict replay gives the same answer."""
        for k, attribute in enumerate(("strictfp", "denormal_fpenv(preservesign)")):
            texts = [text.replace(DEFAULT, DEFAULT + attribute + " ") for text in modules({n: CASES[n] for n in NEEDS_ENVIRONMENT})]
            with tempfile.TemporaryDirectory() as tmp, slot():
                rows, manifests = run_legal(Path(tmp) / str(k), texts)
            replays = {x["name"]: x for x in manifests}
            for name in NEEDS_ENVIRONMENT:
                with self.subTest(name, attribute=attribute):
                    self.assertIn(rows[name]["status"], native_report.OPEN, rows[name])
                    self.assertEqual(rows[name]["status"], replays[name]["claim"]["status"])


class Ledger(unittest.TestCase):
    """tests/float_ledger.py names the evidence for 29B01 to 29B13. Each name must exist."""

    def test_the_rows(self):
        self.assertEqual(list(LEDGER), [f"29B{k:02}" for k in range(1, 14)])
        for key, row in LEDGER.items():
            with self.subTest(key=key):
                self.assertEqual(row.keys(), {"production", "functions", "undecided", "mathematics", "open"})
                # 29B09 is about values. Its functions are the folds of 29B06 to 29B08.
                self.assertEqual(bool(row["production"] or row["functions"]), key != "29B09")
                self.assertTrue(row["mathematics"])

    def test_each_case_has_one_row(self):
        from arith_site_cases import ARITH, COMPARE
        from float_site_cases import BITS, CASES as FORMAT_CASES
        found = [n for row in LEDGER.values() for n in (*row["production"], *row["functions"], *row["undecided"])]
        self.assertEqual(len(found), len(set(found)))
        own = {n for n, c in CASES.items() if c[0]}
        self.assertLessEqual({*COMPARE, *ARITH, *own}, set(found))
        self.assertLessEqual(set(found), {*COMPARE, *ARITH, *own, *BITS, *FORMAT_CASES})
        # A production row has a verdict, and the other pairs of this file are the ones of OPEN.
        for key in IDS:
            self.assertTrue(all(CASES[n][3] in (PROVED, REFUTED) for n in LEDGER[key]["production"]))
            self.assertLessEqual(set(LEDGER[key]["undecided"]), set(OPEN))

    def test_each_theorem_exists(self):
        source = "\n".join(p.read_text() for p in sorted((fx.ROOT / "GMIR").glob("FP*.lean")))
        audited = "\n".join((fx.ROOT / p).read_text() for p in AXIOM_LISTS)
        for key, row in LEDGER.items():
            for name in row["mathematics"]:
                with self.subTest(key=key, theorem=name):
                    self.assertRegex(source, rf"theorem (?:\w+\.)*{re.escape(name.split('.')[-1])}\b")
                    # tests/RegionFused.lean tests the axioms of each name of its list `library`.
                    self.assertRegex(audited, rf"#print axioms {re.escape(name)}\n|``{re.escape(name)}\)")


if __name__ == "__main__":
    unittest.main()
