"""G_FMA, G_FMAD, the minimum and maximum operations and products with two uses in the function pipeline (Phase 2.9, 29B10 to 29B13).

`Semantics` and `Import` use Python only. `Lean` compares the Python results with the Lean definitions. The theorems and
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
import float_model
import float_reference as ref
import float_wide
import float_minmax_cases
import float_wide_cases
import region_float
import region_float as rf
import region_program
import region_replay
from float_format import FORMATS
from float_ledger import AXIOM_LISTS, LEDGER
from float_verdicts import (PROVED, REFUTED, REJECTED, Verdicts, graph_of, modules, rejected, run_lean, run_legal, undeclared)
from float_wide_cases import EXTREMA, FUSED, FUSION, NEEDS_ENVIRONMENT, OPEN
from slots import each, slot
from test_float_inventory import compiler, need

CASES = float_wide_cases.build()
IDS = [f"29B{n}" for n in range(10, 14)]
DEFAULT = "attributes #0 = { "


def site_cases(f, op):
    """For each named expression give operands, reading, choice, result, fixed result and exact result."""
    one = float_wide_cases.one(f.name)
    sign = f.signbit
    inf = (1 << (f.width - 1)) - (1 << f.frac)
    preferred = inf | 1 << (f.frac - 1)
    if op == "fma":
        xs, value = float_wide_cases.fusion(f.name)
        yield "cancellation", xs, {}, 0, value, value, value
        yield "invalid", (inf, 0, one), {}, 0, preferred, preferred, None
        yield "negative_zero", (sign, one, sign), {}, 0, sign, sign, sign
        if f.name == "bf16":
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


class Semantics(unittest.TestCase):
    """The Python tables of the product against float_model.py and float_reference.py, which share no code with them."""

    def test_the_expected_verdicts(self):
        """Each open question has two explicit readings of the same expression and state."""
        for name, (_, old, new, want) in executable().items():
            given = inputs(name, old)
            direct = float_model.allows(old, new, given)
            with self.subTest(name):
                if want is None:
                    field = OPEN[name]
                    other = float_model.Target(**{field: (5,) if field == "ordered" else True})
                    self.assertNotEqual(direct, float_model.allows(old, new, given, other))
                else:
                    self.assertEqual(direct, want == PROVED)


# The second reference: the C library and the host processor, and a table that was written from the texts of the pin. `Ledger` tests
# tests/float_ledger.py.


def fmad(env, f, x, y, z, n):
    """`GMIR.fmadRun`: G_FMUL with the low half of the choice, then G_FADD with the high half."""
    product = rf.Arith(env, "mul", f)(x, y, n % (1 << f.coins))
    return rf.Arith(env, "add", f)(product, z, n >> f.coins)


SNAN, ONE = 0x7F800001, 0x3F800000
def executable():
    return {n: c for n, c in CASES.items() if c[3] in (PROVED, REFUTED, None)}


def inputs(name, old):
    """One state per fixture. Each difference follows from the opcode or the stated identity."""
    text = "\n".join(old)
    registers = sorted(set(re.findall(r"= COPY (\$\w+)", text)))
    if not registers:
        return {}
    ty = next(t for t in re.findall(r"_\((\w+)\)", text) if t in FORMATS)
    f, one = FORMATS[ty], float_wide_cases.one(ty)
    snan = (f.top << f.frac) | 1
    quiet = (f.top << f.frac) | (1 << (f.frac - 1))
    # Distinct finite numbers separate minimum from maximum and expose a lost second use.
    values = (one, one | f.signbit, one)
    if name.startswith(("fuse", "split", "fma_to_fmad", "fmad_to_fma", "second_use")):
        values = float_wide_cases.fusion(ty)[0]
    elif name.startswith("fma_plus_zero"):
        values = (f.signbit,)
    elif name == "clamp_exchanged":
        values = (0, one, one | f.signbit)
    elif name in ("fma_exchanged", "minimum_exchanged"):
        values = (SNAN, ONE, ONE)
    elif name == "fma_one_to_add":
        values = (ONE, ONE, SNAN)
    elif name == "both_opposite":
        values = (SNAN, ONE, ONE)
    elif name.endswith(("_split", "_merge")):
        values = (snan, snan, one)
    elif name.endswith("_self"):
        values = (snan,)
    elif name.startswith("propagated_"):
        values = (quiet, one, one)
    elif "_to_" in name and name.startswith(("fmin", "fmax")):
        left, right = name.split("_to_")
        if left[:4] == right[:4]:
            # A propagating operation returns NaN instead of the number. IEEE quiets a signaling operand.
            if OPEN.get(name) == "zeros":
                values = (0, f.signbit)
            elif left.endswith("imum") or right.endswith("imum"):
                values = (quiet, one)
            else:
                values = (snan, one)
    return dict(zip(registers, values))


class Import(unittest.TestCase):
    def test_the_constants_of_the_ledger(self):
        """29B10: a = 1 + 2^-23, b = 1 - 2^-23, c = -1 and the two results."""
        forms = json.loads((fx.ROOT / "tests/data/float-forms.json").read_text())
        a, b, c = (ref.value(*ref.decode("f32", x)[1:]) for x in FUSION)
        self.assertEqual((a, b, c), (1 + ref.Fraction(1, 1 << 23), 1 - ref.Fraction(1, 1 << 23), -1))
        self.assertEqual(ref.value(*ref.decode("f32", FUSED)[1:]), -ref.Fraction(1, 1 << 46))
        self.assertEqual((ref.fmad("f32", *FUSION), ref.fma("f32", *FUSION)), (0, FUSED))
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
    def test_the_python_results_are_the_lean_results(self):
        """`Semantics` compares the same Python functions with the reference."""
        rows = []
        for f in FORMATS.values():
            for name, op in float_wide.WIDE.items():
                lean = f"(FPWide.{'fma' if op == 'fma' else 'extreme .' + op} {f.lean})"
                for _, xs, reading, n, want, fixed, exact in site_cases(f, op):
                    args = " ".join(map(str, xs))
                    env = "{ FPEnv.none with doubled := true }" if reading else "FPEnv.none"
                    rows.append((f"{lean}.run {env} {args} {n}", str(want)))
                    for call, value in ((f"{lean}.fixed {args} {n}", fixed), (f"{lean}.exact {args}", exact)):
                        rows.append((call, "none" if value is None else f"some {value}"))
        tests = [f"({a} == {b})" for a, b in rows]
        run_lean(self, text="import GMIR.FPWideRules\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(tests[k:k + 100])}] : List Bool).all id = true := by decide +kernel\n" for k in range(0, len(tests), 100)))


    def test_the_executor_gives_the_lean_results(self):
        """`fmaRun`, `fmadRun` and `extremeRun` for a target that has the extra payload 5."""
        rows = []
        # Choice 46 asks for the extra payload of the target. Both halves of FMAD use this choice.
        for f in FORMATS.values():
            x, y, z = (f.top << f.frac) | 1, 0, 0
            extra = 8 * 5 + 6
            want = (f.top << f.frac) | (1 << (f.frac - 1)) | 5
            env = rf.Env({("G_FMA:" + f.name, x, y, z): (5,), ("G_FMUL:" + f.name, x, y): (5,),
                          ("G_FADD:" + f.name, want, z): (5,), **{(key + ":" + f.name, x, x): (5,) for key in EXTREMA}})
            target = "{ FPEnv.none with extra := fun _ _ p => p == 5 }"
            self.assertEqual(rf.Fma(env, f)(x, y, z, extra), want)
            n = extra | extra << f.coins
            self.assertEqual(fmad(env, f, x, y, z, n), want)
            rows += [(f"fmaRun {target} {f.lean} {x} {y} {z} {extra}", want), (f"fmadRun {target} {f.lean} {x} {y} {z} {n}", want)]
            for op in float_wide.EXTREMA.values():
                self.assertEqual(rf.Extreme(env, op, f)(x, x, x, extra), want)
                rows.append((f"extremeRun {target} .{op} {f.lean} {x} {x} {extra}", want))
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
        for name, (_, old, new, want) in CASES.items():
            if want == PROVED or name in OPEN:
                docs = dict(old=graph_of(name, old), new=graph_of(name, new))
                if region_program.model(docs) is region_float.FPProgram:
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
        """The checked inputs distinguish one rounding from two."""
        self.item("29B10", 0, 16)
        for name in ("fuse", "split"):
            inputs = self.inputs(name)
            bits = [inputs[f"$vgpr{k}"] for k in range(3)]
            self.assertNotEqual(ref.fma("f32", *bits), ref.fmad("f32", *bits), [hex(x) for x in bits])
        # G_TRUNC takes the low half of each physical input. Check the replayed
        # witnesses for overflow cancellation without requiring a specific model.
        for ty in ("f16", "bf16"):
            for name in ("fuse_" + ty, "split_" + ty):
                with self.subTest(name):
                    inputs = self.inputs(name)
                    bits = [inputs[f"$vgpr{k}"] & 0xffff for k in range(3)]
                    product = ref.mul(ty, *bits[:2])
                    self.assertEqual(ref.decode(ty, product)[0], "inf")
                    self.assertEqual(ref.fmad(ty, *bits), product)
                    self.assertEqual(ref.decode(ty, ref.fma(ty, *bits))[0], "num")
                    if ty == "bf16":
                        self.assertEqual(ref.decode(ty, float_wide.fused_twice(*bits))[0], "num")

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
        for attribute in ("strictfp", "denormal_fpenv(preservesign)"):
            for name in NEEDS_ENVIRONMENT:
                text = modules({name: CASES[name]})[0].replace(DEFAULT, DEFAULT + attribute + " ")
                doc = region_replay.project(text, name, "old")[2].doc
                found = [u for i in doc["instrs"] for u in (i["effects"] or {}).get("unknowns", ())]
                self.assertTrue(any(u.startswith("fp-") for u in found), (name, attribute, found))
        texts = [text.replace(DEFAULT, DEFAULT + "denormal_fpenv(preservesign) ") for text in modules(
            {n: CASES[n] for n in NEEDS_ENVIRONMENT})]
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, manifests = run_legal(Path(tmp) / "0", texts)
        replays = {x["name"]: x for x in manifests}
        for name in NEEDS_ENVIRONMENT:
            with self.subTest(name):
                self.assertIn(rows[name]["status"], ("UNSUPPORTED", "UNKNOWN"), rows[name])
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
