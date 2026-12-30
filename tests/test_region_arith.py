"""Comparison, classes, sign operations and basic arithmetic in the function pipeline (Phase 2.9, 29B01 to 29B09).

`Semantics`, `Import` and `Search` use Python only. `Lean` runs tests/RegionArith.lean and compares the Python results with the
Lean definitions. `Production` runs `gmir diff` and strict replay on each pair of float_arith_cases.py. A method `test_29bNN`
has the acceptance ID 29BNN. `Environments` has functions with another mode. `Memory` has functions with an access. `Forgery`
changes evidence and expects a rejection.
"""
import json
from pathlib import Path
import tempfile
import unittest

import native_report
import region_fixtures as fx
import float_arith
import float_arith_cases
import float_cases
import float_model
import float_ops
import float_reference as ref
import memory_cases
import region_float
import region_float_search as search
import region_program
import region_replay
from float_arith_cases import arithmetic_cases, comparison_cases, roots, CLASSES, NEEDS_ENVIRONMENT, PREDICATES, WIDTH, inverse, swapped
from float_format import FORMATS
from float_verdicts import PROVED, REFUTED, REJECTED, STATEMENTS, Forged, Verdicts, graph_of, modules, run_lean, run_legal
from slots import slot
from test_flags import AXIOMS

CASES = float_arith_cases.build()
OPERATIONS = dict(add=ref.add, sub=ref.sub, mul=ref.mul, div=ref.div)
IDS = [f"29B{n:02}" for n in range(1, 10)]
DEFAULT = "attributes #0 = { "


def unknowns(name, attribute=""):
    text = fx.module({name: CASES[name][1]}).replace(DEFAULT, DEFAULT + attribute + " ")
    doc = region_replay.project(text, name, "old")[2].doc
    return [u for i in doc["instrs"] for u in (i["effects"] or {}).get("unknowns", ())]


def nan_results(f):
    """nanResult uses the low sign bit and the next two bits for preferred, quieted and unchanged."""
    signaling = (f.top << f.frac) | 1
    quiet = (f.top << f.frac) | (1 << (f.frac - 1))
    return {"preferred": (0, quiet), "negative_preferred": (1, f.signbit | quiet),
            "quieted": (2, quiet | 1), "negative_quieted": (3, f.signbit | quiet | 1),
            "unchanged": (4, signaling), "negative_unchanged": (5, f.signbit | signaling)}


def arithmetic_input(name):
    """The sign, class or relation that distinguishes a named pair."""
    x, y = 0x3f800000, 0x40000000
    if name.startswith("class_without_"):
        x = CLASSES[name.removeprefix("class_without_")]
    elif name.startswith("class_") and name.endswith("_false"):
        x = CLASSES[name[6:-6]]
    elif name.startswith(("class_quiet_", "unordered_", "wide_all_ones_")) or name in (
            "self_equal", "self_wrong_guard", "sum_split", "root_split"):
        x = 0x7fc1 if name.endswith("_bf16") else 0x7e01 if name.endswith("_f16") else 0x7fc00001
    elif name.startswith(("add_plus_zero_", "abs_dropped_")) or name in ("integer_test", "sub_from_zero"):
        x = 0x8000 if name.endswith(("f16", "bf16")) else 0x80000000
    elif name.startswith("copysign_"):
        y = 0x80000000
    elif name == "equal_is_different":
        y = x
    elif name == "greater_is_different":
        x, y = y, x
    else:
        x = {"one_div_x": 0, "div_self": 0, "mul_zero": 0x7f800000, "cancel": 0x7f800000,
             "sqrt_of_abs": 0xbf800000, "div_by_reciprocal": 0x40a00000, "other_format_arith": 0x3c00}.get(name, x)
    wide = 0x7ff8000000000001 if name in ("class_quiet_f64", "unordered_f64") else 1 << 63
    return {"$vgpr0": x, "$vgpr1": y, "$vgpr2": y, "$vgpr0_vgpr1": wide, "$vgpr2_vgpr3": 1 << 63}


class Semantics(unittest.TestCase):
    def test_arithmetic(self):
        for f in FORMATS.values():
            for purpose, (op, x, y, want) in arithmetic_cases(f.name).items():
                with self.subTest(purpose, ty=f.name):
                    self.assertEqual(OPERATIONS[op](f.name, x, y), ref.NAN if want is None else want)
                    self.assertEqual(float_arith.arithmetic(op, f, x, y), want)

    def test_square_root(self):
        for f in FORMATS.values():
            for purpose, (x, want) in roots(f.name).items():
                self.assertEqual(ref.sqrt(f.name, x), ref.NAN if want is None else want, purpose)
                self.assertEqual(float_arith.square_root(f, x), want, purpose)

    def test_nan_results(self):
        """A signaling NaN can pass through, quiet, or lose the payload."""
        for f in FORMATS.values():
            snan = (f.top << f.frac) | 1
            for name, op in (*float_arith.BINARY.items(), ("G_FSQRT", None)):
                inst, xs = (("arith", op), (snan, 0)) if op else (("root",), (snan,))
                results = nan_results(f)
                self.assertEqual(set(float_model.arithmetic(name, f.name, xs, float_model.Target())),
                                 {v for _, v in results.values()})
                for purpose, (n, value) in results.items():
                    self.assertEqual(float_arith.permitted(inst, (f,), xs, n), value, (name, purpose))

    def test_comparisons(self):
        for f in FORMATS.values():
            up = 16 if f.name == "bf16" else 0
            for k, p in enumerate(PREDICATES):
                run = float_ops.function(f"G_FCMP:{p}", [f.width + up] * 2, 1)
                for name, (x, y, bit) in comparison_cases(f.name).items():
                    self.assertEqual(run(x << up, y << up), int(bool(k & bit)), (p, name))

    def test_classes(self):
        for k, (name, x) in enumerate(CLASSES.items()):
            self.assertEqual(ref.class_bit("f32", x), k, name)
            self.assertEqual(float_ops.class_bit(x, 32), 1 << k, name)

    def test_sign_of_another_format(self):
        run = float_ops.function("G_FCOPYSIGN", [64, 16], 64)
        self.assertEqual(run(0x7ff0000000000001, 0x8000), 0xfff0000000000001)

    def test_predicate_tables(self):
        for p in PREDICATES:
            for x, y, bit in comparison_cases("f32").values():
                value = bool(PREDICATES.index(p) & bit)
                self.assertEqual((ref.compare("f32", swapped(p), y, x), ref.compare("f32", inverse(p), x, y)), (value, not value))

    def test_open_arithmetic(self):
        """Only the target can allow payload 1 for zero times infinity or for the reversed sum."""
        self.assertEqual(float_arith_cases.OPEN, {"invalid_extra_payload", "sum_exchanged"})
        old, new = CASES["invalid_extra_payload"][1:3]
        self.assertFalse(float_model.allows(old, new, {}))
        self.assertTrue(float_model.allows(old, new, {}, float_model.Target(extra=(1,))))
        old, new = CASES["sum_exchanged"][1:3]
        # Only the exchanged side has the smaller encoding first.
        opposite = {"$vgpr0": 0xff800000, "$vgpr1": 0x7f800000}
        self.assertTrue(float_model.allows(old, new, opposite))
        self.assertFalse(float_model.allows(old, new, opposite, float_model.Target(ordered=(1,))))

    def test_the_expected_verdicts(self):
        """A constant expression needs no live-in. Adding +0 to -0 loses the sign."""
        for name, (_, old, new, want) in CASES.items():
            if want in (PROVED, REFUTED):
                with self.subTest(name):
                    self.assertEqual(float_model.allows(old, new, arithmetic_input(name)), want == PROVED)


class Import(unittest.TestCase):
    def test_a_form_without_a_meaning_names_the_gap(self):
        """No format, a flag, an undefined operand, and an i32 result that AMDGPU does not have for the format."""
        names = {n for n, c in CASES.items() if c[3] not in (PROVED, REFUTED, None)}
        self.assertEqual(names, {"untyped_add", "untyped_compare", "flag_add", "flag_compare", "undef_add", "wide_bf16"})
        for name in names:
            with self.subTest(name):
                self.assertTrue(any(u.startswith(CASES[name][3]) for u in unknowns(name)), unknowns(name))

    def test_position_of_the_immediate(self):
        import mir
        for name, normal, misplaced in (("class_quiet_f32", "%2(f32), 3", "3, %2(f32)"),
                                         ("swap_oeq", "floatpred(oeq), %2(f32), %3", "%2(f32), %3, floatpred(oeq)")):
            lines = [line.replace(normal, misplaced) for line in CASES[name][1]]
            self.assertNotEqual(lines, CASES[name][1])
            with self.assertRaisesRegex(mir.Invalid, "immediate"):
                graph_of(name, lines)

    def test_the_operation_names_its_format(self):
        """29B09: equal bits in two formats are two operations."""
        def keys(name):
            return [i["opKey"] for i in graph_of(name, CASES[name][1])["instrs"]]
        for ty in WIDTH:
            self.assertIn(f"G_FMUL:{ty}", keys("mul_one_" + ty))
            self.assertIn("G_FCMP:olt", keys("swap_olt" if ty == "f32" else "swap_" + ty))
        self.assertIn("G_FSQRT:f32", keys("sqrt_of_abs"))
        self.assertEqual((keys("swap_bf16").count("G_SHL"), keys("swap_f16").count("G_SHL")), (2, 0))

    def test_only_the_family_writes_a_key(self):
        """`G_FCMP:oeq` comes only from the family, after it has read the formats. A form in the text with the key has no meaning."""
        for name, plain in (("swap_oeq", "G_FCMP"), ("class_quiet_f32", "G_IS_FPCLASS")):
            body = CASES[name][1]
            key = next(i["opKey"] for i in graph_of(name, body)["instrs"] if i["opKey"].startswith(plain))
            self.assertTrue(float_ops.known(key))
            with self.subTest(key):
                try:
                    doc = graph_of(name, [s.replace(plain, key) for s in body])
                except Exception:
                    continue
                self.assertTrue(any((i["effects"] or {}).get("unknowns") for i in doc["instrs"]))
        self.assertFalse(float_ops.known("G_IS_FPCLASS:1024"))
        self.assertFalse(float_ops.shape("G_FCMP:oeq", 1, (16, 32)))

    def test_environments(self):
        """Arithmetic and comparisons require consistent IR and machine modes. A class and a sign operation do not."""
        for attribute in ("strictfp", "denormal_fpenv(preservesign)"):
            for name, needed in NEEDS_ENVIRONMENT.items():
                with self.subTest(name, attribute=attribute):
                    found = unknowns(name, attribute)
                    self.assertEqual(any(u.startswith("fp-") for u in found), needed, found)

    def test_every_case_of_the_ledger(self):
        """Each case of 29B01 to 29B08 has a pair for each direction that its kind names, and no pair names another case."""
        items = json.loads((fx.ROOT / "docs/phase29/ledger.json").read_text())["items"]
        found = {}
        for ids, _, _, want in CASES.values():
            for x in ids:
                found.setdefault(x, set()).add(want)
        for item in IDS[:8]:
            for case, row in items[item]["cases"].items():
                with self.subTest(f"{item}.{case}"):
                    self.assertLessEqual({dict(P=PROVED, R=REFUTED)[k] for k in row["kind"].split()}, found.get(f"{item}.{case}", set()))
        self.assertLessEqual(set(found), {f"{i}.{c}" for i in IDS for c in items[i]["cases"]})


class Search(unittest.TestCase):
    def test_a_site_has_each_result(self):
        """The symbolic results of a site cover each result with a choice number."""
        for f in FORMATS.values():
            for op in (*float_arith.BINARY.values(), None):
                inst = ("arith", op, f.name, f.width, 2, 0, 1) if op else ("root", f.name, f.width, 2, 0)
                # The invalid operation has the preferred NaN with either sign.
                xs = (f.top << f.frac | 1, 0) if op else (f.signbit | 1,)
                with self.subTest(op=op, ty=f.name):
                    patterns = [search.literals(v, f.width) for v in search.results(inst, xs, 1, None)]
                    for purpose, (_, value) in nan_results(f).items():
                        if not op and purpose not in ("preferred", "negative_preferred"):
                            continue  # sqrt of a negative number has no operand payload.
                        self.assertTrue(any(all(bit > 1 or bit == value >> i & 1 for i, bit in enumerate(p)) for p in patterns),
                                        (inst, [hex(x) for x in xs], hex(value)))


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

    def test_the_python_results_are_the_lean_results(self):
        """29B09: `Semantics` compares the same Python functions with the reference."""
        rows = []
        for f in FORMATS.values():
            for op, x, y, want in arithmetic_cases(f.name).values():
                rows.append((f"FPFormat{f.lean}.arith .{op} {x} {y}", want, "some "))
                if want is not None:
                    rows.append((f"arithRun .none .{op} {f.lean} {x} {y} 0", want, ""))
            for x, want in roots(f.name).values():
                rows.append((f"FPFormat{f.lean}.root {x}", want, "some "))
                if want is not None:
                    rows.append((f"rootRun .none {f.lean} {x} 0", want, ""))
            if f.name != "bf16":
                bits = f"BitVec.ofNat {f.width}"
                rows += [(f"FPBits.orderBit ({bits} {x}) ({bits} {y})", bit, "") for x, y, bit in comparison_cases(f.name).values()]
        rows += [(f"FPBits.classBit ({x}#32)", 1 << k, "") for k, x in enumerate(CLASSES.values())]
        tests = [f"({a} == {'none' if b is None else some + str(b)})" for a, b, some in rows]
        run_lean(self, text="import GMIR.FPProgram\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(tests[k:k + 100])}] : List Bool).all id = true := by decide +kernel\n" for k in range(0, len(tests), 100)))


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases, shards = CASES, 6

    def test_no_counterexample_for_a_correct_pair(self):
        tested = 0
        for name, (_, old, new, want) in CASES.items():
            if want == PROVED:
                docs = dict(old=graph_of(name, old), new=graph_of(name, new))
                if region_program.model(docs) is region_float.FPProgram:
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
        self.assertTrue(FORMATS["f32"].is_nan(self.witness("self_equal")))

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
        self.assertEqual(FORMATS["f32"].sign(self.witness("sqrt_of_abs")), 1)

    def test_29b09(self):
        """One exact and one rounded result in each format. f32 has its cases in the other items."""
        self.item("29B09", 9, 3)
        for name, op, *bits, result in (("mul_exact_f16", ref.mul, 0x3e00, 0x3e00, 0x4080), ("div_third_bf16", ref.div, 0x3f80, 0x4040, 0x3eab)):
            self.assertEqual(op(name.rsplit("_", 1)[1], *bits), result)
            self.decided(PROVED, name)

    def witness(self, name):
        """The first input of the refutation."""
        return self.inputs(name)["$vgpr0"]

    def test_a_larger_function(self):
        """An operation with a partner, equal operations, a chain, dead operations, and the wrong form of each."""
        self.decided(PROVED, "sum_operands", "sum_merge", "root_merge", "chain", "dead_removed_arith", "dead_added_arith", "compare_of_sum")
        self.decided(REFUTED, "sum_changed", "sum_is_difference", "sum_split", "root_split", "chain_wrong", "other_format_arith")

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_rules(self):
        """Each rule has a production case with arithmetic."""
        for name, rules in dict(sum_operands={"site"}, sum_merge={"site", "twin"}, div_third={"fold"}, sqrt_two={"constant"},
                                add_minus_zero_f32={"keep"}, add_minus_zero_left={"keepLeft"}, dead_removed_arith={"old"},
                                dead_added_arith={"new"}).items():
            with self.subTest(name):
                self.assertLessEqual(rules, set(self.steps(name)))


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
                self.assertEqual(rows[name]["status"], replays[name]["claim"]["status"])
                if needed:
                    self.assertIn(rows[name]["status"], ("UNSUPPORTED", "UNKNOWN"), rows[name])
                else:
                    self.assertEqual(rows[name]["status"], PROVED, rows[name])
                    self.assertEqual((rows[name]["function"]["theorem"], rows[name]["function"]["axioms"]), (*STATEMENTS[PROVED], AXIOMS))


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
                    self.assertIn(rows[name]["status"], ("UNSUPPORTED", "UNKNOWN"), rows[name])
                else:
                    self.assertEqual(rows[name]["status"], want, rows[name])
                    self.assertEqual(rows[name]["function"]["theorem"], ("¬" if want == REFUTED else "") + "beforeP.Refines contract afterP")


@fx.real_library_check
class Forgery(Forged, unittest.TestCase):
    """Strict replay rejects the evidence after each change, also with new digests. Lean itself rejects the changes in `lean`."""
    cases = CASES

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_fold(self):
        def other_result(doc):
            self.step(doc, "fold")["result"] ^= 1

        def other_operand(doc):
            self.step(doc, "fold")["right"] ^= 1

        def exchanged(doc):
            step = self.step(doc, "fold")
            step["left"], step["right"] = step["right"], step["left"]

        def as_constant(doc):
            """The rule for one operand."""
            step = self.step(doc, "fold")
            step.update(rule="constant", value=step.pop("left"))
            del step["right"]
        self.forged("div_third", "composition.json", other_result, other_operand, exchanged, as_constant,
                    lean=(other_result, other_operand, exchanged))

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_nan(self):
        def other_payload(doc):
            self.step(doc, "fold")["result"] ^= 1

        def extra_payload(doc):
            """No proof can select a payload that only some targets have."""
            self.step(doc, "fold")["choice"] = 6

        def number(doc):
            self.step(doc, "fold")["result"] = 0
        changes = other_payload, extra_payload, number
        self.forged("mul_invalid_preferred", "composition.json", *changes, lean=changes)

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_neutral_operand(self):
        def plus_zero(doc):
            self.step(doc, "keep")["value"] = 0

        def other_mate(doc):
            self.step(doc, "keep")["mate"] += 1

        def other_side(doc):
            self.step(doc, "keep")["rule"] = "keepLeft"

        def as_dead(doc):
            """Without the rule the result has no relation to the new side."""
            step = self.step(doc, "keep")
            del step["value"], step["mate"]
            step["rule"] = "old"
        changes = plus_zero, other_mate, other_side, as_dead
        self.forged("add_minus_zero_f32", "composition.json", *changes, lean=changes)

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_refutation(self):
        def other_input(doc):
            """1.0 + 0 is 1.0, so this is no counterexample."""
            doc["inputs"] = {k: 0x3f800000 for k in doc["inputs"]}

        def undefined_source(doc):
            doc["ends"]["old"]["kind"] = "undefined"
        self.forged("add_plus_zero_f32", "refutation.json", other_input, undefined_source, lean=(other_input,))


if __name__ == "__main__":
    unittest.main()
