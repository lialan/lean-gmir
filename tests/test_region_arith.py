"""Comparison, classes, sign operations and basic arithmetic in the function pipeline (Phase 2.9, 29B01 to 29B09).

`Semantics`, `Import` and `Search` use Python only. `Lean` runs tests/RegionArith.lean and compares the Python results with the
Lean definitions. `Production` runs `gmir diff` and strict replay on each pair of float_arith_cases.py. A method `test_29bNN`
has the acceptance ID 29BNN. `Environments` has functions with another mode. `Memory` has functions with an access. `Forgery`
changes evidence and expects a rejection.
"""
import json
from pathlib import Path
import random
import re
import tempfile
import unittest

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
from float_arith_cases import CLASSES, NEEDS_ENVIRONMENT, PREDICATES, WIDTH, inverse, swapped
from float_format import FORMATS
from float_verdicts import PROVED, REFUTED, TOP, Forged, Verdicts, graph_of, modules, run_lean, run_legal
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


def samples(f, rng, count):
    """The boundary patterns, then random ones. Half of these are numbers near 1, so many results are finite."""
    near = [rng.getrandbits(1) << f.width - 1 | f.bias + rng.randrange(-3, 4) << f.frac | rng.getrandbits(f.frac) for _ in range(count // 2)]
    return [*float_cases.boundary(f.name), *near, *(rng.getrandbits(f.width) for _ in range(count - count // 2))]


def operands(f, op):
    """Each tuple of boundary patterns."""
    edge = float_cases.boundary(f.name)
    return [(x, y) for x in edge for y in edge] if op else [(x,) for x in edge]


class Semantics(unittest.TestCase):
    """The Python tables of the product against float_reference.py and float_model.py, which share no code with them."""

    def test_arithmetic(self):
        """29B05 to 29B07 and 29B09: one rounding of the exact value, or an invalid operation."""
        for f in FORMATS.values():
            rng, seen = random.Random(f.name), set()
            some = samples(f, rng, 1200)
            pairs = operands(f, "add") + list(zip(some, rng.sample(some, len(some))))
            # A partner that differs in few low bits and perhaps in the sign: cancellation.
            pairs += [(x, x ^ rng.getrandbits(4) ^ rng.getrandbits(1) << f.width - 1) for x in some]
            for op, run in OPERATIONS.items():
                for x, y in pairs:
                    if not f.is_nan(x) and not f.is_nan(y):
                        want = run(f.name, x, y)
                        self.assertEqual(float_arith.arithmetic(op, f, x, y), None if want == ref.NAN else want, (op, f.name, hex(x), hex(y)))
                        seen.add((op, "invalid" if want == ref.NAN else f.exponent(want) == f.top))
            self.assertEqual(len(seen), 12)     # Each operation has an invalid, an infinite and a finite result.

    def test_square_root(self):
        """29B08 and 29B09: each pattern of the 16-bit formats, and samples of the others."""
        for f in FORMATS.values():
            for x in range(1 << 16) if f.width == 16 else samples(f, random.Random(8), 5000):
                if not f.is_nan(x):
                    want = ref.sqrt(f.name, x)
                    self.assertEqual(float_arith.square_root(f, x), None if want == ref.NAN else want, (f.name, hex(x)))

    def test_nan_results(self):
        """29B06.nan_set and 29B08.nan: the results that each target has are those of LangRef.md without an extra payload."""
        for f in FORMATS.values():
            for name, op in (*float_arith.BINARY.items(), ("G_FSQRT", None)):
                inst = ("arith", op) if op else ("root",)
                for xs in operands(f, op):
                    want = float_model.arithmetic(name, f.name, xs, float_model.Target())
                    found = {float_arith.permitted(inst, (f,), xs, n) for n in float_arith.choices(inst, (f,), xs)}
                    self.assertEqual(found, set(want), (name, f.name, [hex(x) for x in xs]))

    def test_comparisons(self):
        """29B02: the 16 predicates. A bf16 operand is the upper half of an i32 value."""
        for f in FORMATS.values():
            up = 16 if f.name == "bf16" else 0
            runs = [float_ops.function(f"G_FCMP:{p}", [f.width + up] * 2, 1) for p in PREDICATES]
            some = samples(f, random.Random(2), 40)
            for x in some:
                for y in some:
                    self.assertEqual([run(x << up, y << up) for run in runs], [int(ref.compare(f.name, p, x, y)) for p in PREDICATES],
                                     (f.name, hex(x), hex(y)))

    def test_classes(self):
        """29B04: the ten classes."""
        for f in FORMATS.values():
            up, found = 16 if f.name == "bf16" else 0, set()
            for x in samples(f, random.Random(4), 2000):
                k = ref.class_bit(f.name, x)
                self.assertEqual(float_ops.class_bit(x << up, f.width + up), 1 << k, (f.name, hex(x)))
                found.add(k)
            self.assertEqual(found, set(range(10)))
        self.assertEqual([ref.class_bit("f32", x) for x in CLASSES.values()], list(range(10)))

    def test_sign_of_another_format(self):
        """29B01.copysign: the other bits of the magnitude stay, also for a NaN."""
        for f in FORMATS.values():
            for g in FORMATS.values():
                run = float_ops.function("G_FCOPYSIGN", [f.width, g.width], f.width)
                for x in float_cases.boundary(f.name):
                    for y in float_cases.boundary(g.name):
                        self.assertEqual(run(x, y), x % f.signbit + (f.signbit if y >= g.signbit else 0))

    def test_predicate_tables(self):
        """`swapped` and `inverse` of the cases, against the meaning of each predicate."""
        for p in PREDICATES:
            for x, y in operands(FORMATS["f32"], "add"):
                value = ref.compare("f32", p, x, y)
                self.assertEqual((ref.compare("f32", swapped(p), y, x), ref.compare("f32", inverse(p), x, y)), (value, not value))

    def test_the_expected_verdicts(self):
        """Each expected verdict, by an executor that has no code of the product. It uses four targets."""
        for name, (_, old, new, want) in CASES.items():
            if want in (PROVED, REFUTED) or name in float_arith_cases.OPEN:
                with self.subTest(name):
                    self.assertEqual(float_model.verdict(old, new), want)


class Import(unittest.TestCase):
    def test_a_form_without_a_meaning_names_the_gap(self):
        """No format, a flag, an undefined operand, and an i32 result that AMDGPU does not have for the format."""
        names = {n for n, c in CASES.items() if c[3] not in (PROVED, REFUTED, None)}
        self.assertEqual(names, {"untyped_add", "untyped_compare", "flag_add", "flag_compare", "undef_add", "wide_bf16"})
        for name in names:
            with self.subTest(name):
                self.assertTrue(any(u.startswith(CASES[name][3]) for u in unknowns(name)), unknowns(name))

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
        """Arithmetic and comparisons need the default environment. A class and a sign operation do not."""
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
                for xs in operands(f, op):
                    patterns = [search.literals(v, f.width) for v in search.results(inst, xs, 1, None)]
                    for n in float_arith.choices(inst, (f,), xs):
                        value = float_arith.permitted(inst, (f,), xs, n)
                        self.assertTrue(any(all(bit > 1 or bit == value >> i & 1 for i, bit in enumerate(p)) for p in patterns),
                                        (inst, [hex(x) for x in xs], hex(value)))

    def test_no_counterexample_for_a_correct_pair(self):
        tested = 0
        for name, (_, old, new, want) in CASES.items():
            if want == PROVED:
                docs = dict(old=graph_of(name, old), new=graph_of(name, new))
                if region_program.model(docs) is region_float.FPProgram:
                    inputs = [(r, 64 if "_" in r else 32) for r in sorted(set(re.findall(r"COPY (\$\w+)", "\n".join(old))))]
                    with self.subTest(name):
                        sides = region_program.programs(docs)
                        self.assertIsNone(search.find_refutation(sides["old"], sides["new"], inputs))
                        tested += 1
        self.assertGreater(tested, 60)


class Lean(unittest.TestCase):
    def test_theorems(self):
        """29B01 to 29B09: the theorems, and their axioms."""
        self.assertEqual(run_lean(self, "tests/RegionArith.lean").strip(), "6 theorems here, 32 in the library")

    def test_the_python_results_are_the_lean_results(self):
        """29B09: `Semantics` compares the same Python functions with the reference."""
        rows = []
        for f in FORMATS.values():
            rng = random.Random(f.frac)
            some = samples(f, rng, 24)
            pairs = [(x, y) for x in some[:17:2] for y in some[1:17:3]] + list(zip(some, some[::-1])) + [(x, x ^ rng.getrandbits(3)) for x in some]
            for op in float_arith.BINARY.values():
                for x, y in pairs:
                    if not f.is_nan(x) and not f.is_nan(y):
                        rows.append((f"FPFormat{f.lean}.arith .{op} {x} {y}", float_arith.arithmetic(op, f, x, y), "some "))
                    for n in float_arith.choices(("arith", op), (f,), (x, y)):
                        rows.append((f"arithRun .none .{op} {f.lean} {x} {y} {n}", float_arith.permitted(("arith", op), (f,), (x, y), n), ""))
            for x in some:
                if not f.is_nan(x):
                    rows.append((f"FPFormat{f.lean}.root {x}", float_arith.square_root(f, x), "some "))
                for n in float_arith.choices(("root",), (f,), (x,)):
                    rows.append((f"rootRun .none {f.lean} {x} {n}", float_arith.permitted(("root",), (f,), (x,), n), ""))
            if f.name != "bf16":    # The importer writes these operands as i32 values.
                bits = f"BitVec.ofNat {f.width}"
                rows += [(f"FPBits.classBit ({bits} {x})", float_ops.class_bit(x, f.width), "") for x in some]
                rows += [(f"FPBits.orderBit ({bits} {x}) ({bits} {y})", float_ops.order_bit(x, y, f.width), "") for x, y in pairs]
        self.assertGreater(len(rows), 2500)
        tests = [f"({a} == {'none' if b is None else some + str(b)})" for a, b, some in rows]
        run_lean(self, text="import GMIR.FPProgram\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(tests[k:k + 100])}] : List Bool).all id = true := by decide +kernel\n" for k in range(0, len(tests), 100)))


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases, shards = CASES, 6

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES))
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
        doc = json.loads((self.evidence("div_new_trap") / "refutation.json").read_text())
        self.assertEqual((doc["ends"]["old"]["kind"], doc["ends"]["new"]["kind"]), ("returns", "undefined"))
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
        return self.rows[name]["witnesses"][0]["inputs"]["$vgpr0"]

    def test_a_larger_function(self):
        """An operation with a partner, equal operations, a chain, dead operations, and the wrong form of each."""
        self.decided(PROVED, "sum_operands", "sum_merge", "root_merge", "chain", "dead_removed_arith", "dead_added_arith", "compare_of_sum")
        self.decided(REFUTED, "sum_changed", "sum_is_difference", "sum_split", "root_split", "chain_wrong", "other_format_arith")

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
        """A flushed subnormal number compares as zero, so a comparison and arithmetic get no verdict. Strict replay agrees."""
        texts = [text.replace(DEFAULT, DEFAULT + "denormal_fpenv(preservesign) ") for text in modules(
            {n: CASES[n] for n in NEEDS_ENVIRONMENT})]
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, manifests = run_legal(Path(tmp) / "0", texts)
        replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in manifests}
        for name, needed in NEEDS_ENVIRONMENT.items():
            with self.subTest(name):
                want = "UNSUPPORTED" if needed else PROVED
                self.assertEqual((rows[name]["status"], replays[name]["claim"]["status"]), (want, want), rows[name])
                if not needed:
                    self.assertEqual((rows[name]["function"]["theorem"], rows[name]["function"]["axioms"]), (TOP.format("Program"), AXIOMS))


@fx.real_library_check
class Memory(unittest.TestCase):
    """A comparison is a value of the memory program. An operation with a choice has no site there, so it gives no verdict."""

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
            addition=(add("%1", "%2"), add("%2", "%1"), "UNSUPPORTED"))
        texts = [float_cases.declared(memory_cases.module({n: p[side] for n, p in pairs.items()})) for side in (0, 1)]
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, manifests = run_legal(Path(tmp) / "0", texts)
        replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in manifests}
        for name, (_, _, want) in pairs.items():
            with self.subTest(name):
                self.assertEqual((rows[name]["status"], replays[name]["claim"]["status"]), (want, want), rows[name])
                if want != "UNSUPPORTED":
                    self.assertIn("MemoryProgram.Refines", rows[name]["function"]["theorem"])


@fx.real_library_check
class Forgery(Forged, unittest.TestCase):
    """Strict replay rejects the evidence after each change, also with new digests. Lean itself rejects the changes in `lean`."""
    cases = CASES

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

    def test_forged_refutation(self):
        def other_input(doc):
            """1.0 + 0 is 1.0, so this is no counterexample."""
            doc["inputs"] = {k: 0x3f800000 for k in doc["inputs"]}

        def undefined_source(doc):
            doc["ends"]["old"]["kind"] = "undefined"
        self.forged("add_plus_zero_f32", "refutation.json", other_input, undefined_source, lean=(other_input,))


if __name__ == "__main__":
    unittest.main()
