"""Floating-point formats and NaN results in the function pipeline (Phase 2.9, 29A01 to 29A08).

`Semantics`, `Import` and `Search` use Python only. `Lean` runs tests/RegionFloat.lean and compares the Python results with the
Lean definitions. `Production` runs `gmir diff` and strict replay on each pair of float_cases.py. A method `test_29aNN` has the
acceptance ID 29ANN. `Forgery` changes evidence and expects a rejection.
"""
import json
from pathlib import Path
import re
import tempfile
import unittest

import native_report
import region_fixtures as fx
import float_cases
import float_env
import float_model
import float_reference as ref
import region_choice
import region_float
import region_float_search as search
import region_program
import region_replay
from float_format import FORMATS, Gap, cast_value, fixed, permitted
from region_core import evidence
from region_core.canon import RegionError
from float_verdicts import PROVED, REFUTED, REJECTED, STATEMENTS, Forged, Verdicts, modules, run_lean, run_legal
from slots import slot
from test_flags import AXIOMS

CASES = float_cases.build()
PAIRS = [(a, b) for a in FORMATS for b in FORMATS if FORMATS[a].width != FORMATS[b].width]
# 29A01: the frozen patterns of docs/phase29/ledger.json as numbers. The two signs of 0, the least and the largest subnormal, the
# least and the largest normal number, infinity, the quiet and the signaling NaN, then 1.0.
BOUNDARY = {ty: [int(x, 16) for x in text.split()] for ty, text in dict(
    f16="0000 8000 0001 8001 03ff 83ff 0400 8400 7bff fbff 7c00 fc00 7e00 fe00 7c01 fc01 3c00",
    bf16="0000 8000 0001 8001 007f 807f 0080 8080 7f7f ff7f 7f80 ff80 7fc0 ffc0 7f81 ff81 3f80",
    f32="""00000000 80000000 00000001 80000001 007fffff 807fffff 00800000 80800000 7f7fffff ff7fffff 7f800000 ff800000
        7fc00000 ffc00000 7f800001 ff800001 3f800000""",
    f64="""0000000000000000 8000000000000000 0000000000000001 8000000000000001 000fffffffffffff 800fffffffffffff
        0010000000000000 8010000000000000 7fefffffffffffff ffefffffffffffff 7ff0000000000000 fff0000000000000
        7ff8000000000000 fff8000000000000 7ff0000000000001 fff0000000000001 3ff0000000000000""").items()}


def graph(name, side=0, text=None, cases=CASES):
    """The graph of the production path. Generation and strict replay both call `region_replay.project`."""
    return region_replay.project(text or fx.module({name: cases[name][1 + side]}), name, "old")[2].doc


def graphs(name, cases=CASES):
    return {s: graph(name, k, cases=cases) for k, s in enumerate(("old", "new"))}


def unknowns(doc):
    return [u for i in doc["instrs"] for u in (i["effects"] or {}).get("unknowns", ())]


def with_attributes(names):
    """One module with the fold of `trip_f16` in each environment of float_cases.ENVIRONMENTS."""
    texts = []
    for text in modules({n: CASES["trip_f16"] for n in names}):
        groups = re.search(r"  attributes #0 = \{ (.*) \}\n", text)
        lines = []
        for k, name in enumerate(names):
            text = text.replace(f"@{name}() #0 ", f"@{name}() #{k} ")
            lines.append(f"  attributes #{k} = {{ {float_cases.ENVIRONMENTS[name][0]} {groups[1]} }}\n")
        texts.append(text.replace(groups[0], "".join(lines)))
    return texts


class Semantics(unittest.TestCase):
    """The Python tables against float_reference.py and the text of LangRef.md in float_model.py."""

    def test_finite_results(self):
        """A preserved negative zero has only the destination sign bit."""
        for a, b in PAIRS:
            x, want = FORMATS[a].signbit, FORMATS[b].signbit
            self.assertEqual(cast_value(FORMATS[a], FORMATS[b], x), want)
            self.assertEqual(ref.convert(a, b, x), want)

    def test_nan_results(self):
        """The high payload bit survives resizing. A target may add payload 5."""
        for a, b in PAIRS:
            f, g = FORMATS[a], FORMATS[b]
            x = f.top << f.frac | 1 << (f.frac - 2)
            want = set(float_model.convert(a, b, x, float_model.Target(extra=(5,))))
            self.assertEqual(permitted(f, g, x, (5,)), want)
            self.assertIn((g.top << g.frac) | (1 << (g.frac - 1)) | 5, want)

    def test_open_conversions(self):
        """Both finite values round-trip exactly. The extra NaN payload is target-dependent."""
        self.assertEqual(float_cases.OPEN, {"nan_constant_other_payload"})
        for name in ("reverse_number_f16", "reverse_number_bf16"):
            for side in CASES[name][1:3]:
                self.assertEqual(float_model.outcomes(side, {}, float_model.Target()), {(0x3c01,)}, name)
        old, new = CASES["nan_constant_other_payload"][1:3]
        self.assertFalse(float_model.allows(old, new, {}))
        self.assertTrue(float_model.allows(old, new, {}, float_model.Target(extra=(1,))))

    def test_anyext_keeps_only_the_low_half(self):
        """The sign of half -0 is fixed. ANYEXT permits a set upper bit that ZEXT excludes."""
        _, _, keep, _ = CASES["trip_anyext"]
        word = float_model.outcomes(keep, {"$vgpr0": 0x8000}, float_model.Target())
        self.assertEqual(word, {(float_model.AnyExt(0x8000, 16),)})
        self.assertTrue(float_model.permits(word, {(0x80008000,)}))
        self.assertFalse(float_model.permits(word, {(0x80000000,)}))
        self.assertFalse(float_model.permits({(0x8000,)}, word))

    def test_the_expected_verdicts(self):
        """Keeping the original signaling NaN is legal. Introducing a new sign or payload is observable."""
        for name, (_, old, new, want) in CASES.items():
            if want in (PROVED, REFUTED):
                if name == "vector_f16":
                    import float_text_model
                    self.assertTrue(float_text_model.refines(*(lines[2:] for lines in (old, new)), {"$vgpr0": 0x3c007c01}))
                    continue
                # A signaling NaN separates an original payload from a quieted
                # or independently chosen one. Use a clear branch bit to take bb.1.
                x = 0x7f81 if "bf16" in name else 0x7c01
                if name.endswith("f32"):
                    x = 0x7f800001
                if name == "drop_abs":
                    x = 0x8000
                if name == "other_format":
                    x = 0x3c00  # 1 in half, 1/128 in bf16
                state = {"$vgpr0": x, "$vgpr1": 8, "$vgpr0_vgpr1": 0x7ff0000000000001}
                with self.subTest(name):
                    self.assertEqual(float_model.allows(old, new, state), want == PROVED)


class Import(unittest.TestCase):
    def test_a_type_without_a_format_names_the_gap(self):
        """29A02: `s16` and `i16` name no format, also in a vector (29A08.format)."""
        names = [n for n, c in CASES.items() if c[3] == "fp-format-unknown"]
        self.assertLessEqual({"trip_s16", "trip_i16", "neg_s16", "history_s16", "constant_half_s16", "constant_half_i16",
                              "constant_bfloat_s16", "constant_bfloat_i16"}, set(names))
        for name in names:
            with self.subTest(name):
                self.assertTrue(any(u.startswith("fp-format-unknown") for u in unknowns(graph(name))))

    def test_a_constant_of_another_format_is_refused(self):
        """29A02: the register type and the keyword of the immediate must name one format."""
        keywords = {**float_cases.KEYWORD, "s32": "float", "i32": "float", "s64": "double", "i64": "double"}
        for ty, right in keywords.items():
            for word in ("half", "bfloat", "float", "double"):
                w, digits = int(re.sub(r"\D", "", ty.replace("bf", "f"))), dict(half=4, bfloat=4, float=8, double=16)[word]
                if w != digits * 4:
                    continue    # The verifier rejects it.
                with self.subTest(ty=ty, word=word):
                    text = fx.module(dict(f=[f"%0:_({ty}) = G_FCONSTANT {word} f0x{0x3c00:0{digits}X}"]))
                    want = [] if word == right else ["fp-format-mismatch: constant"]
                    self.assertEqual(unknowns(graph("f", text=text)), want)

    def test_the_operation_names_its_formats(self):
        """29A02: equal bits and equal widths with two formats are two operations."""
        keys = [[i["opKey"] for i in graph(n)["instrs"] if i["opKey"].startswith("G_FP")] for n in ("trip_f16", "trip_bf16")]
        self.assertEqual(keys, [["G_FPEXT:f16:f32", "G_FPTRUNC:f32:f16"], ["G_FPEXT:bf16:f32", "G_FPTRUNC:f32:bf16"]])

    def test_a_constant_keeps_its_bits(self):
        """29A01: no import changes a bit, for each boundary pattern."""
        for ty in FORMATS:
            found = [i["reads"][0]["imm"] for i in graph("import_" + ty)["instrs"] if i["opKey"] == "const"]
            self.assertEqual([int(x, 16) for x in found], BOUNDARY[ty])
            self.assertEqual(len(set(found)), len(BOUNDARY[ty]))

    def test_the_boundary_is_the_frozen_list(self):
        """29A01: each pattern that the ledger names is in the cases, and its negative form too."""
        rows = json.loads((fx.ROOT / "docs/phase29/ledger.json").read_text())["items"]["29A01"]["cases"]
        self.assertEqual(set(rows), set(FORMATS))
        for ty, f in FORMATS.items():
            with self.subTest(ty):
                self.assertEqual(float_cases.boundary(ty), BOUNDARY[ty])
                named = {int(x, 16) for x in re.findall(r"0x([0-9a-f]+)", rows[ty]["expected"])}
                self.assertEqual(bool(named), ty != "f64")
                self.assertLessEqual(named | {x | f.signbit for x in named}, set(BOUNDARY[ty]))
                # The same boundaries in each format: each class of llvm.is.fpclass with the same number of patterns.
                self.assertEqual(*([sorted(ref.class_bit(t, x) for x in BOUNDARY[t]) for t in (ty, "f32")]))

    def test_a_step_with_its_own_rule_has_no_certificate_of_a_region(self):
        """Such a theorem rests on no region record, so the composition can name no certificate and no facts of a region."""
        contexts = [dict(region="r", rewrite="0.mir")]
        for kind in ("float", "planned"):
            with self.subTest(kind):
                own = dict(kind=kind, certificate="0" * 64 + ".gmir") if kind == "planned" else dict(kind=kind)
                doc = dict(blocks=[dict(steps=[own])])
                self.assertTrue(evidence.alone(doc))
                self.assertEqual(evidence.contextual(doc), {})
                with self.assertRaisesRegex(RegionError, "contextual certificates"):
                    evidence.contextual(dict(doc, contexts=contexts))
                with self.assertRaisesRegex(RegionError, "region certificates"):
                    evidence.planned(dict(blocks=[dict(steps=[own, dict(kind="region")])]))
        plain = dict(blocks=[dict(steps=[dict(kind="region")])], contexts=contexts)
        self.assertFalse(evidence.alone(plain))
        self.assertEqual(evidence.contextual(plain), dict(r="0"))

    def test_environments(self):
        """29A04.target: the attribute alone is no environment, because `machineFunctionInfo` must agree with it. The reason names
        the difference. test_float_modes.py has the environments with both parts."""
        names = list(float_cases.ENVIRONMENTS)
        text, _ = with_attributes(names)
        for name in names:
            with self.subTest(name):
                want = float_cases.ENVIRONMENTS[name][1]
                try:
                    # A dynamic mode is no fault of the text. The operation that needs the mode has the gap.
                    modes = float_env.read(text, name)
                    self.assertEqual(modes == float_env.Modes(), want is None)
                    self.assertTrue(want is None or "dynamic" in (*modes.base, *modes.single), modes)
                except Gap as exc:
                    self.assertTrue(str(exc).startswith(want or "None"), exc)
                found = set(unknowns(graph(name, text=text)))
                self.assertEqual({"nondeterministic-value"} == found, want is None, found)
                self.assertTrue(want is None or any(x.startswith(want) for x in found), found)

    def test_a_sign_operation_has_no_environment(self):
        """29A07: LangRef defines G_FNEG and G_FABS on the bits, so a denormal mode has no effect on them."""
        text = fx.module({"double_neg_f16": CASES["double_neg_f16"][1]}).replace(
            "attributes #0 = { ", "attributes #0 = { denormal_fpenv(preservesign) ")
        self.assertEqual(unknowns(graph("double_neg_f16", text=text)), [])


class Search(unittest.TestCase):
    def test_a_site_has_each_result(self):
        """The symbolic results of a site cover each result with a choice number."""
        for a, b in [*PAIRS, *((f, None) for f in FORMATS)]:
            f, g = FORMATS[a], FORMATS[b or a]
            inst = ("cast", a, b, g.width, 1, 0) if b else ("canon", a, f.width, 1, 0)
            x = f.top << f.frac | 1
            patterns = [search.literals(v, g.width) for v in search.results(inst, (x,), 1, None)]
            results = (float_model.convert(a, b, x, float_model.Target()) if b else
                       float_model.canonicalize(a, x, float_model.Target()))
            for value in results:
                self.assertTrue(any(all(bit > 1 or bit == value >> i & 1 for i, bit in enumerate(p)) for p in patterns),
                                (a, b, hex(value)))


class Lean(unittest.TestCase):
    def test_theorems(self):
        """29A01, 29A04, 29A05, 29A07 and 29A08: the theorems, and their axioms."""
        self.assertEqual(run_lean(self, "tests/RegionFloat.lean").strip(), "5 theorems here, 20 in the library")

    def test_the_python_results_are_the_lean_results(self):
        rows = []
        for a, b in PAIRS:
            f, g = FORMATS[a], FORMATS[b]
            # Choice 4 carries the high payload and the signaling bit, even with discarded high choice bits.
            nan = (f.top << f.frac) | (1 << (f.frac - 2))
            want = (g.top << g.frac) | (1 << (g.frac - 2))
            inst, n = ("cast", a, b, g.width, 1, 0), 4 + (1 << g.coins)
            self.assertEqual(region_choice.run_one(inst, {(f.width, 0): nan}, n)[g.width, 1], want)
            self.assertEqual(fixed(f, g, nan, 4), want)
            rows.append(f"(castRun .none {f.lean} {g.lean} {nan} ({n} % 2 ^ FPFormat.coins {g.lean}), {want})")
            rows.append(f"(castRun .none {f.lean} {g.lean} {f.signbit} 0, {g.signbit})")
        parts = [rows[k:k + 200] for k in range(0, len(rows), 200)]
        text = "import GMIR.FPProgram\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(p)}] : List (Nat × Nat)).all (fun x => x.1 == x.2) = true := by decide +kernel\n" for p in parts)
        # 29A01: `boundary_classes` is about the frozen patterns.
        text += "".join(f"example : (FPFormat.boundary {f.lean}).map Prod.fst = {BOUNDARY[f.name]} := by decide +kernel\n"
                        for f in FORMATS.values())
        run_lean(self, text=text)


@fx.real_library_check
class Production(Verdicts, unittest.TestCase):
    cases = CASES

    def test_no_counterexample_for_a_correct_pair(self):
        for name, (_, _, _, want) in CASES.items():
            if want == PROVED and "import" not in name:
                docs = graphs(name)
                if region_program.model(docs) is region_float.FPProgram:
                    with self.subTest(name):
                        self.assertNotEqual(self.rows[name]["status"], REFUTED)
                        self.assertNotEqual(self.replays[name]["claim"]["status"], REFUTED)

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES) - set(REJECTED))
        for want in (PROVED, REFUTED):
            self.decided(want, *(n for n, c in CASES.items() if c[3] == want))
        self.refused(*(n for n, c in CASES.items() if c[3] not in (PROVED, REFUTED)))
        self.assertEqual({n for n, c in CASES.items() if c[3] is None}, float_cases.OPEN)

    def test_29a01(self):
        for ty in FORMATS:
            self.decided(PROVED, "import_" + ty)
            self.decided(REFUTED, "import_quieted_" + ty)

    def test_29a02(self):
        self.decided(PROVED, "one_f16", "small_bf16")
        self.decided(REFUTED, "one_as_bf16")
        self.refused("trip_s16", "trip_i16", "neg_s16", "constant_half_s16", "constant_half_i16", "constant_bfloat_s16",
                     "constant_bfloat_i16")

    def test_29a03(self):
        self.decided(PROVED, "bitcasts")
        self.decided(REFUTED, "zero_sign")

    def test_29a05(self):
        self.decided(PROVED, *self.of("29A05.narrow", PROVED))
        self.decided(REFUTED, *self.of("29A05.widen", REFUTED))
        for name, bits in (("reverse_signaling_f16", 0x7c01), ("reverse_quiet_f16", 0x7e01)):
            text = "\n".join(CASES[name][1])
            self.assertIn(f"i16 {bits}", text)

    def test_29a06(self):
        """The evidence has one target execution, and the kernel excludes every source execution."""
        self.decided(PROVED, *self.of("29A06.merge", PROVED))
        self.decided(REFUTED, *self.of("29A06.split", REFUTED))
        if "split" not in self.gaps:
            self.assertEqual(self.rows["split"]["function"]["ends"], dict(old="returns", new="returns"))
            self.assertEqual(self.rows["split"]["function"]["theorem"], "beforeP.Refuted afterP")

    def test_29a07(self):
        self.decided(PROVED, *self.of("29A07.sign", PROVED), *self.of("29A07.canonicalize", PROVED))
        self.decided(REFUTED, *self.of("29A07.sign", REFUTED), *self.of("29A07.canonicalize", REFUTED))

    def test_29a08(self):
        """The frozen historical pair has no format, so it has no verdict. The scalar pairs with a format have one."""
        self.refused("history_s16")
        self.decided(PROVED, "trip_f16", "trip_bf16")
        self.decided(REFUTED, "reverse_signaling_f16", "reverse_quiet_f16")

    def test_a_larger_function(self):
        """Integer code that also changes, branches, other readers and dead conversions."""
        self.decided(PROVED, "trip_and_masks", "trip_in_branch", "context_only", "dead_removed", "dead_added")
        self.decided(REFUTED, "trip_and_wrong_mask", "reverse_in_branch", "trip_with_reader")
        if "reverse_in_branch" not in self.gaps:
            self.assertEqual(set(self.rows["reverse_in_branch"]["function"]["inputs"]), {"$vgpr0", "$vgpr1"})

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_rules(self):
        """Each rule for a conversion has a production case. The other rules are in test_region_arith and test_region_fused."""
        for name, rules in dict(trip_f16={"extend", "truncate"}, merge={"site", "twin"}, one_f16={"constant"},
                                dead_removed={"old"}, dead_added={"new"}).items():
            with self.subTest(name):
                self.assertLessEqual(rules, set(self.steps(name)))
        self.assertEqual(set().union(*(self.steps(n) for n in ("trip_f16", "merge", "one_f16", "dead_removed", "dead_added"))) & set(
            region_float.RULES), {"extend", "truncate", "twin", "constant", "old", "new"})

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_root_rests_on_no_region(self):
        """The theorem of a fold uses no region certificate, and the proof plan says so."""
        plan, records = (json.loads((self.evidence("trip_f16") / (n + ".json")).read_text()) for n in ("proof-plan", "instances"))
        self.assertTrue(all(x["status"] != PROVED for x in records["instances"]))
        nodes = {x["kind"]: x for x in plan["nodes"]}
        self.assertEqual((nodes["root"]["status"], nodes["composition"]["status"], nodes["apply"]["status"]),
                         ("checked", "checked", "unresolved"))
        self.assertEqual(nodes["root"]["dependencies"], [nodes["composition"]["id"]])


@fx.real_library_check
class Environments(unittest.TestCase):
    def test_29a04(self):
        """The target has no flush and no NaN rule here. Each of these environments that is not the default one is dynamic, refused
        or stated by the attribute only, so it has no verdict. Strict replay gives the same answers."""
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, manifests = run_legal(Path(tmp) / "0", with_attributes(list(float_cases.ENVIRONMENTS)))
        replays = {x["name"]: x for x in manifests}
        self.assertEqual((set(rows), set(replays)), (set(float_cases.ENVIRONMENTS),) * 2)
        for name, (_, want) in float_cases.ENVIRONMENTS.items():
            with self.subTest(name):
                row, again = rows[name], replays[name]
                self.assertEqual(row["status"], again["claim"]["status"], row)
                if want:
                    self.assertIn(row["status"], ("UNSUPPORTED", "UNKNOWN"), row)
                    self.assertTrue(row["reason"], row)
                    self.assertFalse(again.get("function"))
                else:
                    self.assertEqual((again["status"], again["function"]["status"]), ("ACCEPTED", PROVED))
                    self.assertEqual((row["function"]["theorem"], row["function"]["axioms"]), (*STATEMENTS[PROVED], AXIOMS))


@fx.real_library_check
class Forgery(Forged, unittest.TestCase):
    """Strict replay rejects the evidence after each change, also with new digests. Lean itself rejects the changes in `lean`."""

    cases = CASES

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_fold(self):
        def other_operand(doc):
            self.step(doc, "truncate")["operand"] += 1

        def other_mate(doc):
            self.step(doc, "truncate")["mate"] += 1

        def as_dead(doc):
            """Without the rule the result has no relation to the new side."""
            step = self.step(doc, "truncate")
            del step["operand"], step["mate"]
            step["rule"] = "old"

        def no_fact(doc):
            self.step(doc, "extend")["rule"] = "old"

        def wrong_side(doc):
            self.step(doc, "extend")["rule"] = "new"

        def unknown_rule(doc):
            self.step(doc, "extend")["rule"] = "assume"

        def as_integer(doc):
            self.step(doc, "extend").update(kind="oldOnly")
        self.forged("trip_f16", "composition.json", other_operand, other_mate, as_dead, no_fact, wrong_side, unknown_rule,
                    as_integer, lean=(other_operand, other_mate, as_dead, no_fact))

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_constant(self):
        def other_result(doc):
            self.step(doc, "constant")["result"] ^= 1

        def extra_payload(doc):
            """No proof can select a payload that only some targets have."""
            self.step(doc, "constant")["choice"] = 6

        def other_value(doc):
            self.step(doc, "constant")["value"] ^= 1
        self.forged("nan_constant_quieted", "composition.json", other_result, extra_payload, other_value,
                    lean=(other_result, extra_payload, other_value))

    @native_report.retired(native_report.DOCUMENTS)
    def test_forged_refutation(self):
        def no_fuel(doc):
            doc["ends"]["old"]["fuel"] = 0

        def one_source_execution(doc):
            doc["ends"]["old"]["every"] = False

        def allowed_execution(doc):
            """Equal choices of the two conversions give a pair that the source permits."""
            doc["ends"]["new"]["coins"] = [[0] * len(row) for row in doc["ends"]["new"]["coins"]]

        def number(doc):
            """For an operand that is no NaN there is one result."""
            doc["inputs"] = {k: 0x3c00 for k in doc["inputs"]}
        self.forged("split", "refutation.json", no_fuel, one_source_execution, allowed_execution, number,
                    lean=(allowed_execution, number))


if __name__ == "__main__":
    unittest.main()
