"""Floating-point formats and NaN results in the function pipeline (Phase 2.9, 29A01 to 29A08).

`Semantics`, `Import` and `Search` use Python only. `Lean` runs tests/RegionFloat.lean and compares the Python results with the
Lean definitions. `Production` runs `gmir diff` and strict replay on each pair of float_cases.py. A method `test_29aNN` has the
acceptance ID 29ANN. `Forgery` changes evidence and expects a rejection.
"""
import json
from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile
import unittest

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
from float_format import FORMATS, cast_value, fixed, permitted
from region_core import evidence
from region_core.canon import RegionError
from slots import each, slot
from test_choice_production import run_pairs, run_texts
from test_flags import AXIOMS
from test_region_replay import edit, reseal

PROVED, REFUTED = "PROVED", "REFUTED"
CASES = float_cases.build()
PAIRS = [(a, b) for a in FORMATS for b in FORMATS if FORMATS[a].width != FORMATS[b].width]
TOP = "GMIR.{0}.Refines Composition.old Composition.new"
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


def graph(name, side=0, text=None):
    """The graph of the production path. Generation and strict replay both call `region_replay.project`."""
    return region_replay.project(text or fx.module({name: CASES[name][1 + side]}), name, "old")[2].doc


def graphs(name):
    return {s: graph(name, k) for k, s in enumerate(("old", "new"))}


def unknowns(doc):
    return [u for i in doc["instrs"] for u in (i["effects"] or {}).get("unknowns", ())]


def with_attributes(names):
    """One module with the fold of `trip_f16` in each environment of float_cases.ENVIRONMENTS."""
    texts = []
    for side in (1, 2):
        text = fx.module({n: CASES["trip_f16"][side] for n in names})
        groups = re.search(r"  attributes #0 = \{ (.*) \}\n", text)
        lines = []
        for k, name in enumerate(names):
            text = text.replace(f"@{name}() #0 ", f"@{name}() #{k} ")
            lines.append(f"  attributes #{k} = {{ {float_cases.ENVIRONMENTS[name][0]} {groups[1]} }}\n")
        texts.append(text.replace(groups[0], "".join(lines)))
    return texts


class Semantics(unittest.TestCase):
    """The Python tables against float_reference.py and the text of LangRef.md in float_model.py."""

    def samples(self, a):
        rng, f = random.Random(a), FORMATS[a]
        return [*float_cases.boundary(a), *(rng.getrandbits(f.width) for _ in range(400))]

    def test_finite_results(self):
        """29A04: one rounding of the exact value, for each pair of formats."""
        for a, b in PAIRS:
            for x in self.samples(a):
                if not FORMATS[a].is_nan(x):
                    self.assertEqual(cast_value(FORMATS[a], FORMATS[b], x), ref.convert(a, b, x), (a, b, hex(x)))

    def test_nan_results(self):
        """29A05 and 29A07: the set of results, with and without extra payloads."""
        for a, b in PAIRS:
            for x in self.samples(a):
                for extra in ((), (1, 5)):
                    want = float_model.convert(a, b, x, float_model.Target(extra=extra))
                    self.assertEqual(set(permitted(FORMATS[a], FORMATS[b], x, extra)), set(want), (a, b, hex(x), extra))

    def test_the_expected_verdicts(self):
        """Each expected verdict, by an executor that has no code of the product. It uses three targets."""
        for name, (_, old, new, want) in CASES.items():
            if want in (PROVED, REFUTED) or name in float_cases.OPEN:
                with self.subTest(name):
                    found = float_model.verdict(old, new)
                    self.assertEqual(found, PROVED if name.startswith("reverse_number") else want)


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
        """29A04.target: a conversion has a meaning in the default environment only, and the reason names the difference."""
        names = list(float_cases.ENVIRONMENTS)
        text, _ = with_attributes(names)
        for name in names:
            with self.subTest(name):
                want = float_cases.ENVIRONMENTS[name][1]
                self.assertTrue((float_env.gap(text, name) or "None").startswith(want or "None"), float_env.gap(text, name))
                found = set(unknowns(graph(name, text=text)))
                self.assertEqual({"nondeterministic-value"} == found, want is None, found)

    def test_a_sign_operation_has_no_environment(self):
        """29A07: LangRef defines G_FNEG and G_FABS on the bits, so a denormal mode has no effect on them."""
        text = fx.module({"double_neg_f16": CASES["double_neg_f16"][1]}).replace(
            "attributes #0 = { ", "attributes #0 = { denormal_fpenv(preservesign) ")
        self.assertEqual(unknowns(graph("double_neg_f16", text=text)), [])


class Search(unittest.TestCase):
    def test_a_site_has_each_result(self):
        """The symbolic results of a site cover each result with a choice number."""
        rng = random.Random(3)
        for a, b in [*PAIRS, *((f, None) for f in FORMATS)]:
            inst = ("cast", a, b, FORMATS[b].width, 1, 0) if b else ("canon", a, FORMATS[a].width, 1, 0)
            f, g = FORMATS[a], FORMATS[b] if b else None
            for x in [*float_cases.boundary(a), *(f.nan(k & 1, k >> 1 & 1, rng.getrandbits(f.frac - 1) | 1) for k in range(8))]:
                patterns = [search.literals(v, (g or f).width) for v in search.results(inst, x, 1, None)]
                values = [f.nan(s, 1, f.payload(x)) for s in (0, 1)] if b is None and f.is_nan(x) else [
                    fixed(f, g, x, k) for k in range(6)]
                for value in values:
                    self.assertTrue(any(all(bit > 1 or bit == value >> i & 1 for i, bit in enumerate(p)) for p in patterns),
                                    (a, b, hex(x), hex(value)))

    def test_no_counterexample_for_a_correct_pair(self):
        inputs = [("$vgpr0", 32), ("$vgpr1", 32)]
        for name, (_, _, _, want) in CASES.items():
            if want == PROVED and "import" not in name:
                docs = graphs(name)
                if region_program.model(docs) is region_float.FPProgram:
                    with self.subTest(name):
                        sides = region_program.programs(docs)
                        self.assertIsNone(search.find_refutation(sides["old"], sides["new"], inputs))


class Lean(unittest.TestCase):
    def lean(self, *paths, text=None):
        with tempfile.TemporaryDirectory() as tmp, slot():
            if text is not None:
                paths = Path(tmp) / "Test.lean",
                paths[0].write_text(text)
            run = subprocess.run(["lake", "env", "lean", *map(str, paths)], cwd=fx.ROOT, capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, (run.stdout + run.stderr)[:3000])
        return run.stdout

    def test_theorems(self):
        """29A01, 29A04, 29A05, 29A07 and 29A08: the theorems, and their axioms."""
        self.assertEqual(self.lean("tests/RegionFloat.lean").strip(), "5 theorems here, 20 in the library")

    def test_the_python_results_are_the_lean_results(self):
        rows = []
        for a, b in PAIRS:
            f, g, rng = FORMATS[a], FORMATS[b], random.Random(a + b)
            samples = [rng.getrandbits(f.width) for _ in range(40)]
            self.assertGreater(len(set(samples)), 30)
            for x in [*float_cases.boundary(a), *samples]:
                rows += [f"(castRun .none {f.lean} {g.lean} {x} {k}, {fixed(f, g, x, k)})" for k in range(6)]
            # A choice number that is too large for the result format: a site uses its low bits.
            inst, nan = ("cast", a, b, g.width, 1, 0), f.nan(0, 0, 1)
            for n in (4 + (1 << g.coins), 2 + (3 << g.coins), 1 + (1 << g.coins + 3)):
                value = region_choice.run_one(inst, {(f.width, 0): nan}, n)[g.width, 1]
                self.assertEqual(value, region_choice.run_one(inst, {(f.width, 0): nan}, n % (1 << g.coins))[g.width, 1])
                rows.append(f"(castRun .none {f.lean} {g.lean} {nan} ({n} % 2 ^ FPFormat.coins {g.lean}), {value})")
        for f in FORMATS.values():
            rows += [f"((FPFormat.{f.lean.lstrip('.')}).classBit {x}, {1 << ref.class_bit(f.name, x)})" for x in float_cases.boundary(f.name)]
        parts = [rows[k:k + 200] for k in range(0, len(rows), 200)]
        text = "import GMIR.FPProgram\nopen GMIR\n" + "".join(
            f"example : ([{', '.join(p)}] : List (Nat × Nat)).all (fun x => x.1 == x.2) = true := by decide +kernel\n" for p in parts)
        # 29A01: `boundary_classes` is about the frozen patterns.
        text += "".join(f"example : (FPFormat.boundary {f.lean}).map Prod.fst = {BOUNDARY[f.name]} := by decide +kernel\n"
                        for f in FORMATS.values())
        self.lean(text=text)


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)

        def job(k):
            # Each replay checks the library, so two groups are faster than many. The AMDGPU legalizer replaces the `bf16`
            # conversions, so the snapshots come from before it, as in the historical pair.
            return run_pairs(cls.root / str(k), {n: CASES[n][1:3] for n in list(CASES)[k::2]}, legalized=False)
        first, second = each(job, range(2))
        cls.enterClassContext(slot())
        cls.rows = {**first[0], **second[0]}
        cls.replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in (*first[1], *second[1])}

    def evidence(self, name):
        path, = self.root.glob(f"[01]/out/evidence/*-{name}")
        return path

    def decided(self, want, *names):
        """The function verdict, its scope, its theorem, its axioms and the same verdict from strict replay."""
        for name in names:
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                self.assertEqual(CASES[name][3], want)
                self.assertEqual((row["status"], row["scope"]), (want, "Function"), row)
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]), ("ACCEPTED", want, want))
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                if region_program.model(graphs(name)) is region_float.FPProgram:
                    claim = "GMIR.FPProgram.Refuted Refutation.old Refutation.new" if want == REFUTED else TOP.format("FPProgram")
                else:
                    claim = "¬ GMIR.Program.Refines Refutation.old Refutation.new" if want == REFUTED else TOP.format("Program")
                self.assertEqual(row["function"]["theorem"], claim)

    def refused(self, *names):
        for name in names:
            with self.subTest(name):
                self.assertEqual((self.rows[name]["status"], self.replays[name]["claim"]["status"]), ("UNSUPPORTED",) * 2)
                self.assertFalse(self.replays[name].get("function"))
                self.assertTrue((self.rows[name]["reason"] or "").startswith(CASES[name][3] or ""), self.rows[name]["reason"])

    def of(self, case, want):
        found = [n for n, (ids, _, _, w) in CASES.items() if case in ids and w == want]
        self.assertTrue(found, case)
        return found

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict, and each other pair has none."""
        self.assertEqual(set(self.rows), set(CASES))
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
        doc = json.loads((self.evidence("split") / "refutation.json").read_text())
        self.assertEqual(doc["ends"]["old"], dict(kind="returns", fuel=1, every=True))
        self.assertEqual(doc["ends"]["new"].keys(), {"kind", "coins"})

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

    def steps(self, name):
        doc = json.loads((self.evidence(name) / "composition.json").read_text())
        return [s.get("rule", s["kind"]) for b in doc["blocks"] for s in b["steps"]]

    def test_the_rules(self):
        """Each rule for a conversion has a production case."""
        for name, rules in dict(trip_f16={"extend", "truncate"}, merge={"site", "twin"}, one_f16={"constant"},
                                dead_removed={"old"}, dead_added={"new"}).items():
            with self.subTest(name):
                self.assertLessEqual(rules, set(self.steps(name)))
        self.assertEqual(set().union(*(self.steps(n) for n in ("trip_f16", "merge", "one_f16", "dead_removed", "dead_added"))) & set(
            region_float.RULES), set(region_float.RULES))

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
        """The target has no flush and no NaN rule here: each environment that is not the default one has no verdict.
        Strict replay gives the same answers."""
        with tempfile.TemporaryDirectory() as tmp, slot():
            rows, manifests = run_texts(Path(tmp) / "0", with_attributes(list(float_cases.ENVIRONMENTS)))
        replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in manifests}
        self.assertEqual((set(rows), set(replays)), (set(float_cases.ENVIRONMENTS),) * 2)
        for name, (_, want) in float_cases.ENVIRONMENTS.items():
            with self.subTest(name):
                row, again = rows[name], replays[name]
                status = "UNSUPPORTED" if want else PROVED
                self.assertEqual((row["status"], again["claim"]["status"]), (status, status), row)
                self.assertTrue((row.get("reason") or "").startswith(want or ""), row)
                if want:
                    self.assertFalse(again.get("function"))
                else:
                    self.assertEqual((again["status"], again["function"]["status"]), ("ACCEPTED", PROVED))
                    self.assertEqual((row["function"]["theorem"], row["function"]["axioms"]), (TOP.format("FPProgram"), AXIOMS))


@fx.real_library_check
class Forgery(unittest.TestCase):
    """Strict replay rejects the evidence after each change, also with new digests. Lean itself rejects the changes in `lean`."""

    def forged(self, name, file, *changes, lean=()):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        run_pairs(root / "0", {name: CASES[name][1:3]})
        out = root / "0/out"
        source, = out.glob(f"evidence/*-{name}")

        def attempt(change):
            copy = Path(tempfile.mkdtemp(dir=root)) / "out"
            shutil.copytree(out, copy)
            path = copy / source.relative_to(out)
            if change:
                edit(path, file, change)
            reseal(path)
            try:
                return region_replay.strict(path)["status"]
            except (RegionError, region_replay.proof.Rejected) as exc:
                return f"REJECTED: {exc}"
        results = each(attempt, (None, *changes))
        for change, result in zip((None, *changes), results, strict=True):
            with self.subTest(change.__name__ if change else "unchanged"):
                self.assertRegex(result, "^REJECTED: " if change else "^ACCEPTED$")
                self.assertNotRegex(result, "digest|stale|hash")
                self.assertEqual(bool(re.search(r"\berror: ", result)), change in lean, result)

    @staticmethod
    def step(doc, rule):
        return next(s for b in doc["blocks"] for s in b["steps"] if s.get("rule") == rule)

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
