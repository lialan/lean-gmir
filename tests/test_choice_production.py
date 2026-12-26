"""Nondeterministic values in the function pipeline (C01): `gmir diff`, evidence and strict replay.

`Production` runs the pairs of choice_cases.py (2 bits) and choice_flows.py (32 bits). A method
`test_cNN` has the acceptance case CNN, and `OPEN` lists each correct pair without a verdict.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

import choice_cases
import choice_flows
import legal_mir
import region_fixtures as fx
import region_replay
from region_core import proofplan
from region_core.canon import RegionError, digest
from slots import each, slot
from test_flags import AXIOMS, environment, gmir, replay
from test_region_replay import edit, reseal
from test_preisel import preisel

PROVED, REFUTED = "PROVED", "REFUTED"
LLC = fx.LLC
SHARDS = 6
# Correct pairs without a verdict. In c05 the target has fewer blocks. In c06 a freeze leaves a loop, and a
# relation cannot say that the register before the loop is defined.
OPEN = {"c05_other", "c05_taken", "c06_hoisted", "c06_use_hoisted"}
# The pin has no rule for these forms, so the pipeline refuses them and the model test alone examines the pairs.
REFUSED = {**dict.fromkeys(("c15_operand_mixed", "c15_operand_mixed_back"), "implicit-def-undef-operand: "),
           **dict.fromkeys(("c15_undef_phi", "c15_undef_phi_back", "c15_undef_phi_value"), "implicit-def-copy: ")}


def run_pairs(here, cases, **form):
    """`gmir diff` and strict replay of the pairs: the report rows and the replayed manifests. `form` is for `fx.module`."""
    return run_texts(here, [fx.module({n: legal_mir.wide(c[side]) for n, c in cases.items()}, **form) for side in (0, 1)])


def run_texts(here, texts):
    """The same for the two texts of a module."""
    # Each process checks the library first, so few processes with several threads are the fastest.
    env = environment({"GMIR_COMPOSERS": "4", "LEAN_NUM_THREADS": "4"})
    here.mkdir()
    for which, text in zip(("before", "after"), texts, strict=True):
        (here / (which + ".mir")).write_text(text)
    run = gmir("diff", here / "before.mir", here / "after.mir", "--forward", "--output", here / "out", env=env)
    if run.returncode:
        raise AssertionError(run.stdout + run.stderr)
    code, answer, err = replay(here / "out")
    if code:
        raise AssertionError(err)
    if answer.get("status") != "ACCEPTED":
        raise AssertionError(f"strict replay has the status {answer.get('status')!r}")
    return json.loads((here / "out/report.json").read_text())["functions"], answer["manifests"]


class ExtractPlan(unittest.TestCase):
    def test_masked_choices(self):
        # Two independent ANYEXTs supply the upper halves of the target lanes.
        name = "test_zext_trunc_v2s32_to_v2s16_to_v2s64"
        captures = preisel.unpack(preisel.HERE / "captures.json.xz")
        record, = (r for r in captures["records"] if r["stage"] == "legalizer" and
                   r["path"].endswith("artifact-combiner-zext.mir"))
        old, new = [preisel.split(record[side]["text"])[name] for side in preisel.SIDES]
        lost = new.replace("G_CONSTANT i64 65535", "G_CONSTANT i64 65534")
        self.assertNotEqual(lost, new)
        for target, expected in ((new, PROVED), (lost, REFUTED)):
            with self.subTest(expected), tempfile.TemporaryDirectory() as tmp:
                rows, (answer,) = run_texts(Path(tmp) / "masked", [old, target])
                self.assertEqual((rows[name]["scope"], rows[name]["status"]), ("Function", expected))
                self.assertEqual((answer["status"], answer["claim"]["status"]), ("ACCEPTED", expected))

    def test_observed_high_bits(self):
        header = ["%x:_(i32) = COPY $vgpr0", "%lo:_(i31) = G_EXTRACT %x(i32), 0"]
        choose = "%a:_(i32) = G_ANYEXT %lo(i31)"
        output = "$vgpr0 = COPY %a(i32)"
        source = [*header, choose, output]
        cases = {}
        for op in ("G_ZEXT", "G_SEXT"):
            cases[op.lower()] = source, [*header, choose.replace("G_ANYEXT", op), output], PROVED
        cases["identity"] = source, [header[0], "$vgpr0 = COPY %x(i32)"], PROVED
        cases["shift"] = [s.replace(", 0", ", 1") for s in source], [
            header[0], "%k:_(i32) = G_CONSTANT i32 1", "%a:_(i32) = G_LSHR %x, %k(i32)", output], PROVED
        for name, mask, result in [("mask", 2147483647, PROVED), ("bad_low", 2147483646, REFUTED)]:
            cases[name] = source, [header[0], f"%m:_(i32) = G_CONSTANT i32 {mask}",
                                   "%a:_(i32) = G_AND %x, %m", output], result
        other = "$vgpr1 = COPY %b(i32)"
        different = [*header, "%a:_(i32) = G_ZEXT %lo(i31)", "%m:_(i32) = G_CONSTANT i32 -2147483648",
                     "%b:_(i32) = G_OR %a, %m", output, other]
        cases["shared"] = [*source, other.replace("%b", "%a")], different, REFUTED
        cases["independent"] = [*header, choose, choose.replace("%a", "%b"), output, other], different, PROVED
        with tempfile.TemporaryDirectory() as tmp:
            rows, _ = run_pairs(Path(tmp) / "extract", cases)
            for name, (_, _, expected) in cases.items():
                with self.subTest(name=name):
                    self.assertEqual(rows[name]["status"], expected, rows[name]["function"])


class Ledger(unittest.TestCase):
    def test_the_document_has_each_pair(self):
        """The table of Package C in choices.md names each pair once, in the column of its verdict."""
        want = {}
        for module in (choice_cases, choice_flows):
            for name, (_, _, result, *_) in module.build().items():
                if re.match(r"c[0-9]{2}_", name):
                    ambiguous = module is choice_cases and name in choice_cases.AMBIGUOUS
                    none = name in OPEN or name in REFUSED or ambiguous or result == choice_flows.OPEN
                    want[name] = name[:3].upper(), 2 if none else 0 if result in (True, PROVED) else 1
        text = (Path(__file__).resolve().parents[1] / "docs/phase26/choices.md").read_text()
        rows = re.findall(r"^\| (C[0-9]{2}) \| (.*) \| (.*) \| (.*) \|$", text, re.M)
        self.assertEqual([r[0] for r in rows], [f"C{k:02d}" for k in range(1, 20)])
        found = [(n, (case, k)) for case, *columns in rows for k, cell in enumerate(columns) for n in re.findall("`(.*?)`", cell)]
        self.assertEqual(len(found), len(want))
        self.assertEqual(dict(found), want)


@fx.real_library_check
class Production(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        cls.cases = choice_cases.production({**choice_cases.build(), **choice_flows.build()})
        assert len(cls.cases) == len(choice_cases.build()) + len(choice_flows.build())
        names = list(cls.cases)

        def shard(k):
            return run_pairs(cls.root / str(k), {n: cls.cases[n] for n in names[k::SHARDS]})
        parts = each(shard, range(SHARDS))
        cls.enterClassContext(slot())  # The tests of this class are one more job.
        cls.rows = {n: r for rows, _ in parts for n, r in rows.items()}
        cls.replays = {x["evidence"].split("/")[-1].split("-", 1)[1]: x for _, found in parts for x in found}

    def decided(self, want, *names):
        """The function verdict, its scope, its axioms and the same verdict from strict replay."""
        for name in names:
            with self.subTest(name):
                row, again = self.rows[name], self.replays[name]
                self.assertEqual((row["status"], row["scope"]), (want, "Function"), row)
                self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                 ("ACCEPTED", want, want))
                self.assertEqual(row["function"]["axioms"], AXIOMS)
                claim = "GMIR.ChoiceProgram.RefinesOn {0}.old {0}.new (GMIR.EntryContract.Holds {0}.inputs)".format("Composition" if want == PROVED else "Refutation")
                self.assertEqual(row["function"]["theorem"], claim if want == PROVED else "¬ " + claim)

    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    def test_no_wrong_verdict(self):
        """Each pair has its expected verdict or none. Only the listed pairs have none."""
        self.assertEqual(set(self.rows), set(self.cases))
        for name, (_, _, expected) in self.cases.items():
            with self.subTest(name):
                want = {True: PROVED, False: REFUTED}.get(expected, expected)
                status = self.rows[name]["status"]
                self.assertEqual(self.replays[name]["claim"]["status"], status)
                if status == "NO_GMIR_CHANGE":
                    self.assertEqual(want, PROVED)
                elif name in REFUSED:
                    self.assertEqual(status, "UNSUPPORTED")
                    self.assertTrue(self.rows[name]["function"]["reason"].startswith(REFUSED[name]), self.rows[name]["function"])
                    self.assertFalse(self.replays[name].get("function"))
                elif name in OPEN or name in choice_cases.AMBIGUOUS or want == choice_flows.OPEN:
                    self.assertEqual(status, "UNSUPPORTED")
                    self.assertFalse(self.replays[name].get("function"))
                else:
                    self.decided(want, name)

    def test_c01(self):
        self.decided(PROVED, "c01_defined", "c01_defined_back", "c01_constant", "c01_constant_back")

    def test_c02(self):
        self.decided(REFUTED, "c02_no_poison")
        self.decided(PROVED, "c02_frozen_poison", "c02_copy_to_freeze", "c02_poison_to_choice")

    def test_c03(self):
        self.decided(PROVED, "c03_shared", "c03_shared_back", "c03_correlated", "c03_correlated_back")

    def test_c04(self):
        """Zero is one of the results of two choices. Two choices are not one of the results of zero."""
        self.decided(REFUTED, "c04_independent", "c04_two_choices")
        self.decided(PROVED, "c04_independent_back", "c04_two_choices_back", "c04_one_choice")

    def test_c05(self):
        self.decided(PROVED, "c05_branches", "c05_branches_back", "c05_changed")
        self.decided(REFUTED, "c05_split")

    def test_c06(self):
        self.decided(PROVED, "c06_each_iteration", "c06_before_the_loop", "c06_each_undefined")
        self.decided(REFUTED, "c06_sunk", "c06_use_sunk")

    def test_c07(self):
        self.decided(PROVED, "c07_low_bits", "c07_sext")

    def test_c08(self):
        self.decided(PROVED, "c08_truncated", "c08_truncated_back", "c08_round_trip", "c08_round_trip_back")

    def test_c09(self):
        self.decided(PROVED, "c09_zext", "c09_zext_wide")

    def test_c10(self):
        self.decided(REFUTED, "c10_zext_to_anyext", "c10_high_bits")

    def test_c11(self):
        """The result of the extension has another value, and only its low bits are read."""
        self.decided(PROVED, "c11_masked", "c11_masked_back", "c11_masked_wide", "c11_masked_back_wide")

    def test_c12(self):
        self.decided(REFUTED, "c12_uses", "c12_two_extensions")
        self.decided(PROVED, "c12_uses_back")

    def test_c13(self):
        self.decided(REFUTED, "c13_not_zero", "c13_not_zero_wide", "c13_sign_extension_back")
        self.decided(PROVED, "c13_undefined", "c13_narrow", "c13_narrow_wide", "c13_sign_extension")

    def test_c14(self):
        self.decided(REFUTED, "c14_not_poison", "c14_flag_added", "c14_divisor")
        self.decided(PROVED, "c14_from_poison", "c14_freeze", "c14_flag_dropped", "c14_divisor_back")

    def test_c15(self):
        """Copy, duplicate, merge and delete a definition."""
        self.decided(PROVED, "c15_merge", "c15_merge_wide", "c15_operand_shared", "c15_operand_copy", "c15_use_frozen",
                     "c15_use_frozen_back", "c15_use_one_instruction", "c15_use_twice_back", "c15_each_use")
        self.decided(REFUTED, "c15_split", "c15_operand_apart", "c15_use_twice")

    def test_c16(self):
        """Each output alone has the same values on both sides. The pair of outputs does not."""
        self.decided(REFUTED, "c16_joint")
        self.decided(PROVED, "c16_defined")

    def documents(self, name):
        return [json.loads((self.evidence(name) / (part + ".json")).read_text())
                for part in ("proof-plan", "composition", "instances")]

    def test_the_proof_plan_names_the_premises_of_the_theorem(self):
        """The root rests on the certificates that the composition uses, and never on a refuted statement."""
        planned = 0
        for name in (n for n, r in self.rows.items() if r["status"] == PROVED):
            with self.subTest(name):
                plan, composition, records = self.documents(name)
                nodes = {x["id"]: x for x in plan["nodes"]}
                root, = (x for x in plan["nodes"] if x["kind"] == "root")
                reached, todo = set(), [root["id"]]
                while todo:
                    if (at := todo.pop()) not in reached:
                        reached.add(at)
                        todo += nodes[at]["dependencies"]
                self.assertEqual({nodes[k]["status"] for k in reached}, {"checked"})
                premises = {nodes[k]["statementKey"] for k in reached if nodes[k]["kind"] in ("local", "planned")}
                steps = [s for b in composition["blocks"] for s in b["steps"]]
                used = {s["certificate"].removesuffix(".gmir") for s in steps if s["kind"] == "planned"}
                status = {x["statementKey"]: x["status"] for x in records["instances"]}
                self.assertEqual(premises, used or set(status))
                if used:
                    planned += 1
                    self.assertTrue(all(x["status"] == "unresolved" for x in plan["nodes"] if x["kind"] == "apply"))
                for x in plan["nodes"]:
                    if x["kind"] == "local":
                        self.assertEqual(x["status"], "checked" if status[x["statementKey"]] == PROVED else "unresolved")
        self.assertGreater(planned, 20)

    def test_c16_the_refuted_region_is_no_premise(self):
        plan, composition, records = self.documents("c16_defined")
        self.assertIn(REFUTED, [x["status"] for x in records["instances"]])
        node, = (x for x in plan["nodes"] if x["kind"] == "composition")
        self.assertEqual((node["coveredIds"], node["status"]), (digest(composition), "checked"))

    def steps(self, name):
        doc = json.loads((self.evidence(name) / "composition.json").read_text())
        return [[s["kind"] for s in b["steps"]] for b in doc["blocks"]]

    def test_c17(self):
        """The choice is in the first block. The changed regions are in two other blocks and read it."""
        self.decided(PROVED, "c17_multi_block", "c17_changed")
        kinds = self.steps("c17_changed")
        self.assertEqual(["planned" in k for k in kinds], [True, True, True, False])
        kinds = self.steps("c17_multi_block")
        self.assertEqual(len(kinds), 4)
        self.assertEqual([("site" in k, "region" in k) for k in kinds], [(True, False), (False, True), (False, True), (False, False)])

    def test_c18(self):
        """One choice, two changed regions that read it, and an observation of each region."""
        self.decided(PROVED, "c18_multi_region", "c18_multi_region_back", "c18_extended", "c18_changed", "c18_changed_joint")
        (kinds,) = self.steps("c18_changed")
        self.assertGreaterEqual(kinds.count("planned"), 2)
        for name in ("c18_multi_region", "c18_extended"):
            (kinds,) = self.steps(name)
            self.assertEqual((kinds.count("site"), kinds.count("region")), (1, 2))
            self.assertLess(kinds.index("site"), kinds.index("region"))

    def test_c19(self):
        """The evidence has one target execution, and a bound for every source execution."""
        self.decided(REFUTED, "c19_frozen_input", "c04_independent", "c15_split")
        doc = json.loads((self.evidence("c15_split") / "refutation.json").read_text())
        self.assertEqual(doc["ends"]["old"], dict(kind="returns", fuel=1, every=True))
        self.assertEqual(doc["ends"]["new"].keys(), {"kind", "coins"})

    def test_d03(self):
        """The sum and the carry of one instruction read one choice, and they stay together."""
        self.decided(PROVED, "d03_shared", "d03_shared_back", "d03_other_carry_back", "d03_extended", "d03_undef_sum",
                     "d03_implicit_sum", "d03_choice", "d03_choice_compared", "d03_choice_extended",
                     "d03_choice_mixed", "d03_choice_merged", "d03_choice_joined")
        self.decided(REFUTED, "d03_other_carry", "d03_extended_back", "d03_undef_sum_back", "d03_choice_wrong")

    def test_d07(self):
        """An undefined divisor can be zero."""
        self.decided(REFUTED, "d07_undef_divisor")
        self.decided(PROVED, "d07_undef_divisor_back")

    def test_ambiguous_programs_have_a_reason(self):
        for name in choice_cases.AMBIGUOUS:
            with self.subTest(name):
                self.assertRegex(self.rows[name]["function"]["reason"], "^(ambiguous-undefined-value|implicit-def-copy): ")


@fx.real_library_check
class Forgery(unittest.TestCase):
    """Changed evidence of one refutation and one composition. Each test makes its own pair, so they are independent."""

    def forged(self, name, file, *changes, lean=()):
        """Strict replay rejects the evidence after each change, also with new digests. Each replay has its own copy.

        Lean itself must reject the changes in `lean`: no comparison of digests or formats comes before it.
        """
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        run_pairs(root / "0", {name: choice_cases.production({**choice_cases.build(), **choice_flows.build()})[name]})
        out = root / "0/out"
        source, = out.glob(f"evidence/*-{name}")

        def attempt(change):
            copy = Path(tempfile.mkdtemp(dir=root)) / "out"
            shutil.copytree(out, copy)
            path = copy / source.relative_to(out)
            if change:
                edit(path, file, (lambda doc: change(doc, path)) if file == "proof-plan.json" else change)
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

    def test_forged_refutation(self):
        def no_fuel(doc):
            doc["ends"]["old"]["fuel"] = 0

        def one_source_execution(doc):
            doc["ends"]["old"]["every"] = False

        def deterministic_evidence(doc):
            doc["ends"] = {s: dict(kind="returns", fuel=10) for s in ("old", "new")}

        def allowed_execution(doc):
            # Equal choices give a pair that the source permits.
            doc["ends"]["new"]["coins"] = [[0] * len(row) for row in doc["ends"]["new"]["coins"]]

        def other_end(doc):
            doc["ends"]["new"]["kind"] = "undefined"
        self.forged("c15_split", "refutation.json", no_fuel, one_source_execution, deterministic_evidence, allowed_execution,
                    other_end, lean=(allowed_execution, other_end))

    def test_forged_composition(self):
        def as_region(doc):
            step = next(s for b in doc["blocks"] for s in b["steps"] if s["kind"] == "site")
            step["kind"] = "same"

        def one_side(doc):
            step = next(s for b in doc["blocks"] for s in b["steps"] if s["kind"] == "site")
            step.update(kind="oldOnly", new=0)

        def split(doc):
            """Each side alone: the result must not stay related."""
            steps = next(b["steps"] for b in doc["blocks"] if any(s["kind"] == "site" for s in b["steps"]))
            k = next(k for k, s in enumerate(steps) if s["kind"] == "site")
            to = steps[k]["to"]
            steps[k:k + 1] = [dict(kind="oldOnly", old=1, new=0, to=to), dict(kind="newOnly", old=0, new=1, to=to)]
        self.forged("c18_multi_region", "composition.json", as_region, one_side, split, lean=(split,))

    def test_forged_plan(self):
        """A changed plan is another statement, so its certificate does not fit."""
        def planned(doc):
            return next(s for b in doc["blocks"] for s in b["steps"] if s["kind"] == "planned")

        def other_value(doc):
            planned(doc)["plans"] = [p and dict(p, expr=["lit", 32, "0"]) for p in planned(doc)["plans"]]

        def no_claim(doc):
            planned(doc)["outs"] = []

        def other_mask(doc):
            planned(doc)["outs"][0][0] ^= 1

        def no_coin(doc):
            step = planned(doc)
            step["coins"] = [0] * len(step["coins"])

        def other_certificate(doc):
            planned(doc)["certificate"] = "0" * 64 + ".gmir"
        self.forged("c04_one_choice", "composition.json", other_value, no_claim, other_mask, no_coin, other_certificate,
                    lean=(other_value, no_claim, other_mask, no_coin))

    def test_forged_proof_plan(self):
        """The plan may not rest on the refuted statement of the region, or leave out the certificate of the step."""
        def region_premises(doc, path):
            """The plan of a composition that uses the certificates of the regions."""
            files = [json.loads((path / (n + ".json")).read_text()) for n in (
                "alignment", "contract", "coverage", "regions", "relations", "instances")]
            files[3], files[5] = files[3]["regions"], files[5]["instances"]
            doc.update(proofplan.build(*files, theorem=doc["theorem"]))

        def refuted_is_checked(doc, path):
            next(x for x in doc["nodes"] if x["kind"] == "local").update(status="checked")

        def no_step(doc, path):
            doc["nodes"] = [x for x in doc["nodes"] if x["kind"] != "planned"]
        self.forged("c16_defined", "proof-plan.json", region_premises, refuted_is_checked, no_step)


class Verifier(unittest.TestCase):
    @unittest.skipUnless(LLC, "no llc: set LLC or PATH")
    def test_the_snapshots_are_valid_mir(self):
        """The machine verifier accepts both sides of each pair of choice_flows.py.

        The model pin checks the liveness of physical registers by default. An older llc needs the explicit property.
        """
        cases = choice_cases.production(choice_flows.build())
        original = choice_cases.build()
        for name, pair in choice_cases.production(original).items():
            if pair != original[name]:
                cases[name] = tuple(legal_mir.wide(side) for side in pair[:2])
        with tempfile.TemporaryDirectory() as tmp:
            def verify(text):
                path = Path(tmp) / "input.mir"
                path.write_text(text)
                return subprocess.run([LLC, "-run-pass=none", "-verify-machineinstrs", "-o", os.devnull, path],
                                      capture_output=True, text=True)
            for side in (0, 1):
                text = fx.module({n: c[side] for n, c in cases.items()})
                self.assertEqual(text.count("tracksRegLiveness: true"), len(cases))
                run = verify(text)
                self.assertEqual(run.returncode, 0, run.stderr[:3000])
            # Without the live-in registers the verifier must reject the function.
            run = verify(text.replace("liveins: $vgpr0, $vgpr1\n", ""))
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("undefined physical register", run.stderr)


if __name__ == "__main__":
    unittest.main()
