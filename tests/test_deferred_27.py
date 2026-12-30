"""Regression tests for the deferred review findings of Phase 2.7 (docs/phase27/acceptance.md has the list).

A finding with a table of cases has its test there: F27-042 test_vector_ops.py, F27-045 vector_cases.py, vector_ops_cases.py, fact_cases.py
and join_cases.py, F27-090 vector_flow_cases.py, F27-102 to 105 test_shared_choices.py and test_integer_flows.py.
"""
import copy
import dataclasses
import json
from pathlib import Path
import sys
import tempfile
import unittest

from test_worker import explicit
import batch_results
import fact_cases
import families
import family
import indexed
import legal_mir
import mir
import mixed_cases
import native_report
import region_asserts
import region_choice
import region_context
import region_fixtures as fx
import region_invariants
import region_program
import region_replay
import regions
import test_flags
from flag_cases import OPEN, PROVED, REFUTED
from region_core import evidence
from region_core.canon import RegionError
from region_graph import Invalid, Unsupported
from test_region_choice import graph
from test_region_report import environment
from test_regions import gmir


class Families(unittest.TestCase):
    def test_a_directory_that_is_a_link(self):
        """F27-001: the directory of the families, or its __init__.py, comes from another place."""
        with tempfile.TemporaryDirectory() as tmp:
            top = Path(tmp).resolve()
            (top / "good/families").mkdir(parents=True)
            (top / "good/families/__init__.py").write_text("")
            self.assertEqual(families.home(top / "good"), top / "good/families")
            (top / "all").mkdir()
            (top / "all/families").symlink_to(top / "good/families")
            (top / "one/families").mkdir(parents=True)
            (top / "one/families/__init__.py").symlink_to(top / "good/families/__init__.py")
            for name in ("all", "one"):
                with self.subTest(name), self.assertRaisesRegex(family.Invalid, "outside the repository"):
                    families.home(top / name)

    def test_an_incomplete_declaration(self):
        """F27-002: an empty text, and a choice without a site that is not IMPLICIT_DEF."""
        module = sys.modules["families.logic"]
        good = module.FAMILY
        family.check(good, "logic")
        op = next(x for x in good.operations if x.lean)
        rest = tuple(x for x in good.operations if x is not op)
        with self.assertRaisesRegex(family.Invalid, "lean is missing"):
            family.check(good._replace(operations=(*rest, op._replace(lean=()))) if hasattr(good, "_replace") else
                         dataclasses.replace(good, operations=(*rest, dataclasses.replace(op, lean=()))), "logic")
        choices = sys.modules["families.choices"].FAMILY
        family.check(choices, "choices")
        wrong = tuple(dataclasses.replace(x, site=None) if x.name == "G_FREEZE" else x for x in choices.choices)
        self.assertNotEqual(wrong, choices.choices)
        with self.assertRaisesRegex(family.Invalid, "site is missing"):
            family.check(dataclasses.replace(choices, choices=wrong), "choices")

    def test_a_result_number_is_written(self):
        """F27-003: `G_UADDO#` in a plan is not the result 0."""
        def plan(key):
            return region_choice.lean_plan(["op", key, 32, [["in", 1, 32], ["in", 2, 32]]], 32)
        self.assertIn("uadd", plan("G_UADDO#0"))
        for key in ("G_UADDO#", "G_UADDO#2", "G_UADDO#01", "G_UADDO"):
            with self.subTest(key), self.assertRaises((RegionError, Unsupported)):
                plan(key)

    def test_one_table_of_fixed_point_names(self):
        """F27-078: the reader of statements and the family read the same names and the same rule for an exact form."""
        names = {o.name for o in sys.modules["families.fixedpoint"].FAMILY.operations}
        self.assertEqual(mir.DIVFIX | mir.MULFIX, names)
        self.assertFalse(mir.DIVFIX & mir.MULFIX)
        head = "inputs %x:_(i8), %y:_(i8)\n%r:_(i8) = {}\nret %r\n=>\n%r:_(i8) = {}\nret %r\n"
        mir.read_rewrite(head.format(*["G_SMULFIXSAT %x, %y, 0"] * 2))
        for scale, error in (("1", mir.Unsupported), ("00", mir.Invalid), ("-1", mir.Invalid)):
            with self.subTest(scale), self.assertRaises(error):
                mir.read_rewrite(head.format(*[f"G_SMULFIXSAT %x, %y, {scale}"] * 2))


class Graphs(unittest.TestCase):
    def test_the_bank_of_an_extension_assertion(self):
        """F27-063: MachineVerifier rejects an assertion that changes the bank or the class. LLVM decides each row that it has."""
        rows = (("_", "_", True), ("sgpr", "sgpr", True), ("vgpr", "vgpr", True), ("_", "vgpr", True), ("vgpr", "vgpr_32", True),
                ("sgpr", "vgpr", False), ("vgpr", "_", False), ("vgpr_32", "vgpr", False), ("vgpr_32", "vgpr_32", True), ("sgpr", "vgpr_32", False))
        for to, source, legal in rows:
            self.assertIs(region_asserts.keeps_bank(to, source), legal, (to, source))
            for op in region_asserts.EXTENSIONS:
                lines = [f"%0:{source}(i32) = COPY $vgpr0" if source[0] in "v_" else f"%0:{source}(i32) = COPY $sgpr0",
                         f"%1:{to}(i32) = {op} %0, 8", "$vgpr0 = COPY %1(i32)", "S_ENDPGM 0, implicit $vgpr0"]
                with self.subTest(to=to, source=source, op=op):
                    if legal:
                        graph(lines)
                    else:
                        with self.assertRaisesRegex(Invalid, "cannot change the register bank or class"):
                            graph(lines)
                    if fx.LLC:
                        said = legal_mir.errors(fx.LLC, fx.module({"f": lines}))
                        self.assertEqual(said is None, legal, said)
        self.assertIsNone(region_asserts.keeps_bank("vgpr", "unknown_class"))

    def test_a_choice_of_a_floating_point_register(self):
        """F26-063: a choice gives the bits of the register. Arithmetic on it needs the family of floating-point operations."""
        ends = ["%2:_(i32) = G_BITCAST %1(f32)", "$vgpr0 = COPY %2(i32)", "S_ENDPGM 0, implicit $vgpr0"]
        for lines in (["%1:_(f32) = G_IMPLICIT_DEF"], ["%0:_(f32) = COPY $vgpr0", "%1:_(f32) = G_FREEZE %0"]):
            region_choice.ChoiceProgram(graph([*lines, *ends])).require_supported()
        for code in ("G_CTPOP %0(f32)", "G_ADD %0, %0"):
            with self.subTest(code):
                doc = graph(["%0:_(f32) = COPY $vgpr0", f"%1:_(f32) = {code}", *ends])
                self.assertIn("unmodeled-type", str([i["effects"] for i in doc["instrs"]]))

    def test_a_definition_with_a_flag_stays(self):
        """F27-053: a vector that reads `nuw IMPLICIT_DEF` does not remove the definition, and the reader refuses it."""
        lines = ["%0:_(i32) = {}IMPLICIT_DEF", "%1:_(<2 x i32>) = G_BUILD_VECTOR %0(i32), %0(i32)",
                 "$vgpr0_vgpr1 = COPY %1(<2 x i32>)", "S_ENDPGM 0, implicit $vgpr0_vgpr1"]
        region_choice.ChoiceProgram(graph([lines[0].format(""), *lines[1:]])).require_supported()
        with self.assertRaises((Invalid, Unsupported, region_program.Unsupported)):
            region_choice.ChoiceProgram(graph([lines[0].format("nuw "), *lines[1:]])).require_supported()

    def test_the_operand_types_of_a_field(self):
        """F27-079 and F27-083: vector ranges have no agreed meaning, and two ranges of different types are illegal."""
        def field(op, offset, size):
            rows = ["%0:_(i32) = COPY $vgpr0", "%1:_(<2 x i16>) = COPY $vgpr1", "%2:_(<2 x i16>) = COPY $vgpr2", "%3:_(i32) = COPY $vgpr3"]
            place = {"v": "%1(<2 x i16>)", "w": "%2", "s": "%3(i32)", "t": "%3"}
            return graph([*rows, f"%4:_(i32) = {op} %0, {place[offset]}, {place[size]}", "$vgpr0 = COPY %4(i32)", "S_ENDPGM 0, implicit $vgpr0"])
        for op in ("G_UBFX", "G_SBFX"):
            with self.subTest(op):
                graph_ = field(op, "s", "t")
                self.assertTrue(graph_["instrs"])
                self.refused(lambda: field(op, "v", "w"), Unsupported)
                for pair in ("vt", "sw"):
                    self.refused(lambda: field(op, *pair), Invalid)

    def refused(self, call, error):
        """The reader raises the error, or the graph keeps it as an effect without a model."""
        try:
            doc = call()
        except error as exc:
            return str(exc)
        effects = [str(i["effects"]) for i in doc["instrs"] if i["effects"]]
        self.assertTrue(effects)
        self.assertIs(error, Unsupported, effects)
        return " ".join(effects)

    def test_a_poison_lane_next_to_a_defined_one(self):
        """F27-045 and AMB.BITCAST_PARTIAL_POISON: no refutation depends on how far a poison lane spreads in a wider lane.

        The new side is the output of the AMDGPU Legalizer for `shufflevector_v2s16_0_1` of legalize-shuffle-vector.mir. Production and
        strict replay use the same renderer.
        """
        head, ends = ["%0:_(<2 x i16>) = COPY $vgpr0"], ["$vgpr0 = COPY %9(<2 x i16>)", "S_ENDPGM 0, implicit $vgpr0"]
        wide = ["%1:_(i32) = G_BITCAST %0(<2 x i16>)", "%2:_(i32) = G_CONSTANT i32 16", "%3:_(i16) = G_TRUNC %1(i32)",
                "%4:_(i32) = G_LSHR %1, %2(i32)", "%5:_(i16) = G_TRUNC %4(i32)"]
        low, high = "$vgpr0[0:2xi16]", "$vgpr0[1:2xi16]"
        old = graph([*head, "%9:_(<2 x i16>) = G_SHUFFLE_VECTOR %0(<2 x i16>), %0, shufflemask(0, 1)", *ends])
        returns = {s: dict(kind="returns", fuel=100) for s in ("old", "new")}
        asked = dict(entry=dict(inputs=[dict(location=x, type="i16") for x in (low, high)]),
                     conclusion="behavioral_refinement", admissible={"and": [dict(defined=0), dict(defined=1)]})
        for order in ("%3(i16), %5(i16)", "%5(i16), %3(i16)"):
            graphs = dict(old=old, new=graph([*head, *wide, f"%9:_(<2 x i16>) = G_BUILD_VECTOR {order}", *ends]))
            from region_partial import require_whole_lanes
            def good(given):
                entry = {(16, region_program.location(n)): v for n, v in given.items()}
                try:
                    with explicit(given):
                        require_whole_lanes(region_program.programs(graphs)["new"], graphs["new"], entry)
                except LookupError:
                    return False
                return True
            for given in ({low: 0}, {high: 0}):
                with self.subTest(order, given=given):
                    self.assertFalse(good(given))
                    with explicit(given), self.assertRaisesRegex(region_program.Unsupported, "^bitcast-poison: "):
                        region_program.render_refutation(graphs, given, returns, asked)
            for given in ({}, {low: 1, high: 0}):
                self.assertTrue(good(given))
                with explicit(given):
                    region_program.render_refutation(graphs, given, returns, asked)

    def test_an_operation_that_depends_on_the_revision(self):
        """F27-044: an undefined mask element is poison at the pin. Older revisions gave an undefined value."""
        lines = ["%0:_(<2 x i32>) = COPY $vgpr0_vgpr1", "%1:_(<2 x i32>) = G_SHUFFLE_VECTOR %0(<2 x i32>), %0, shufflemask(1, undef)",
                 "$vgpr0_vgpr1 = COPY %1(<2 x i32>)", "S_ENDPGM 0, implicit $vgpr0_vgpr1"]
        text = fx.module({"f": lines})
        for revision in (None, region_replay.HEADER["llvm"]):
            region_replay.project(text, "f", "old", revision=revision)
        with self.assertRaisesRegex(Unsupported, "opcode-not-revision-stable: G_SHUFFLE_VECTOR"):
            region_replay.project(text, "f", "old", revision="0" * 40)


class Search(unittest.TestCase):
    @staticmethod
    def values(lines):
        """The program of the lines, and the ranges of its registers."""
        program = region_program.program(graph(lines))
        return program, region_invariants.Values(program.blocks, lambda b: [])

    def test_a_long_chain_of_definitions(self):
        """F27-062: the range of the last of 20,000 instructions, without a RecursionError."""
        n = 20000
        lines = ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = G_CONSTANT i32 15", "%2:_(i32) = G_AND %0, %1",
                 *(f"%{k}:_(i32) = G_AND %{k - 1}, %1" for k in range(3, n)), f"$vgpr0 = COPY %{n - 1}(i32)", "S_ENDPGM 0, implicit $vgpr0"]
        program, found = self.values(lines)
        last = program.blocks[0][0][-2]
        self.assertEqual(found.value(("in", last[1], 32), ()).high, 15)
        self.assertEqual(found.value(("in", last[1], 32), ((10 ** 9, True),)).high, 15)

    def test_a_contradiction_is_small(self):
        """F27-067: one condition for each end of the interval, and not each comparison of the register."""
        head = ["bb.0:", "%0:_(i32) = COPY $vgpr0"]
        limits = [(f"%{2 * k + 1}:_(i32) = G_CONSTANT i32 {100 + k}", f"%{2 * k + 2}:_(i1) = G_ICMP intpred(ult), %0(i32), %{2 * k + 1}") for k in range(12)]
        lines = [*head, *(x for pair in limits for x in pair), "%25:_(i32) = G_CONSTANT i32 200", "%26:_(i1) = G_ICMP intpred(ugt), %0(i32), %25",
                 "$vgpr0 = COPY %0(i32)", "S_ENDPGM 0, implicit $vgpr0"]
        program, found = self.values(lines)
        conditions = [i[1] for i in program.blocks[0][0] if i[0] == 1]
        self.assertEqual(len(conditions), 13)
        self.assertEqual(found.contradiction([(c, True) for c in conditions[:-1]]), [])
        both = found.contradiction([(c, True) for c in conditions])
        self.assertEqual(len(both), 2)
        self.assertIn((conditions[-1], True), both)

    def test_an_assertion_about_a_constant(self):
        """F27-061: a contextual statement writes the value of a constant register, also as the operand of an assertion."""
        text = "inputs %x:_(i8)\n%a:_(i8) = G_ASSERT_ZEXT {}, 4\n%r:_(i8) = G_AND %a, %x\nret %r\n=>\n%r:_(i8) = G_AND %x, i8 7\nret %r\n"
        for operand in ("%x", "i8 7"):
            with self.subTest(operand):
                mir.read_rewrite(text.format(operand))

    def test_the_poison_cases_of_a_condition_count(self):
        """F27-041: a condition over 16 inputs has two values and 2^15 poison cases. It gets no proof text."""
        def dag(count):
            nodes = [("G_ADD", 32, [["in", 0], ["in", 1]])]
            nodes += [("G_ADD", 32, [["node", k], ["in", k + 2]]) for k in range(count - 2)]
            return nodes
        # The count of the ends follows the text that `inputs_of` writes.
        rows = (("v0 + v1", 32, (0,), None),)
        spent = {}
        for n in (2, 4, 8, 16):
            doc = dict(inputs=[32] * n, nodes=dag(n), outputs=[(["in", k], ["in", k]) for k in range(n)], guard=["true"])
            row = (("(" + " + ".join(f"v{k}" for k in range(n)) + ")", *rows[0][1:]),)
            spent[n] = indexed.leaves(doc, range(n), row, 1 << 20)
        self.assertLess(spent[2], 20)
        self.assertGreater(spent[16], 1 << 15)
        self.assertIsNone(indexed.leaves(doc, range(16), row, indexed.MAX_LEAVES))


@fx.real_library_check
class Contexts(unittest.TestCase):
    """F27-032, 034 and 035: the pair `extend_ult_128` of fact_cases.py has one region with a contextual statement."""
    NAMES = ("extend_ult_128", "relation_two_facts") if "relation_two_facts" in fact_cases.build() else ("extend_ult_128",)

    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(test_flags.slot())
        cls.root = Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
        cases = fact_cases.build()
        cls.texts = [legal_mir.module({n: cases[n][k] for n in cls.NAMES}) for k in (0, 1)]
        for name, text in zip(("before", "after"), cls.texts, strict=True):
            (cls.root / f"{name}.mir").write_text(text)
        run = gmir("diff", cls.root / "before.mir", cls.root / "after.mir", "--forward", "--output", cls.root / "out", env=environment({}))
        assert not run.returncode, run.stdout + run.stderr
        cls.row = native_report.functions(cls.root / "out")[cls.NAMES[0]]
        cls.path, = (cls.root / "out/evidence").glob(f"*-{cls.NAMES[0]}")

    def test_the_report_counts_the_contextual_statement(self):
        """F27-035: its size is the largest one, and the report has the number of statements with facts."""
        self.assertEqual(self.row["status"], PROVED)
        doc = json.loads((self.path / "composition.json").read_text())
        used = {s["context"]["region"] for b in doc["blocks"] for s in b["steps"] if "context" in s}
        self.assertTrue(used)
        metrics = json.dumps(self.row)
        self.assertIn('"contextGoals"', metrics)
        sizes = [len((self.root / "out" / x["rewrite"]).read_bytes()) if "rewrite" in x and (self.root / "out" / x["rewrite"]).is_file() else 0
                 for x in doc["contexts"]]
        largest = next(v for k, v in walk(self.row) if k == "maxGoalBytes")
        self.assertGreaterEqual(largest, max(sizes))

    @native_report.retired(native_report.DOCUMENTS)
    def test_a_region_with_a_wrong_name_is_rejected(self):
        """F27-034: the step and the list of certificates name another region in agreement. Lean does not see the name."""
        doc, regions_ = (json.loads((self.path / n).read_text()) for n in ("composition.json", "regions.json"))
        regions_ = regions_["regions"]
        sides = {s: json.loads((self.path / f"graph.{s}.json").read_text()) for s in ("old", "new")}
        region_context.owned(doc, sides, regions_)
        forged = copy.deepcopy(doc)
        for step in (s for b in forged["blocks"] for s in b["steps"] if "context" in s):
            step["context"]["region"] = "another"
        for row in forged["contexts"]:
            row["region"] = "another" if row["region"] in {r["id"] for r in regions_} else row["region"]
        with self.assertRaisesRegex(RegionError, "context.region"):
            region_context.owned(forged, sides, regions_)
        twice = copy.deepcopy(doc)
        block = next(b for b in twice["blocks"] if any("context" in s for s in b["steps"]))
        block["steps"] += [s for s in block["steps"] if "context" in s]
        with self.assertRaisesRegex(RegionError, "a region of two steps"):
            region_context.certificates(twice)

    def test_the_budget_is_checked_before_the_proof(self):
        """F27-032: replay applies the limit of the contextual statement, so the generator makes no evidence that replay rejects."""
        doc = json.loads((self.path / "composition.json").read_text())
        self.assertTrue(doc["contexts"])
        capture = json.loads((self.path / "capture.json").read_text())
        plain = next(v for k, v in walk(self.row) if k == "maxGoalBytes")
        text = "x" * plain
        self.assertIsNone(region_replay.context_failure(text, capture, evidence.budget(limits=dict(bytes=plain))))
        self.assertEqual(region_replay.context_failure(text, capture, evidence.budget(limits=dict(bytes=plain - 1)))["reason"], "verifier-limit")
        batch = regions.Batch(self.root / "small", "diff", cache=False, used_budget=evidence.budget(limits=dict(bytes=plain - 1)))
        (self.root / "small").mkdir()
        rows = {}
        batch.add([t.encode().decode() for t in self.texts], self.NAMES[0], capture, "base.after_refines_base.before", rows.__setitem__
                  if False else lambda row: rows.update(row=row))
        batch.finish()
        self.assertNotEqual(rows["row"]["status"], PROVED)
        self.assertIn("verifier-limit", json.dumps(rows["row"]) + "".join(
            p.read_text() for p in (self.root / "small").rglob("attempts.jsonl")))


def walk(value, key=None):
    if type(value) is dict:
        for k, v in value.items():
            yield k, v
            yield from walk(v)
    elif type(value) is list:
        for v in value:
            yield from walk(v)


@fx.real_library_check
class Mixed(test_flags.Pairs, unittest.TestCase):
    """F27-058: vector lanes and a floating-point conversion in one function."""
    CASES = mixed_cases
    SHARDS = 1
    UNDECIDED = (*test_flags.Pairs.UNDECIDED, "REGIONS_REFUTED")

    def test_the_verdicts_agree_with_langref(self):
        """The two lanes differ in the input of the wrong lane, and the sign bit of a number differs after G_FNEG."""
        given = self.rows["wrong_lane"]["function"]["inputs"]
        self.assertNotEqual(given["$vgpr0"], given["$vgpr1"])
        half = self.rows["wrong_format"]["function"]["inputs"]["$vgpr2"] & 0x7fff
        self.assertLessEqual(half, 0x7c00)

    def test_the_theorem_is_about_a_floating_point_program(self):
        self.assertIn("FPProgram.Refines", self.rows["fold"]["function"]["theorem"])


class Results(unittest.TestCase):
    def test_missing_live_ins_across_an_edge(self):
        lines = ["bb.0:", "liveins: $vgpr0", "G_BR %bb.1", "bb.1:", "%0:_(s32) = COPY $vgpr0",
                 "%1:_(s64) = COPY $sgpr2_sgpr3", "S_ENDPGM 0"]
        body = fx.with_inputs(lines)
        self.assertEqual(body[1], "liveins: $vgpr0, $sgpr2, $sgpr3")
        self.assertEqual(fx.with_inputs(body), body)

    def test_a_named_test_without_a_result_is_not_a_pass(self):
        """F27-069: the state of a row comes from the logs of the gate."""
        name = "test_deferred_27.Families"
        with tempfile.TemporaryDirectory() as tmp:
            top = Path(tmp)
            doc = lambda: dict(ledger=dict(x=dict(refusals=[name], theorems=["T"], state="?")))
            tests = [t.id() for t in batch_results.cases(unittest.defaultTestLoader.loadTestsFromName(name))]

            def said(word, end="OK"):
                (top / "g02-test_deferred_27-0.log").write_text("".join(
                    f"{t.rpartition('.')[2]} ({t})\nThe first line of the text. ... {word}\n" for t in tests) + f"\nRan 4 tests in 1s\n\n{end}\n")

            def state():
                return batch_results.fill(doc(), [top], "refusals", ["RegionFacts"])["ledger"]["x"]["state"]
            self.assertEqual(state(), "NOT RUN")
            said("ok")
            self.assertEqual(state(), "NOT RUN")
            (top / "g12-lean-RegionFacts.log").write_text("")
            self.assertEqual(state(), "NOT RUN")
            (top / "g12-lean-RegionFacts.log").write_text("'T' does not depend on any axioms\n")
            self.assertEqual(state(), "PASS")
            (top / "g02-test_deferred_27-0.log").write_text(f"x ({tests[0]}) ... ok\n")
            self.assertEqual(state(), "NOT RUN")
            said("diagnostic\nOK", "FAILED (errors=1)")
            self.assertEqual(state(), "NOT RUN")
            said("FAIL", "FAILED (failures=4)")
            self.assertEqual(state(), "FAIL")
            said("skipped 'no llc'", "OK (skipped=4)")
            self.assertEqual(state(), "FAIL")
            said("ok")
            (top / "g12-lean-RegionFacts.log").write_text("tests/RegionFacts.lean:1:1: error: x\n")
            self.assertEqual(state(), "FAIL")


if __name__ == "__main__":
    unittest.main()
