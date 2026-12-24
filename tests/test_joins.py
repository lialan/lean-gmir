"""Facts across control flow, assertions, poison and a real combiner input (A01): acceptance cases 27A11 to 27A18.

`Expectations` checks symbolic witnesses and fixed loop semantics with the MIR interpreter of test_control.py.
`Meaning` makes Lean check tests/RegionJoins.lean, which also has the cases of 27A16.
`Production` runs the pairs through `gmir diff` and strict replay, and `Choices` those of context_choice_cases.py.
`Combiner` runs the AMDGPU pre-legalizer combiner on tests/codegen/context-facts.mir with `gmir pass`. It needs `llc`: set
GMIR_LLC or put it on PATH. `Verifier` needs it too: MachineVerifier must accept each snapshot of the case tables.
"""
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import unittest

import combiner_cases
import context_choice_cases
import fact_cases
import join_cases
import legal_mir
import region_asserts
import region_fixtures as fx
import region_joins
import region_program
import symbolic
import test_facts
import test_flags
import verdicts
from flag_cases import PROVED, REFUTED
from mir import Invalid, assertion_size
from region_core.canon import RegionError
from region_graph import check_operands
from slots import each, slot
from test_control import AXIOMS, run
from test_flags import TRAP, allowed, registers
from test_region_choice import Reference, reference_allows, shared_entries
from test_region_report import environment, replay
from test_region_search import pair
from test_regions import gmir

LLC = os.environ.get("GMIR_LLC") or shutil.which("llc")
INPUT = combiner_cases.INPUT


def lower(lines):
    """Write the operations that the interpreter does not have with other ones, from their definitions.

    An assertion is two shifts: the flag of the first one gives poison if a bit is lost, and the second one gives the
    value back. For an alignment the first shift goes right and is exact. A pointer is its 64-bit address.
    """
    out = []
    for line in test_facts.lower(lines):
        line = re.sub(r"G_(?:INTTOPTR|PTRTOINT) ", "COPY ", line.replace("(p0)", "(i64)"))
        if m := re.fullmatch(r"(%\d+):_\(i32\) = G_UMIN (%\d+), (%\d+)", line):
            out += [f"%9002:_(i1) = G_ICMP intpred(ult), {m[2]}(i32), {m[3]}",
                    f"{m[1]}:_(i32) = G_SELECT %9002(i1), {m[2]}, {m[3]}"]
        elif m := re.fullmatch(r"(%\d+):_\(i32\) = G_ASSERT_([ZS])EXT (%\d+), (\d+)", line):
            flag, back = dict(Z=("nuw", "G_LSHR"), S=("nsw", "G_ASHR"))[m[2]]
            out += [f"%9003:_(i32) = G_CONSTANT i32 {32 - int(m[4])}", f"%9004:_(i32) = {flag} G_SHL {m[3]}, %9003(i32)",
                    f"{m[1]}:_(i32) = {back} %9004, %9003(i32)"]
        elif m := re.fullmatch(r"(%\d+):_\((i\d+)\) = G_ASSERT_ALIGN (%\d+), (\d+)", line):
            _, ty, value, n = m.groups()
            out += [f"%9003:_({ty}) = G_CONSTANT {ty} {int(n).bit_length() - 1}",
                    f"%9004:_({ty}) = exact G_LSHR {value}, %9003({ty})", f"{m[1]}:_({ty}) = G_SHL %9004, %9003({ty})"]
        else:
            assert "G_ASSERT" not in line and "G_UMIN" not in line, line
            out.append(line)
    return out


class Expectations(unittest.TestCase):
    def test_join_keeps_the_mask_of_the_selected_predecessor(self):
        source, target, _ = join_cases.build()["join_and_63"]
        for lines in (source, target):
            self.assertEqual(run(lines, registers((31, 31)))[1], (("$vgpr0", 32, 15),))
            self.assertEqual(run(lines, registers((0, 63)))[1], (("$vgpr0", 32, 63),))

    def test_each_expectation_agrees_with_langref(self):
        for name, (source, target, expected) in join_cases.build().items():
            with self.subTest(name):
                if name == "loop_wrong_entry":
                    given = registers((16, 0))  # No iterations, so bit four survives.
                elif name.startswith("loop_"):
                    given = registers((None, None))  # Both live-ins are dead in the fixed-trip loops.
                else:
                    graphs, contract = pair((source, target))
                    result = symbolic.refute(graphs, contract, budget=50000)
                    self.assertEqual(result["status"], "candidate" if expected == REFUTED else "none", result)
                    given = registers((None, None)) | result.get("inputs", {})
                before, after = (run(lower(x), given) for x in (source, target))
                self.assertNotIn(None, (before, after))
                self.assertEqual(allowed(before, after), expected != REFUTED, given)

    def test_the_named_witnesses(self):
        """The inputs that the assignment names."""
        cases = join_cases.build()
        for name, point in dict(join_and_15=(0, 32), join_edge_only=(100, 0), loop_wrong_latch=(0, 0),
                                upstream_first_changed=(256, 257), assert_zext_itself=(256, 0), assert_sext_itself=(128, 0),
                                assert_align_itself=(1, 0), assert_align_amount=(4, 0), assert_align_too_large=(1, 0),
                                assert_align_i64_amount=(16, 0), assert_align_join_one_edge=(8, 4),
                                zero_of_poison_back=((1 << 32) - 1, 0), arm_reachable=(4, 9)).items():
            source, target, expected = cases[name]
            with self.subTest(name):
                self.assertEqual(expected, REFUTED)
                self.assertFalse(allowed(*(run(lower(x), registers(point)) for x in (source, target))))
        # 27A15: the values are equal for each defined operand. The branch on poison is the difference.
        source, target, _ = cases["branch_on_zero_of_poison_back"]
        self.assertEqual(run(lower(target), registers(((1 << 32) - 1, 0))), TRAP)
        self.assertNotEqual(run(lower(source), registers(((1 << 32) - 1, 0))), TRAP)


class Alignments(unittest.TestCase):
    """The immediate of the integer form of G_ASSERT_ALIGN."""

    def test_the_graph_and_the_statement_accept_the_same_immediates(self):
        def valid(w, n):
            key = f"G_ASSERT_ALIGN:{n}"
            self.assertEqual(assertion_size("G_ASSERT_ALIGN", w, str(n)), (n, w))
            self.assertTrue(region_asserts.legal(key, w))
            check_operands(key, [f"i{w}"], [f"i{w}"])
            evaluate = region_asserts.evaluate(key, w)
            self.assertEqual(evaluate(0), 0)
            self.assertEqual(evaluate(1), 1 if n == 1 else None)
            if n < 1 << w:
                self.assertEqual(evaluate(n), n)

        def invalid(w, n):
            key = f"G_ASSERT_ALIGN:{n}"
            with self.assertRaises(Invalid):
                assertion_size("G_ASSERT_ALIGN", w, str(n))
            self.assertFalse(region_asserts.legal(key, w))
            with self.assertRaises(Invalid):
                check_operands(key, [f"i{w}"], [f"i{w}"])

        valid(1, 1)  # No restriction.
        valid(8, 256)  # Only zero is aligned.
        valid(32, 4)
        valid(128, 1 << 62)  # Largest representable immediate.
        invalid(8, 0)
        invalid(8, 3)  # Not a power of two.
        invalid(8, 512)  # Exceeds the address space.
        invalid(64, 1 << 63)  # Signed immediate overflow.


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionJoins.lean, and its theorems use the standard axioms only."""
        source = (fx.ROOT / "tests/RegionJoins.lean").read_text()
        output = "\n".join(self.lean(source.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", source, re.M)
        self.assertEqual(len(named), 20)
        for name in named:
            name = name if name.startswith("GMIR.") else "RegionJoins." + name
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)


def evidence(path):
    """The composition, the graphs and the certificates of one function."""
    doc = json.loads((path / "composition.json").read_text())
    graphs = {s: json.loads((path / f"graph.{s}.json").read_text()) for s in ("old", "new")}
    rows = [*json.loads((path / "instances.json").read_text())["instances"], *doc.get("contexts", [])]
    jobs = {x["certificate"]: ((path / x["certificate"]).read_bytes(), (path / x["rewrite"]).read_bytes())
            for x in rows if x["certificate"]}
    return doc, graphs, jobs


@fx.real_library_check
class Production(test_flags.Pairs, unittest.TestCase):
    CASES = join_cases
    MODULE = staticmethod(legal_mir.module)
    # Each shard is two processes, and each process rechecks the library in the kernel once.
    SHARDS = 8

    def load(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return evidence(path)

    def test_the_verdicts_agree_with_langref(self):
        """The input of each refutation is a counterexample in the interpreter too."""
        for name, (source, target, expected) in self.cases.items():
            if expected == REFUTED:
                with self.subTest(name):
                    given = registers((None, None)) | self.rows[name]["function"]["inputs"]
                    self.assertFalse(allowed(run(lower(source), given, 5000), run(lower(target), given, 5000)), given)
                    if name in ("loop_wrong_latch", "loop_no_induction"):
                        # Twenty increments of one or eight, followed by a four-bit mask only on the source.
                        total = 20 if name == "loop_wrong_latch" else 160
                        given = registers((None, None))
                        values = [run(lower(x), given)[1][0][2] for x in (source, target)]
                        self.assertEqual(values, [total & 15, total])

    def test_each_edge_has_its_reason(self):
        """A fact about a PHI has one reason for each edge into its block. An assertion is a definition."""
        for name, blocks in dict(join_and_63=[1, 2], join_umin_63=[1, 2], join_masked_operands=[1, 2],
                                 join_known_one=[1, 2], assert_align_join=[1, 2], loop_mask=[0, 2], loop_induction=[0, 2]).items():
            with self.subTest(name):
                doc = self.load(name)[0]
                reasons = {}
                for row in doc["joins"]:
                    reasons.setdefault(tuple(row["fact"]), []).append(row["from"])
                self.assertTrue(reasons)
                for found in reasons.values():
                    self.assertEqual(sorted(found), blocks)
        # F27-066: `x & 63` gives the fact on the edge from bb.1, and the condition `x < 16` that is true gives it on the edge from bb.2.
        doc, graphs, _ = self.load("join_edge_and_mask")
        keys = {x["id"]: x["opKey"] for x in graphs["old"]["instrs"]}
        rows = {r["from"]: r for r in doc["joins"]}
        self.assertEqual((len(doc["joins"]), sorted(rows)), (2, [1, 2]))
        (kind, condition, taken), = rows[2]["conds"]
        self.assertEqual((rows[1]["conds"], kind, taken), ([], "edge", True))
        # A register has the number of its instruction here, because each instruction before the branch has one result.
        self.assertEqual(graphs["old"]["instrs"][condition]["opKey"], "G_ICMP:ult")
        defs = {b: {(x[1], keys[f"bb.{x[1]}/{x[2]}"]) for x in r["defs"]} for b, r in rows.items()}
        self.assertIn((1, "G_AND"), defs[1])     # A definition that the statement does not need can stand beside it.
        self.assertLessEqual({(0, "G_ICMP:ult"), (2, "COPY")}, defs[2])
        self.assertNotIn((1, "G_AND"), defs[2])
        for name in ("upstream_two", "assert_in_arm", "assert_align_in_arm"):
            self.assertTrue(any(self.load(name)[0]["facts"]), name)

    def test_the_upstream_facts_are_two(self):
        """27A13: the local statement has the definitions of both blocks."""
        doc = self.load("upstream_two")[0]
        used, = [s["context"] for b in doc["blocks"] for s in b["steps"] if "context" in s]
        self.assertEqual({x[1] for x in used["defs"]} & {0, 2}, {0, 2})

    def reject(self, doc, graphs, jobs):
        with self.assertRaises((region_program.Rejected, RegionError)) as seen:
            region_program.check(doc, graphs, jobs)
        return str(seen.exception)

    def test_old_support_does_not_prove_a_changed_program(self):
        """27A13: the evidence of one program is no evidence after a change of one upstream definition."""
        doc, _, jobs = self.load("upstream_two")
        for name in ("upstream_first_changed", "upstream_second_changed"):
            path, = self.root.glob(f"*/out/evidence/*-{name}")
            graphs = {s: json.loads((path / f"graph.{s}.json").read_text()) for s in ("old", "new")}
            with self.subTest(name):
                self.reject(doc, graphs, jobs)
                # Also if the document names the changed program.
                forged = dict(copy.deepcopy(doc), graphs={s: region_program.digest(graphs[s]) for s in graphs})
                self.reject(forged, graphs, jobs)

    def test_lean_rejects_a_changed_reason(self):
        """27A17: tampered facts, another program point, and a fact that is its own reason."""
        doc, graphs, jobs = self.load("loop_mask")
        self.assertEqual(region_program.check(doc, graphs, jobs)["theorem"], region_program.THEOREM)
        latch, = (k for k, r in enumerate(doc["joins"]) if r["from"] == 2)
        fact = doc["joins"][latch]["fact"]

        def literal(d):
            """A stronger fact, in each place."""
            for refs in [*d["facts"], *(s["facts"] for b in d["blocks"] for s in b["steps"]),
                         *(s["context"]["defs"] for b in d["blocks"] for s in b["steps"] if "context" in s),
                         *([r["fact"]] for r in d["joins"]), *(r["defs"] for r in d["joins"])]:
                for r in refs:
                    if r == fact:
                        r[4] = "00000007"

        def circular(d):
            """The latch gives the fact because the fact holds before it. No equation of the latch is used."""
            for refs in [d["facts"][2], *(s["facts"] for s in d["blocks"][2]["steps"])]:
                refs.append(fact)
            d["joins"][latch]["defs"] = [fact]

        def shifted(d):
            row = d["joins"][latch]
            row["defs"] = [["def", x[1], x[2] - 1] if x[0] == "def" else x for x in row["defs"]]
        faults = dict(
            literal=literal, circular=circular, shifted=shifted,
            entry=lambda d: d["facts"][0].append(fact),
            no_reason=lambda d: d["joins"].pop(latch),
            other_edge=lambda d: d["joins"][latch].update(slot=1),
            no_certificate=lambda d: d["joins"][latch].update(certificate=None, defs=[], base=[]),
            no_premise=lambda d: d["joins"][latch].update(defs=[]))
        for name, change in faults.items():
            forged = copy.deepcopy(doc)
            change(forged)
            with self.subTest(name):
                self.assertNotEqual(forged, doc)
                self.reject(forged, graphs, jobs)

    def test_the_reader_needs_evidence_for_a_context(self):
        """`context` of a region is PROVED if the function theorem uses its contextual statement, and else it is absent."""
        path, = self.root.glob("*/out/evidence/*-loop_mask")
        entry, = (x for x in json.loads((path.parent.parent / "run.json").read_text())["manifests"] if x["function"] == "loop_mask")
        hashes = {k: x["sha256"] for k, x in json.loads((path / "capture.json").read_text())["snapshots"].items() if "sha256" in x}
        row = self.rows["loop_mask"]
        self.assertEqual(verdicts.bound(row, path, entry, hashes), [])
        k, = (k for k, x in enumerate(row["regions"]) if x.get("context") == "PROVED")
        for value in ("REFUTED", "REGION_PROVED", None):
            forged = copy.deepcopy(row)
            forged["regions"][k]["context"] = value
            self.assertIn("a region has another answer under its facts", verdicts.bound(forged, path, entry, hashes), value)

    def test_the_kernel_decides_the_reasons(self):
        """The same forged documents without the first checks of `Joins`, so that Lean gives the answer."""
        doc, graphs, jobs = self.load("loop_mask")
        latch, = (k for k, r in enumerate(doc["joins"]) if r["from"] == 2)
        forged = copy.deepcopy(doc)
        # The reason of the entry edge, which holds for zero, at the latch.
        forged["joins"][latch].update(certificate=None, defs=[], conds=[], base=[])
        forged["contexts"] = [x for x in forged["contexts"] if x["region"] != region_joins.name(latch)]
        self.assertRegex(self.reject(forged, graphs, jobs), "(?i)rfl|type mismatch|definitional|error")


def freeze_path(lines, entry):
    # f = 1 takes block 2. g = 2 violates the one-bit mask and differs from f.
    return Reference(lines).path(entry, [1, 2])


def choice_difference(name, given):
    """Check the independent freezes at the certified entry."""
    source, target = (legal_mir.readable(x) for x in context_choice_cases.build()[name][:2])
    entry = {n: (legal_mir.width(n), given.get(n)) for n in ("$vgpr0", "$vgpr1") if any(n in s for s in source)}
    old, new = freeze_path(source, entry), freeze_path(target, entry)
    return None if reference_allows(old, new) else new


class ChoiceExpectations(unittest.TestCase):
    def test_the_production_form_has_the_same_behaviors(self):
        """Only the low two bits survive the input truncation."""
        for name, sides in context_choice_cases.build().items():
            for lines in sides[:2]:
                small = {"$vgpr0": (2, 1), "$vgpr1": (2, 2)}
                full = {n: (32, v | (1 << 31)) for n, (_, v) in small.items()}
                self.assertEqual(freeze_path(legal_mir.readable(lines), full), freeze_path(lines, small), name)

    def test_each_expectation_agrees_with_the_reference(self):
        entry = {"$vgpr0": (2, None), "$vgpr1": (2, None)}
        for name, (source, target, expected) in context_choice_cases.build().items():
            # To match a repeated target freeze, use the same value for both source choices.
            old = Reference(source).path(entry, [1, 1]) if name == "freeze_pair_back" else freeze_path(source, entry)
            self.assertEqual(reference_allows(old, freeze_path(target, entry)), expected != REFUTED, name)


@fx.real_library_check
class Choices(test_flags.Pairs, unittest.TestCase):
    """27A16 in the function pipeline: facts go past a choice site and say nothing about its result."""
    CASES = context_choice_cases
    MODULE = staticmethod(legal_mir.module)
    SHARDS = 2

    def test_the_verdicts_agree_with_langref(self):
        """The entry state of each refutation has a target behavior that the source does not permit."""
        for name, (_, _, expected) in self.cases.items():
            if expected == REFUTED:
                with self.subTest(name):
                    given = self.rows[name]["function"]["inputs"]
                    self.assertIsNotNone(choice_difference(name, given), given)

    def test_the_facts_are_in_the_theorem(self):
        for name, joins in dict(freeze_repeated=False, freeze_after_join=True).items():
            with self.subTest(name):
                path, = self.root.glob(f"*/out/evidence/*-{name}")
                doc, graphs, jobs = evidence(path)
                self.assertEqual("joins" in doc, joins)
                self.assertTrue(any("context" in s for b in doc["blocks"] for s in b["steps"]))
                self.assertIn("ChoiceProgram", region_program.check(doc, graphs, jobs)["theorem"])

    def test_lean_rejects_a_fact_about_the_other_freeze(self):
        """The evidence of one freeze does not prove the same change of an independent one."""
        doc, _, jobs = evidence(next(self.root.glob("*/out/evidence/*-freeze_repeated")))
        path, = self.root.glob("*/out/evidence/*-freeze_independent")
        graphs = {s: json.loads((path / f"graph.{s}.json").read_text()) for s in ("old", "new")}
        forged = dict(copy.deepcopy(doc), graphs={s: region_program.digest(graphs[s]) for s in graphs})
        with self.assertRaises((region_program.Rejected, RegionError)):
            region_program.check(forged, graphs, jobs)


def float_pairs():
    """Functions of join_cases.py with a floating-point site: name -> (old, new, expected). None is a pair without a function verdict."""
    def converted(lines):
        """The same function with a conversion that both sides have."""
        at = next(k for k, x in enumerate(lines) if "COPY $vgpr1" in x) + 1
        x = re.match(r"%\d+", next(x for x in lines if "COPY $vgpr0" in x))[0]
        return [*lines[:at], f"%9100:_(f16) = G_TRUNC {x}(i32)", "%9101:_(f32) = G_FPEXT %9100(f16)", *lines[at:]]

    def summed(lines, *code):
        """The same function with `code` in its last block, and a second result `%9203`."""
        given = ["%9200:_(f32) = G_BITCAST %0(i32)", "%9201:_(f32) = G_BITCAST %1(i32)"]
        return [*lines[:-2], *given, *code, lines[-2], "$vgpr1 = COPY %9203(f32)", "S_ENDPGM 0, implicit $vgpr0, implicit $vgpr1"]

    def ranged(lines):
        """The same function with a G_UBFX of $vgpr1. Its operands stay in the range, so the claim is about each reading (GMIR/InRange.lean)."""
        at = next(k for k, x in enumerate(lines) if "COPY $vgpr1" in x)
        y = re.match(r"%\d+", lines[at])[0]
        field = ["%9300:_(i32) = G_CONSTANT i32 15", "%9301:_(i32) = G_CONSTANT i32 1", f"%9302:_(i32) = G_AND {y}, %9300",
                 f"%9303:_(i32) = G_UBFX {y}, %9302(i32), %9301"]
        return [*lines[:at + 1], *field, *lines[at + 1:-1], "$vgpr2 = COPY %9303(i32)", lines[-1] + ", implicit $vgpr2"]
    separate = [["%9202:_(f32) = " + f + "G_FMUL %9200, %9201", "%9203:_(f32) = " + f + "G_FADD %9202, %9200"] for f in ("contract ", "")]
    fused = ["%9203:_(f32) = G_FMA %9200, %9201, %9200"]
    (old, new, _), (wrong_old, wrong_new, _) = (join_cases.build()[n] for n in ("join_and_63", "join_and_15"))
    loop_old, loop_new, _ = join_cases.build()["loop_mask"]
    return dict(plain=(old, new, PROVED), converted=(converted(old), converted(new), PROVED),
                converted_loop=(converted(loop_old), converted(loop_new), PROVED),
                converted_wrong=(converted(wrong_old), converted(wrong_new), REFUTED),
                # `FPProgram.refines_of_factBlocks` is not about each reading, so the correct pair with a range has no verdict.
                plain_ranged=(ranged(old), ranged(new), PROVED),
                converted_ranged=(ranged(converted(old)), ranged(converted(new)), None),
                converted_wrong_ranged=(ranged(converted(wrong_old)), ranged(converted(wrong_new)), REFUTED),
                summed=(summed(old, *separate[1]), summed(new, *separate[1]), PROVED),
                # Correct, and without a proof: the search for a permitted rewrite and the search with facts are two searches.
                licensed=(summed(old, *separate[0]), summed(new, *separate[0]), None),
                fused=(summed(old, *separate[0]), summed(new, *fused), None),
                fused_without=(summed(old, *separate[1]), summed(new, *fused), REFUTED))


@fx.real_library_check
class Floats(unittest.TestCase):
    """Facts of branches and joins in a function with a floating-point site (GMIR/FPFacts.lean, 29C07)."""

    @classmethod
    def setUpClass(cls):
        cls.pairs = float_pairs()
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        for side, name in enumerate(("before", "after")):
            (cls.root / f"{name}.mir").write_text(legal_mir.module({n: p[side] for n, p in cls.pairs.items()}))
        shot = gmir("diff", cls.root / "before.mir", cls.root / "after.mir", "--forward", "--output", cls.root / "out", env=environment({}))
        assert shot.returncode == 0, shot.stdout + shot.stderr
        cls.rows = json.loads((cls.root / "out/report.json").read_text())["functions"]
        cls.paths = {n: next((cls.root / "out").glob(f"evidence/*-{n}")) for n in cls.pairs}

    def test_the_verdicts_and_the_strict_replay(self):
        def one(name):
            return name, replay(self.paths[name])
        for name in ("licensed", "fused", "converted_ranged"):
            self.assertNotIn(self.rows[name]["status"], (PROVED, REFUTED))
            self.assertNotEqual(self.rows[name]["scope"], "Function")
        for name, (code, answer, stderr) in each(one, [n for n, p in self.pairs.items() if p[2]]):
            row = self.rows[name]
            with self.subTest(name):
                want = self.pairs[name][2]
                self.assertEqual(code, 0, stderr)
                again, = answer["manifests"]
                self.assertEqual(again["status"], "ACCEPTED", answer)
                self.assertEqual((row["status"], row["scope"], row["function"]["status"]), (want, "Function", want), row)
                self.assertEqual(again["function"]["status"], want, answer)

    def test_the_facts_are_in_the_floating_point_theorem(self):
        for name in ("converted", "converted_loop", "summed"):
            doc, graphs, jobs = evidence(self.paths[name])
            with self.subTest(name):
                self.assertTrue(doc["joins"])
                self.assertTrue(any("context" in s for b in doc["blocks"] for s in b["steps"]))
                self.assertIn("FPProgram", region_program.check(doc, graphs, jobs)["theorem"])

    def test_lean_rejects_a_changed_reason(self):
        """A stronger fact, a missing edge, and the evidence of another function."""
        doc, graphs, jobs = evidence(self.paths["converted_loop"])
        latch, = (k for k, r in enumerate(doc["joins"]) if r["from"] == 2)
        fact = copy.deepcopy(doc["joins"][latch]["fact"])

        def stronger(d):
            for refs in [*d["facts"], *(s["facts"] for b in d["blocks"] for s in b["steps"]),
                         *(s["context"]["defs"] for b in d["blocks"] for s in b["steps"] if "context" in s),
                         *([r["fact"]] for r in d["joins"]), *(r["defs"] for r in d["joins"])]:
                for r in refs:
                    if r == fact:
                        r[4] = "00000007"
        faults = dict(stronger=stronger, no_reason=lambda d: d["joins"].pop(latch), entry=lambda d: d["facts"][0].append(fact),
                      no_premise=lambda d: d["joins"][latch].update(defs=[]))
        forged = {}
        for name, change in faults.items():
            forged[name] = copy.deepcopy(doc), graphs
            change(forged[name][0])
            self.assertNotEqual(forged[name][0], doc)
        # `join_and_15` has the same shape as `join_and_63`, and the fact does not hold there.
        good, _, good_jobs = evidence(self.paths["converted"])
        other = {s: json.loads((self.paths["converted_wrong"] / f"graph.{s}.json").read_text()) for s in ("old", "new")}
        forged["other_function"] = dict(good, graphs={s: region_program.digest(other[s]) for s in other}), other
        for name, (d, g) in forged.items():
            with self.subTest(name), self.assertRaises((region_program.Rejected, RegionError)):
                region_program.check(d, g, good_jobs if name == "other_function" else jobs)


@unittest.skipUnless(LLC, "set GMIR_LLC or put llc on PATH")
class Verifier(unittest.TestCase):
    """The snapshots of the case tables are MIR that LLVM accepts. batch_a.py checks each input of the batch again."""
    TABLES = dict(facts=fact_cases, joins=join_cases, choices=context_choice_cases)

    def test_llvm_accepts_both_sides(self):
        for name, table in self.TABLES.items():
            for side in (0, 1):
                with self.subTest(name, side=side):
                    cases = {n: c[side] for n, c in table.build().items()}
                    text = legal_mir.module(cases)
                    self.assertEqual([text.count(x) for x in ("tracksRegLiveness: true", "legalized:       false", "    liveins: ")], [len(cases)] * 3)
                    self.assertIsNone(legal_mir.errors(LLC, text))

    def test_llvm_accepts_the_functions_with_a_floating_point_site(self):
        for side in (0, 1):
            from float_verdicts import rejected
            self.assertIsNone(rejected(legal_mir.module({n: p[side] for n, p in float_pairs().items()})))

    def test_llvm_rejects_the_short_form(self):
        """The check has an effect: without a live-in list or with a narrow COPY the answer is an error."""
        self.assertEqual(legal_mir.unnoticed(LLC), [])


@unittest.skipUnless(LLC, "set GMIR_LLC or put llc on PATH")
@fx.real_library_check
class Combiner(unittest.TestCase):
    """27A18: `gmir pass` runs the combiner and checks its change. Nothing in the evidence comes from this file."""
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)

        def finish(out, *args):
            shot = gmir(*args, "--output", out, env=environment({}))
            if shot.returncode:
                raise AssertionError(shot.stdout + shot.stderr)
            code, _, err = replay(out)
            if code:
                raise AssertionError(err)
            return json.loads((out / "report.json").read_text())

        def variants():
            """The changed snapshots of combiner_cases.py. A run without proofs gives the snapshots."""
            shot = gmir("pass", INPUT, "--llc", LLC, "--diff-only", "--output", cls.root / "raw", env=environment({}))
            if shot.returncode:
                raise AssertionError(shot.stdout + shot.stderr)
            texts = ((cls.root / "raw" / f"0-{side}.mir").read_text() for side in ("base", "head"))
            found = {}
            for kind, sides in combiner_cases.variants(*texts).items():
                for side, text in zip(("before", "after"), sides, strict=True):
                    (cls.root / f"{kind}-{side}.mir").write_text(text)
                found[kind] = finish(cls.root / kind, "diff", *(cls.root / f"{kind}-{side}.mir" for side in ("before", "after")), "--forward")
            return {kind: x["functions"] for kind, x in found.items()}
        cls.wrong, report = each(lambda f: f(), (variants, lambda: finish(cls.root / "out", "pass", INPUT, "--llc", LLC)))
        cls.result, = report["runs"]
        cls.rows = cls.result["functions"]

    def path(self, name, out="out"):
        path, = (self.root / out).glob(f"evidence/*-{name}")
        return path

    def test_the_change_is_proved_with_facts(self):
        """Free inputs refute the region. The facts of the unchanged code before it exclude these inputs."""
        for name in combiner_cases.USED:
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row["scope"]), (PROVED, "Function"), row)
                doc, graphs, jobs = evidence(self.path(name))
                with slot():      # `each` gave its slots back, and Lean is one more job.
                    checked = region_program.check(doc, graphs, jobs)
                self.assertEqual(checked["theorem"], region_program.THEOREM)
                instances = json.loads((self.path(name) / "instances.json").read_text())["instances"]
                self.assertIsNone(combiner_cases.missing_context(name, row, doc, instances, graphs["old"]))

    def test_an_inverted_branch_is_proved(self):
        """The aligner can pair two similar arms the wrong way. The other pairing has equal gaps, and it gets a turn (F27-064)."""
        row = self.rows["masked_join_inverted"]
        self.assertEqual((row["status"], row["scope"]), (PROVED, "Function"), row)

    def test_the_combiner_keeps_a_mask_that_counts(self):
        text = (self.root / "out/0-head.mir").read_text()
        body = text[text.index("\nname:            byte_in_arm_wide"):].partition("\n...")[0]
        self.assertRegex(body, r"= G_AND %5, %4\n")
        self.assertEqual(self.rows["byte_in_arm_wide"]["status"], PROVED)

    def test_the_variants_are_refuted(self):
        """The witness of the region is reachable after a legal change of both sides. A wrong target alone is refuted too."""
        for kind, rows in self.wrong.items():
            for name in combiner_cases.USED:
                with self.subTest(kind, name=name):
                    self.assertEqual((rows[name]["status"], rows[name]["scope"]), (REFUTED, "Function"), rows[name])

    def test_the_evidence_names_the_compiler(self):
        """The snapshots come from one run of the real pass. No file was changed by hand."""
        capture = json.loads((self.path("byte_in_arm") / "capture.json").read_text())
        self.assertEqual((capture["source"], capture["pairCheck"]["status"]), ("paired-replay", "pass"), capture["pairCheck"])
        self.assertEqual(self.result["cut"], combiner_cases.PASS)
        self.assertEqual(capture["captureCompiler"]["sha256"], hashlib.sha256(Path(LLC).resolve().read_bytes()).hexdigest())


if __name__ == "__main__":
    unittest.main()
