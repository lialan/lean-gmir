"""Contextual facts in the function theorem (A01): acceptance cases 27A01 to 27A10.

Run one class alone, for example `python3 -B -S -m unittest test_facts.Meaning`: only `Production` runs `gmir`.

`Expectations` compares the expectations of fact_cases.py with the MIR interpreter of test_control.py. The
reference interpreter checks each model independently. `Meaning` makes Lean check tests/RegionFacts.lean. `Production` runs the
pairs through `gmir diff` and strict replay.
"""
import copy
import json
import re
import shutil
import unittest
from unittest.mock import patch

import fact_cases
import legal_mir
import native_report
import region_cycle
import region_facts
import region_fixtures as fx
import proof
import region_program
import region_replay
import test_flags
from flag_cases import OPEN, PROVED, REFUTED
from mir import Invalid, Unsupported, read_rewrite
from region_core.canon import RegionError
from test_control import AXIOMS, run
from test_flags import TRAP, allowed, registers
from test_region_replay import edit, reseal
from test_region_search import pair


def lower(lines):
    """G_SEXT_INREG as two shifts, from its definition in GenericOpcode.rst."""
    out = []
    for line in lines:
        m = re.fullmatch(r"(%\d+):_\(i32\) = G_SEXT_INREG (%\d+), (\d+)", line)
        if m:
            k = 32 - int(m[3])
            out += [f"%9000:_(i32) = G_CONSTANT i32 {k}", f"%9001:_(i32) = G_SHL {m[2]}, %9000(i32)",
                    f"{m[1]}:_(i32) = G_ASHR %9001, %9000(i32)"]
        else:
            assert "G_SEXT_INREG" not in line, line
            out.append(line)
    return out


class Expectations(unittest.TestCase):
    def test_byte_increment_guard_excludes_wrap(self):
        source, target, _ = fact_cases.build()["nuw_below_255"]
        for lines in (source, target):
            self.assertEqual(run(lines, registers((254, 7)))[1], (("$vgpr0", 32, 255),))
            self.assertEqual(run(lines, registers((255, 7)))[1], (("$vgpr0", 32, 7),))

    def test_each_expectation_agrees_with_langref(self):
        """A narrow sign bit enters the wide calculation. Refutations replay their own inputs in Production."""
        for name, (source, target, expected) in fact_cases.build().items():
            with self.subTest(name):
                graphs, contract = pair((source, target))
                programs = region_program.programs(graphs)
                inputs = [(r["location"], region_program.width(r["type"])) for r in contract["entry"]["inputs"]]
                transfer = region_cycle.Transfer(inputs, region_program.admissible(contract))
                model = transfer.solve(programs["old"], programs["new"])
                self.assertEqual(bool(model), expected in (REFUTED, OPEN))
                if model:
                    given = registers((None, None)) | model[0]
                    self.assertFalse(allowed(run(lower(source), given), run(lower(target), given)), given)

    def test_proved_pairs_preserve_a_defined_observation(self):
        # Two distinct nonzero operands, with a legal shift count.
        given = registers((42, 7))
        for name, (source, target, expected) in fact_cases.build().items():
            if expected == PROVED:
                with self.subTest(name):
                    result = run(lower(source), given)
                    self.assertNotEqual(result, TRAP)
                    self.assertIsInstance(result[1][0][2], int)
                    self.assertEqual(run(lower(target), given), result)

    def test_the_named_witnesses(self):
        """The inputs that the assignment names."""
        cases = fact_cases.build()
        for name, point in dict(zext_and_127=(128, 0), free_and_255=(256, 0), zext_then_sext=(128, 0), free_sext=(128, 0),
                                extend_slt_0=(128, 0), wrap_245_255=(245, 0), nuw_other_edge=(255, 0), three=(5, 0),
                                early_division=(0, 1), shift_up_to_32=(1, 32), power_or_zero_back=(5, 0),
                                two_facts_edge_only=(16, 0), two_facts_mask_only=(15, 0)).items():
            source, target, expected = cases[name]
            with self.subTest(name):
                self.assertEqual(expected, REFUTED)
                self.assertFalse(allowed(*(run(lower(x), registers(point)) for x in (source, target))))
        # 27A07: the target has the undefined behavior and the source returns 7.
        source, target, _ = cases["early_division"]
        self.assertEqual(run(source, registers((0, 1))), ("S_ENDPGM 0", (("$vgpr0", 32, 7),)))
        self.assertEqual(run(target, registers((0, 1))), TRAP)


class Statements(unittest.TestCase):
    """The line `given N` of a local statement. No Lean."""
    TEXT = ("{}inputs %x:_(i8), %y:_(i8)\n%c:_(i1) = G_ICMP intpred(ult), %x, i8 4\n%r:_(i8) = {}\nret {}\n=>\nret {}\n")

    def read(self, head="given 1\n", value="G_ADD %x, %y", source="%c, %r", target="i1 true, %x"):
        return read_rewrite(self.TEXT.format(head, value, source, target))

    def test_each_output_is_under_the_premise(self):
        _, dag, layout = self.read()
        self.assertEqual(layout["outputs"], [[1, 8], [1, 1]])
        for source, _ in dag["outputs"]:
            op, _, args = dag["nodes"][source[1]]
            self.assertEqual((op, dag["nodes"][args[0][1]][0]), ("require", "G_ICMP:ult"))
        self.assertEqual(dag["outputs"][1][1][:2], ["lit", 1])

    def test_other_forms_are_rejected(self):
        for name, change in dict(target=dict(target="i1 false, %x"), computed=dict(target="%x, %x"),
                                 alone=dict(source="%c", target="i1 true"), wide=dict(source="%r, %r", target="i8 1, %x"),
                                 zero=dict(head="given 0\n"), order=dict(head="given 1\nundefined division\n")).items():
            with self.subTest(name), self.assertRaises((Invalid, Unsupported)):
                self.read(**change)
        # A premise does not permit a division that can trap. The statement needs its own line for that.
        with self.assertRaisesRegex(Unsupported, "divisor"):
            self.read(value="G_UDIV %x, %y")
        self.read(head="undefined division\ngiven 1\n", value="G_UDIV %x, %y")

    def test_a_contextual_statement_can_have_a_field_operation(self):
        """The reader accepts the text that region_facts.py writes, with one order of the first lines."""
        def atom(n):
            return "in", n, 8
        given = [(("in", (1, 9)), ("lit", "i1", "1"))]
        for divide in (False, True):
            with self.subTest(divide=divide):
                terms, state = region_facts.Expressions(), {}
                code = [(8, 3, ("op", "G_UBFX", 8, [atom(0), ("lit", 8, "02"), ("lit", 8, "03")]))]
                code += [(8, 4, ("op", "G_UDIV", 8, [atom(3), atom(1)]))] * divide
                terms.run(code, state)
                value = state[8, 3 + divide]
                text, _ = terms.render([*given, (value, value)], 1)
                self.assertEqual(text.split("\ninputs")[0].split("\n"), ["undefined division"] * divide + ["given 1"])
                read_rewrite(text)

    def test_a_contextual_statement_can_have_an_operation_of_the_fields_and_the_fixed_point(self):
        """The text that region_facts.py writes is a text that the reader accepts, with one scale and one order of the lines."""
        def atom(n):
            return "in", n, 8
        given = [(("in", (1, 9)), ("lit", "i1", "1"))]
        for key, args in (("G_UBFX", [atom(0), atom(1), atom(2)]), ("G_SMULFIX:0", [atom(0), atom(1), ("lit", 1, "0")]),
                          ("G_UMULFIXSAT:0", [atom(0), atom(1), ("lit", 1, "0")])):
            for divide in (False, True):
                with self.subTest(key=key, divide=divide):
                    terms, state = region_facts.Expressions(), {}
                    code = [(8, 3, ("op", key, 8, args))]
                    code += [(8, 4, ("op", "G_UDIV", 8, [atom(3), atom(1)]))] * divide
                    terms.run(code, state)
                    value = state[8, 3 + divide]
                    text, _ = terms.render([*given, (value, value)], 1)
                    head = ["undefined division"] * divide + ["partial results"] * ("SAT" not in key) + ["given 1"]
                    self.assertEqual(text.split("\ninputs")[0].split("\n"), head)
                    read_rewrite(text)


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionFacts.lean, and its theorems use the standard axioms only."""
        source = (fx.ROOT / "tests/RegionFacts.lean").read_text()
        output = "\n".join(self.lean(source.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", source, re.M)
        self.assertEqual(len(named), 21)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)

    def test_a_false_statement_is_an_open_goal(self):
        """The enumeration of a false statement gives no certificate and no tool error, for one to three operands."""
        items, expected = [], []
        for count in (1, 2, 3):
            names = ("%x", "%y", "%z")[:count]
            total, last = "", names[0]
            for k, name in enumerate(names[1:]):
                total += f"%s{k}:_(i3) = G_ADD {last}, {name}\n"
                last = f"%s{k}"
            head = "inputs " + ", ".join(f"{n}:_(i3)" for n in names) + "\n" + total
            for value, equivalent in ((1, True), (2, False)):
                # `v + 1` against `v + 1` or `v + 2`. The first form has another operand order, so it is not trivial.
                text = (f"{head}%r:_(i3) = G_ADD {last}, i3 1\nret %r\n=>\n{total}%r:_(i3) = G_ADD i3 {value}, {last}\nret %r\n")
                items.append((text, *read_rewrite(text)))
                expected.append(equivalent)
        for _, _, dag, layout in items:
            self.assertTrue(proof.small_operands(dag, layout))
        sources = [proof.certify(text, names, dag, {"enumerate": True}, layout)[0] for text, names, dag, layout in items]
        for (_, error), true in zip(proof.bounded_cases(sources), expected, strict=True):
            if true:
                self.assertIsNone(error)
            else:
                self.assertIn("Tactic `decide` proved that the proposition", error)
        # A witness refutes these statements before the search comes to the enumeration, so the test selects it.
        wrong = [x for x, true in zip(items, expected) if not true]
        traces = [[] for _ in wrong]
        with patch("proof.search", return_value={}, create=True), \
                patch("proof.candidates", lambda *args, **options: iter([{"enumerate": True}])):
            results = proof.prove_batch(wrong, traces)
        for (_, certificate), trace in zip(results, traces, strict=True):
            self.assertIsNone(certificate)
            self.assertIn(("enumerate", "open"), [(x["candidate"], x["outcome"]) for x in trace])


@fx.real_library_check
class Production(test_flags.Pairs, unittest.TestCase):
    CASES = fact_cases
    MODULE = staticmethod(legal_mir.module)
    # Each shard is two processes, and each process rechecks the library in the kernel once.
    SHARDS = 4
    UNDECIDED = (*test_flags.Pairs.UNDECIDED, "REGIONS_REFUTED")

    def test_the_verdicts_agree_with_langref(self):
        """The input of each refutation is a counterexample in the interpreter too."""
        for name, (source, target, expected) in self.cases.items():
            if expected == REFUTED:
                with self.subTest(name):
                    given = registers((None, None)) | self.rows[name]["function"]["inputs"]
                    self.assertFalse(allowed(run(lower(source), given), run(lower(target), given)), given)

    def test_the_facts_are_in_the_evidence(self):
        """A proof that needs an edge or a producer in another block names its facts."""
        for name in ("zext_and_255_in_arm", "sext_inreg_in_arm", "extend_ult_128", "wrap_250_255", "nuw_below_255",
                     "equal_edge", "shift_below_32", "power_or_zero", "two_facts_mask_and_edge"):
            with self.subTest(name):
                self.assertEqual(self.cases[name][2], PROVED)
                doc = self.load(name)[1]
                self.assertTrue(any(doc["facts"]))
                self.assertEqual(doc["facts"][0], [])
                self.assertTrue(doc["contexts"])
        # Both facts are in the statement: the definition of the masked value and the edge.
        used = [s["context"] for b in self.load("two_facts_mask_and_edge")[1]["blocks"] for s in b["steps"] if "context" in s]
        self.assertEqual([len(x["conds"]) for x in used], [1])
        self.assertGreaterEqual(len(used[0]["defs"]), 2)

    @native_report.retired(native_report.DOCUMENTS)
    def load(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        doc = json.loads((path / "composition.json").read_text())
        graphs = {s: json.loads((path / f"graph.{s}.json").read_text()) for s in ("old", "new")}
        rows = [*json.loads((path / "instances.json").read_text())["instances"], *doc.get("contexts", [])]
        jobs = {x["certificate"]: ((path / x["certificate"]).read_bytes(), (path / x["rewrite"]).read_bytes())
                for x in rows if x["certificate"]}
        return path, doc, graphs, jobs

    def test_a_refuted_region_is_no_premise(self):
        """The proof plan rests on the contextual statements of the theorem, not on the statement for free inputs."""
        path, doc, _, _ = self.load("extend_ult_128")
        plan, records = (json.loads((path / n).read_text()) for n in ("proof-plan.json", "instances.json"))
        self.assertEqual([x["status"] for x in records["instances"]], ["REFUTED"])
        nodes = {x["id"]: x for x in plan["nodes"]}
        root, = (x for x in plan["nodes"] if x["kind"] == "root")
        self.assertEqual({nodes[k]["status"] for k in root["dependencies"]}, {"checked"})
        named = {nodes[k]["statementKey"] for k in root["dependencies"] if nodes[k]["kind"] == "local"}
        self.assertEqual(named, {x["rewrite"].removesuffix(".mir") for x in doc["contexts"]})
        self.assertEqual([x["statementKey"] for x in plan["nodes"] if x["kind"] == "local" and x["status"] == "unresolved"],
                         [x["statementKey"] for x in records["instances"]])

    def test_lean_rejects_a_changed_fact(self):
        """Each change makes the document claim a fact that does not hold, or a statement that has no certificate."""
        path, doc, graphs, jobs = self.load("extend_ult_128")
        steps = [s for b in doc["blocks"] for s in b["steps"]]
        at, = (k for k, s in enumerate(steps) if "context" in s)
        edge, = steps[at]["context"]["conds"]

        def each(d):
            return [s for b in d["blocks"] for s in b["steps"]]

        def flip(d):
            for refs in [*d["facts"], *(s["facts"] for s in each(d)), each(d)[at]["context"]["conds"]]:
                for r in refs:
                    if r[0] == "edge":
                        r[2] = not r[2]

        def other_definition(d):
            refs = each(d)[at]["context"]["defs"]
            refs[0], refs[-1] = refs[-1], refs[0]

        faults = dict(
            wrong_edge=flip,
            wrong_successor=lambda d: d["facts"][1].append(edge),
            entry=lambda d: d["facts"][0].append(edge),
            no_source=lambda d: [r.clear() for r in d["facts"]],
            order=other_definition,
            no_condition=lambda d: each(d)[at]["context"]["conds"].clear(),
            inputs=lambda d: each(d)[at]["context"]["base"].reverse() or each(d)[at]["context"]["base"].append([32, 0]),
            instruction=lambda d: each(d)[at]["context"]["defs"].append(["def", 0, 10 ** 6]),
            no_certificate=lambda d: d.pop("contexts"))

        def verdict(change):
            forged = copy.deepcopy(doc)
            change(forged)
            assert forged != doc
            try:
                return region_program.check(forged, graphs, jobs)["theorem"]
            except (region_program.Rejected, RegionError) as exc:
                return exc
        self.assertEqual(region_program.check(doc, graphs, jobs)["theorem"], region_program.THEOREM)
        for name, change in faults.items():
            with self.subTest(name):
                self.assertIsInstance(verdict(change), Exception)

    def test_facts_and_another_order_in_one_composition(self):
        """A document can have facts and a schedule (region_schedule.py). The facts then hold for the order of the steps."""
        _, doc, graphs, jobs = self.load("extend_ult_128")
        self.assertNotIn("schedule", doc)
        rows = {s: [list(range(len(insts))) for insts, _ in p.blocks] for s, p in region_program.programs(graphs).items()}
        self.assertEqual(region_program.check(dict(doc, schedule=rows), graphs, jobs)["theorem"], region_program.THEOREM)
        wrong = copy.deepcopy(rows)
        max(wrong["old"], key=len).reverse()
        with self.assertRaises((region_program.Rejected, RegionError)):
            region_program.check(dict(doc, schedule=wrong), graphs, jobs)

    def test_replay_binds_the_contextual_certificate(self):
        """The record of a contextual statement cannot name another file, and a region without a proof needs one."""
        path = self.load("extend_ult_128")[0]
        faults = dict(hash=(lambda d: d["contexts"][0].update(certificateSha256="0" * 64), "certificateSha256"),
                      rewrite=(lambda d: d["contexts"][0].update(rewrite="0" * 64 + ".mir"), "missing file"),
                      region=(lambda d: d["contexts"][0].update(region="0" * 16), "a region is not proved"),
                      # The proof plan then rests on the refuted statement for free inputs.
                      dropped=(lambda d: d["contexts"].clear(), "a checked statement without a proof"))
        for name, (change, reason) in faults.items():
            with self.subTest(name):
                # The raw snapshots stay two directories above.
                forged = path.parent / f"forged-{name}"
                shutil.copytree(path, forged)
                self.addCleanup(shutil.rmtree, forged)
                edit(forged, "composition.json", change)
                reseal(forged)  # Also the digest in the theorem record, and a new proof plan.
                with self.assertRaisesRegex(region_replay.proof.Rejected, re.escape(reason)):
                    region_replay.strict(forged)


if __name__ == "__main__":
    unittest.main()
