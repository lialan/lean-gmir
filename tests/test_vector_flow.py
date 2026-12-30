"""Vectors in the complete pipeline: acceptance cases 27C17 to 27C20.

`run` interprets MIR text with blocks, vectors and unspecified values from the rules of LangRef. It uses nothing of the
pipeline. `Expectations` compares it with the expectations of vector_flow_cases.py. `Scalar` checks that a lane has the
rule of the scalar operation. `Production` runs the pairs through `gmir diff` and strict replay. `Passes` runs the AMDGPU
legalizer and the pre-legalizer combiner on tests/codegen/vectors.mir with `gmir pass`. It needs `llc`: set GMIR_LLC or
put it on PATH.
"""
from dataclasses import replace
from functools import partial
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock

import native_report
import region_fixtures as fx
import families
import legal_mir
import region_graph
import region_semantics
from explicit_semantics import Semantics
import region_vector_ops
import test_vector
import test_vector_ops
import vector_cases
import vector_flow_cases
import vector_ops_cases
from vector_passes import (CHANGED_UPSTREAM, COMBINER, INPUT, LEGALIZER, PIN, POSTLEGALIZER, RUNS, SAME, UPSTREAM, UPSTREAM_CASES, UPSTREAM_PATH, VARIANTS,
                           differences, functions_of, lanes, variant, wrong)
from flag_cases import PROVED, REFUTED
from slots import each
from test_flags import AXIOMS
from test_region_report import environment, replay
from test_regions import gmir
from test_vector import entry_types, flat, function_of, graph, lanes_of, machine_errors
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

LLC = os.environ.get("GMIR_LLC") or shutil.which("llc")
TRAP = test_vector_ops.TRAP


def run(lines, inputs, coins=()):
    """Execute one function. `coins` has the unspecified values, in the order of their use."""
    blocks, here, coins = {}, "bb.0", iter(coins)
    for s in (x.strip() for x in lines):
        if re.fullmatch(r"bb\.\d+:", s):
            here = s[:-1]
        elif s and not s.startswith(("successors", "liveins")):
            blocks.setdefault(here, []).append(s)
    regs, types, came, here = dict(inputs), {}, None, "bb.0"
    for _ in range(100):
        jump, phis = None, {}
        for s in blocks[here]:
            if "G_PHI" not in s:  # All PHIs of a block read the values from before it.
                regs.update(phis)
                phis = {}
            if s.startswith(("S_ENDPGM", "SI_RETURN")):
                # The position is the name of an output: the two sides can number a virtual register differently.
                return dict(enumerate(regs[x] for x in re.findall(r"implicit ([$%]\w+)", s)))
            if s.startswith("G_BR"):
                if s.startswith("G_BRCOND"):
                    condition = regs[re.search(r"%\d+", s)[0]]
                    if condition is None:
                        return TRAP
                    if not condition:
                        continue
                jump = re.search(r"%(bb\.\d+)", s)[1]
                break
            left, _, code = s.partition(" = ")
            names = re.findall(r"%\d+|\$\w+", code)
            *flags, op = re.match(r"(?:[a-z]+ )*(?:G_[A-Z_]+|COPY)", code)[0].split()
            if left[0] == "$":
                regs[left] = regs[names[0]]
                continue
            places, to = zip(*re.findall(r"(%\d+):\w+\(([^)]*)\)", left))
            types.update(zip(places, to))
            n, w = lanes_of(to[0])
            if op == "G_PHI":
                phis[places[0]] = regs[next(v for v, b in re.findall(r"(%\d+)(?:\([^)]*\))?, %(bb\.\d+)", code) if b == came)]
                continue
            args = [regs[x] for x in names]
            if op == "COPY":
                found = args
            elif op == "G_CONSTANT":
                found = [int(code.split()[-1]) % (1 << w)]
            elif op == "G_FREEZE":
                rows = [next(coins) if x is None else x for x in flat(args[0])]
                found = [rows if n else rows[0]]
            elif op == "G_MERGE_VALUES":
                found = test_vector_ops.gather(test_vector_ops.spread(args, lanes_of(types[names[0]])[1]), w)
            elif "_VECTOR" in op:
                numbers = [int(x) for x in re.findall(r", (-?\d+)(?=,|$)", code)]
                found = [test_vector.vector_op(op, to[0], args, numbers, test_vector.split_mask(code))]
            else:
                key = op + ":" + re.search(r"intpred\((\w+)\)", code)[1] if op == "G_ICMP" else op
                found = test_vector_ops.operation(key, flags, to, args, [types[x] for x in names])
            if TRAP in found:
                return TRAP
            regs.update(zip(places, found, strict=True))
        came, here = here, jump
    raise AssertionError("the reference needs a terminating program")


def allowed(source, target, inputs):
    """A split target may choose distinct bits. A shared source has equal lanes."""
    return test_vector.allowed(run(source, inputs, (0, 0)), run(target, inputs, (0, 1)))


class Expectations(unittest.TestCase):
    def test_each_expectation_agrees_with_langref(self):
        for name, (source, target, expected) in vector_flow_cases.build().items():
            given = test_vector.marked_entry(entry_types(source, target))
            if name.startswith(("fact", "both")):
                # Bit eight distinguishes the masks of the two lanes.
                given["$vgpr4_vgpr5"] = [256, 256 if name != "fact_phi_other_lane" else 64]
            if name in ("fact_phi_one_arm", "fact_phi_other_lane", "both_split_choice", "index_too_large"):
                given["$vgpr2"] = 4  # First index past the end, or the false edge.
            if "split" in name:
                given["$vgpr12"] = 1
            with self.subTest(name):
                self.assertEqual(allowed(source, target, given), expected != REFUTED, given)

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_pairs_are_legal_machine_code(self):
        for side in (0, 1):
            code, found, text = machine_errors({n: c[side] for n, c in vector_flow_cases.build().items()})
            self.assertEqual((code, found), (0, []), text)
        # The check has an effect: a COPY of 2 bits from a register of 32 bits is illegal.
        self.assertTrue(machine_errors({"f": ["bb.0:", "liveins: $vgpr0", "%0:_(i2) = COPY $vgpr0", "S_ENDPGM 0, implicit %0(i2)"]})[1])

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_the_forms_without_a_meaning(self):
        """27C19: MachineVerifier accepts each legal form, and it rejects each illegal one because of the form."""
        for name, (*sides, error) in vector_flow_cases.outside().items():
            for lines in sides:
                with self.subTest(name):
                    code, found, text = machine_errors({"f": lines})
                    self.assertEqual((bool(code), set(found)), (error is not None, {error} - {None}), text)

    def test_the_product_and_the_verifier_get_one_text(self):
        """Each function declares the registers that it reads, for itself and in its entry block."""
        for test in (test_vector.Production, test_vector_ops.Production, Production):
            self.assertIs(test.MODULE, legal_mir.declared)
        text = legal_mir.declared({"f": ["bb.0:", "successors: %bb.1", "%0:_(<2 x i32>) = COPY $vgpr2_vgpr3", "$vgpr0 = COPY $vgpr5", "bb.1:",
                                         "S_ENDPGM 0, implicit $vgpr0"], "g": ["S_ENDPGM 0"]})
        self.assertIn("liveins:\n  - { reg: '$vgpr2' }\n  - { reg: '$vgpr3' }\n  - { reg: '$vgpr5' }\nbody:", text)
        self.assertIn("    successors: %bb.1\n    liveins: $vgpr2, $vgpr3, $vgpr5\n", text)
        self.assertEqual(text.count("liveins:         []\n"), 1)

    def test_a_split_choice_is_right_for_each_lane_alone(self):
        """27C17: the mutant breaks only the correlation of the lanes. The shift produces poison, so the choice is free."""
        source, target, _ = vector_flow_cases.build()["choice_split"]
        given = {r: None if lanes_of(t)[0] is None else [None] * lanes_of(t)[0] for r, t in entry_types(source, target).items()}
        for bound in (0, 9):  # Each arm.
            entry = given | {"$vgpr2": bound, "$vgpr12": 1}
            def lanes(lines, coins):
                return next(iter(run(lines, entry, coins).values()))
            zero, one = lanes(source, (0,)), lanes(source, (1,))
            split = lanes(target, (0, 1))
            self.assertEqual(split, [zero[0], one[1]])
            self.assertNotEqual(*split)


class Scalar(unittest.TestCase):
    """27C20: a lane has the scalar rule, so there is no second rule to change."""

    def test_each_lane_instruction_is_the_scalar_instruction(self):
        seen = set()
        for types, code, to in test_vector_ops.lane_forms():
            if lanes_of(to)[0] != 3 or any(lanes_of(t)[0] is None for t in types):
                continue
            wide, narrow = (self.instructions([self.element(t, k) for t in types], code, self.element(to, k)) for k in (True, False))
            with self.subTest(code=code, types=types):
                self.assertEqual(len(narrow), 1)
                self.assertEqual(wide, narrow * 3)
            seen.add(re.search(r"G_[A-Z_]+", code)[0])
        self.assertGreater(len(seen), 40)

    @staticmethod
    def element(ty, keep):
        return ty if keep else f"i{lanes_of(ty)[1]}"

    @staticmethod
    def instructions(types, code, to):
        """The key, the flags and the types of each instruction of the operation. The opcode is the only owner of the meaning."""
        return [(i["opKey"], i["flags"], i["defs"], [r["type"] for r in i["reads"]], i["effects"])
                for i in graph(function_of(types, code, to))["instrs"] if i["defs"] and i["opKey"] != "COPY"]

    def test_a_scalar_change_reaches_the_vector(self):
        """Change the scalar rule of G_SMIN in the executor. The lanes of a vector follow."""
        code = function_of(["<2 x i8>", "<2 x i8>"], "G_SMIN %o0, %o1", "<2 x i8>")

        def results():
            region_semantics.function.cache_clear()
            keys = [(i["opKey"], tuple(i["flags"]), tuple(r["type"] for r in i["reads"]), tuple(i["defs"]))
                    for i in graph(code)["instrs"] if i["opKey"] == "G_SMIN"]
            return [Semantics.function(*k)(0x80, 1) for k in keys]

        changed = replace(families.OPERATIONS["G_SMIN"], run=families.OPERATIONS["G_UMIN"].run)
        self.addCleanup(region_semantics.function.cache_clear)
        self.assertEqual(results(), [(0x80,)] * 2)
        with mock.patch.dict(families.OPERATIONS, G_SMIN=changed):
            self.assertEqual(results(), [(1,)] * 2)

    def test_no_rule_has_a_vector_type(self):
        """The operations of the function model are scalar. Only the importer knows a vector."""
        names = set(region_graph.opcode_table()["operations"])
        self.assertFalse({n for n in names if "VECTOR" in n or "VECREDUCE" in n})
        self.assertLessEqual({"G_ADD", "G_SELECT", "G_LSHR"}, names & region_vector_ops.LANEWISE)


class Meaning(unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionVectors.lean, and its theorems use the standard axioms only."""
        source = (fx.ROOT / "tests/RegionVectors.lean").read_text()
        output = test_vector.lean(source.replace("import GMIR\n", "", 1))
        named = re.findall(r"^#print axioms (\S+)$", source, re.M)
        self.assertGreater(len(named), 20)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, set(AXIOMS), name)


class Provenance(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("LLVM_SRC"), "set LLVM_SRC to a checkout of LLVM that has the model pin")
    def test_the_upstream_input_is_the_file_of_the_pin(self):
        done = subprocess.run(["git", "-C", os.environ["LLVM_SRC"], "show", f"{PIN}:{UPSTREAM_PATH}"], capture_output=True)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(done.stdout, UPSTREAM.read_bytes())


class Index(unittest.TestCase):
    def test_each_acceptance_case_has_its_pairs(self):
        """The table of vector-flow.md: each name is a pair with this expectation, or a test."""
        cases = {n: c[2] for m in (vector_cases, vector_ops_cases, vector_flow_cases) for n, c in m.build().items()}
        tests = {n for m in (test_vector, test_vector_ops) for c in vars(m).values() if isinstance(c, type) for n in dir(c)}
        tests |= {n for c in (Production, Passes, Scalar) for n in dir(c)}
        text = (fx.ROOT / "docs/phase27/vector-flow.md").read_text()
        rows = re.findall(r"^\| (27C\d\d) \| (.*?) \| (.*?) \| .*\|$", text, re.M)
        self.assertEqual([r[0] for r in rows], [f"27C{k:02}" for k in range(1, 21)])
        for case, *cells in rows:
            for expected, cell in zip((PROVED, REFUTED), cells):
                names = re.findall("`([^`]+)`", cell)
                self.assertTrue(names, case)
                for name in names:
                    with self.subTest(case=case, name=name):
                        if name.startswith("test_"):
                            self.assertIn(name, tests)
                        else:
                            self.assertTrue([n for n, x in cases.items() if fnmatch.fnmatchcase(n, name) and x == expected])


@real_library_check
class Production(test_vector.Production):
    CASES = vector_flow_cases
    SHARDS = 4

    def test_the_verdicts_agree_with_langref(self):
        """The input of each refutation is a counterexample in the interpreter too, for every choice of the source."""
        for name, (source, target, expected) in self.cases.items():
            if expected == REFUTED:
                with self.subTest(name):
                    self.assertFalse(allowed(source, target, self.given(name, entry_types(source, target))))

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_facts_are_lanes_of_another_block(self):
        """27C17: the function theorem uses a fact of the old program about a register of one lane."""
        for name in ("fact_arm", "fact_phi"):
            with self.subTest(name):
                doc = json.loads((self.evidence(name) / "composition.json").read_bytes())
                self.assertTrue(any(s.get("context") for b in doc["blocks"] for s in b["steps"]))
                self.assertTrue(any(doc["facts"]))
        # The PHI of the vector has one PHI for each lane. Each fact has a reason for each edge.
        joins = json.loads((self.evidence("fact_phi") / "composition.json").read_bytes())["joins"]
        reasons = {}
        for row in joins:
            reasons.setdefault(json.dumps(row["fact"]), set()).add(row["from"])
        self.assertEqual({tuple(sorted(x)) for x in reasons.values()}, {(1, 2)})

    def test_the_choice_is_in_the_theorem(self):
        """27C17: one choice of the function model gives both lanes, in the block before the branch."""
        for name, count in (("choice_shared", 1), ("choice_split", 1)):
            old = json.loads((self.evidence(name) / "graph.old.json").read_bytes())
            sites = [i for i in old["instrs"] if i["opKey"] == "G_FREEZE"]
            self.assertEqual((len(sites), {i["block"] if "block" in i else i["id"].split("/")[0] for i in sites}), (count, {"bb.0"}))
        self.assertEqual(self.rows["choice_shared"]["function"]["status"], PROVED)

    def test_a_fact_and_a_choice_are_in_one_theorem(self):
        """The function theorem keeps the facts of block 0 over the choice sites of this block."""
        path = self.evidence("both_fact_and_choice")
        doc, old = (json.loads((path / name).read_bytes()) for name in ("composition.json", "graph.old.json"))
        self.assertTrue(any(doc["facts"]))
        self.assertTrue(doc["contexts"])
        self.assertTrue(any(i["opKey"] == "G_FREEZE" for i in old["instrs"]))
        self.assertEqual(self.rows["both_fact_and_choice"]["function"]["status"], PROVED)

    def test_forms_outside_the_model(self):
        """27C19: the same function with a form of the model has a proof, so the form is the reason of each refusal.

        The memory model of Phase 2.8 gives the ordinary vector load a meaning. The volatile load stays outside.
        """
        cases = vector_flow_cases.outside()
        # Floating-point lanes are modeled. Both sides keep the same G_FADD.
        controls = {n: cases.pop(n) for n in vector_flow_cases.CONTROLS}
        out, found = self.diff("supported", controls)
        self.assertEqual({n: (r["status"], r["scope"]) for n, r in found.items()}, dict.fromkeys(controls, (PROVED, "Function")))
        path, = out.glob("evidence/*-supported_load")
        self.assertTrue((path / "memory.json").is_file())
        floating, = out.glob("evidence/*-float_lanes")
        self.assertEqual(list(test_vector.answers([path, floating])), ["ACCEPTED", "ACCEPTED"])
        rows = self.unclaimed(cases)
        for name, (*_, error) in cases.items():
            with self.subTest(name):
                illegal = error is not None and name != "step"      # The product knows no G_STEP_VECTOR at all.
                self.assertEqual(rows[name]["status"], "INVALID_INPUT" if illegal else "UNSUPPORTED", rows[name]["reason"])
        self.assertEqual({n: rows[n]["reason"] for n in ("volatile", "scalable")},
                         dict(volatile="volatile-effect", scalable="unmodeled-type"))

    # These need compositions and pairs of vector_cases.py.
    test_an_order_is_checked = None
    test_equal_outputs_are_checked = None
    test_the_counterexamples = None
    test_pairs_without_a_claim = None


@unittest.skipUnless(LLC, "set GMIR_LLC or put llc on PATH")
@real_library_check
class Passes(unittest.TestCase):
    """27C18: `gmir pass` runs both passes and checks their changes. Nothing in the evidence comes from this file."""
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        for name, source in (("raw", INPUT), ("raw-upstream", UPSTREAM)):
            cls.command(cls.root / name, "pass", source, "--llc", LLC, "--diff-only")

        def changed(k):
            """The snapshots of llc with the changes of VARIANTS in the functions of one run."""
            sides = [cls.root / f"changed-{k}-{side}.mir" for side in ("base", "head")]
            for path, text in zip(sides, variant(k, *cls.captured(k))):
                path.write_text(text)
            return cls.finish(cls.root / f"wrong-{k}", "diff", *sides, "--forward")["functions"]
        cls.runs, (cls.upstream,), *found = each(lambda job: job(), (
            lambda: cls.finish(cls.root / "out", "pass", INPUT, "--llc", LLC)["runs"],
            lambda: cls.finish(cls.root / "out-upstream", "pass", UPSTREAM, "--llc", LLC)["runs"],
            *(partial(changed, k) for k in (LEGALIZER, COMBINER, POSTLEGALIZER))))
        cls.wrong = {n: r for x in found for n, r in x.items()}

    @classmethod
    def captured(cls, k):
        """The two snapshots of one run of llc."""
        folder, number = ("raw-upstream", 0) if k == POSTLEGALIZER else ("raw", k)
        return [(cls.root / folder / f"{number}-{side}.mir").read_text() for side in ("base", "head")]

    @staticmethod
    def command(out, *args):
        shot = gmir(*args, "--output", out, env=environment({}))
        if shot.returncode:
            raise AssertionError(shot.stdout + shot.stderr)

    @classmethod
    def finish(cls, out, *args):
        cls.command(out, *args)
        code, _, err = replay(out)
        if code:
            raise AssertionError(err)
        return json.loads((out / "report.json").read_text())

    def path(self, name, out, run=None):
        """The evidence of one function. A function has evidence in each run."""
        found = sorted((self.root / out).glob(f"evidence/*-{name}"))
        if run is None:
            path, = found
            return path
        cut = self.runs[run]["cut"]
        path, = [p for p in found if json.loads((p / "capture.json").read_text()).get("cut", cut) == cut]
        return path

    def test_the_passes_are_proved(self):
        """All lanes are observed. A function without a change has no row with a verdict."""
        for k, run in enumerate(self.runs):
            for name, row in run["functions"].items():
                with self.subTest(run=k, name=name):
                    if row["status"] != "NO_GMIR_CHANGE":
                        self.assertEqual((row["status"], row["scope"]), (PROVED, "Function"), row)
        for name, (k, *_) in VARIANTS.items():
            run = self.upstream if k == POSTLEGALIZER else self.runs[k]
            self.assertEqual(run["functions"][name]["status"], PROVED, name)
        unchanged = sorted(n for n, status in UPSTREAM_CASES.items() if status == SAME)
        self.assertEqual(self.upstream["unchangedFunctions"], unchanged)
        self.assertEqual({n: row["status"] for n, row in self.upstream["functions"].items()},
                         {n: status for n, status in UPSTREAM_CASES.items() if status != SAME})

    def test_only_the_result_of_the_upstream_case_is_changed(self):
        """27C18: the old side is the capture of the untouched LLVM test. MachineVerifier accepts both sides of each variant."""
        self.assertEqual({where for _, where, *_ in CHANGED_UPSTREAM.values()}, {"head"})
        for name, (k, *_) in VARIANTS.items():
            sides = [(self.root / f"changed-{k}-{side}.mir").read_text() for side in ("base", "head")]
            with self.subTest(name):
                self.assertEqual([*differences(name, self.captured(k), sides)], [])
                self.assertTrue([*differences(name, self.captured(k), sides[::-1])])
                # The module part counts too: another byte order gives the lanes another meaning.
                other = [x.replace('target datalayout = "e-', 'target datalayout = "E-') for x in sides]
                self.assertTrue(all(a != b for a, b in zip(sides, other, strict=True)))
                self.assertEqual(len([*differences(name, self.captured(k), other)]), 2)
        for path in self.root.glob("changed-*.mir"):
            self.assertIsNone(legal_mir.errors(LLC, path.read_text()), path.name)

    def test_the_combiner_uses_facts_of_lanes(self):
        """The combiner removes a mask of a vector because of another block. Free inputs refute the region of the PHI."""
        row = self.runs[COMBINER]["functions"]["masked_join"]
        self.assertIn(("REGION_REFUTED", PROVED), [(x["status"], x.get("context")) for x in row["regions"]])

    def test_one_wrong_lane_is_refuted(self):
        """The witness of each mutant, with all observed lanes in the interpreter. Exactly the changed lane is wrong."""
        self.assertEqual(set(self.wrong), set(VARIANTS))
        for name, (k, *_, changed) in VARIANTS.items():
            with self.subTest(name):
                row = self.wrong[name]
                self.assertEqual((row["status"], row["scope"]), (REFUTED, "Function"), row)
                sides = [functions_of((self.root / f"changed-{k}-{side}.mir").read_text())[name] for side in ("base", "head")]
                old, new = lanes(sides, row["function"]["inputs"])
                self.assertEqual(wrong(old, new), changed, (row["function"]["inputs"], old, new))

    def test_the_evidence_names_the_compiler(self):
        """The snapshots come from one run of the real pass. No file was changed by hand."""
        self.assertEqual([x["cut"] for x in self.runs], RUNS)
        digest = hashlib.sha256(Path(LLC).resolve().read_bytes()).hexdigest()
        paths = [*(self.root / "out").glob("evidence/*-masked_join"), *(self.root / "out").glob("evidence/*-add_lanes")]
        self.assertTrue(paths)
        for path in paths:
            capture = json.loads((path / "capture.json").read_text())
            self.assertEqual((capture["source"], capture["pairCheck"]["status"]), ("paired-replay", "pass"), capture["pairCheck"])
            self.assertEqual(capture["captureCompiler"]["sha256"], digest)


if __name__ == "__main__":
    unittest.main()
