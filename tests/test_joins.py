"""Facts across control flow, assertions, poison and a real combiner input (A01): acceptance cases 27A11 to 27A18.

`Expectations` compares the expectations of join_cases.py with the MIR interpreter of test_control.py. It uses nothing
of the pipeline and no Lean. `Meaning` makes Lean check tests/RegionJoins.lean, which also has the cases of 27A16.
`Production` runs the pairs through `gmir diff` and strict replay. `Combiner` runs the AMDGPU pre-legalizer combiner
on tests/codegen/context-facts.mir with `gmir pass`. It needs `llc`: set GMIR_LLC or put it on PATH.
"""
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import copy
import hashlib
import itertools
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile
import unittest

import join_cases
import region_asserts
import region_fixtures as fx
import region_joins
import region_program
import test_facts
import test_flags
from flag_cases import OPEN, PROVED, REFUTED
from mir import Invalid, assertion_size
from region_core.canon import RegionError, expand
from region_graph import check_operands
from test_control import AXIOMS, run
from test_flags import SAMPLES, TRAP, allowed, registers
from test_region_report import environment, replay
from test_regions import gmir

LLC = os.environ.get("GMIR_LLC") or shutil.which("llc")
INPUT = fx.ROOT / "tests/codegen/context-facts.mir"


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


def points():
    rng = random.Random(7)
    return [*itertools.product(SAMPLES, SAMPLES), *((x, y) for x in range(0, 256, 5) for y in range(0, 80, 3)),
            *((4, y) for y in range(20)), *((rng.getrandbits(32), rng.getrandbits(32)) for _ in range(200))]


def compare(name):
    """The number of points with an answer on both sides, and the points where the target is not allowed."""
    source, target = (lower(x) for x in join_cases.build()[name][:2])
    answers = [(p, run(source, registers(p)), run(target, registers(p))) for p in points()]
    known = [x for x in answers if None not in x[1:]]
    return len(known), [p for p, x, y in known if not allowed(x, y)]


class Expectations(unittest.TestCase):
    def test_each_expectation_agrees_with_langref(self):
        cases = {n: c[2] for n, c in join_cases.build().items()}
        with ProcessPoolExecutor(4) as pool:
            for (name, expected), (known, bad) in zip(cases.items(), pool.map(compare, cases), strict=True):
                with self.subTest(name):
                    self.assertGreater(known, 20)
                    self.assertEqual(bool(bad), expected in (REFUTED, OPEN), bad[:3])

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
        for w in (1, 8, 32, 64, 128):
            for n in {0, 1, 2, 3, 4, 6, 8, 12, (1 << w) // 2, 1 << w, 2 << w, 1 << 31, 1 << 62, (1 << 62) + 1, 1 << 63}:
                key = f"G_ASSERT_ALIGN:{n}"
                try:
                    assertion_size("G_ASSERT_ALIGN", w, str(n))
                    good = True
                except Invalid:
                    good = False
                with self.subTest(w=w, n=n):
                    self.assertEqual(region_asserts.legal(key, w), good)
                    if not good:
                        with self.assertRaises(Invalid):
                            check_operands(key, [f"i{w}"], [f"i{w}"])
                        continue
                    check_operands(key, [f"i{w}"], [f"i{w}"])
                    f = region_asserts.evaluate(key, w)
                    for x in {k * 4 % (1 << w) for k in range(9)} | {0, 1, 1 << (w - 1), (1 << w) - 1}:
                        self.assertEqual(f(x), None if x % n else x)


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionJoins.lean, and its theorems use the standard axioms only."""
        source = (fx.ROOT / "tests/RegionJoins.lean").read_text()
        output = "\n".join(self.lean(source.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", source, re.M)
        self.assertEqual(len(named), 16)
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
    # Each shard is two processes, and each process rechecks the library in the kernel once.
    SHARDS = 8
    UNDECIDED = (*test_flags.Pairs.UNDECIDED, "REGIONS_REFUTED")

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
        # The edge condition `x < 16` is in the reason of one edge only.
        rows = self.load("join_edge_and_mask")[0]["joins"]
        self.assertTrue(any(r["conds"] for r in rows) or any(r["defs"] for r in rows))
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

    def test_the_kernel_decides_the_reasons(self):
        """The same forged documents without the first checks of `Joins`, so that Lean gives the answer."""
        doc, graphs, jobs = self.load("loop_mask")
        latch, = (k for k, r in enumerate(doc["joins"]) if r["from"] == 2)
        forged = copy.deepcopy(doc)
        # The reason of the entry edge, which holds for zero, at the latch.
        forged["joins"][latch].update(certificate=None, defs=[], conds=[], base=[])
        forged["contexts"] = [x for x in forged["contexts"] if x["region"] != region_joins.name(latch)]
        self.assertRegex(self.reject(forged, graphs, jobs), "(?i)rfl|type mismatch|definitional|error")


@unittest.skipUnless(LLC, "set GMIR_LLC or put llc on PATH")
@fx.real_library_check
class Combiner(unittest.TestCase):
    """27A18: `gmir pass` runs the combiner and checks its change. Nothing in the evidence comes from this file."""
    USED = "byte_in_arm", "aligned_in_arm", "masked_join", "masked_loop"
    # One legal change of the code before the region, in both snapshots. The change of the combiner is then wrong.
    CHANGED = dict(byte_in_arm=("G_CONSTANT i32 24\n", "G_CONSTANT i32 23\n"),
                   aligned_in_arm=("G_ASSERT_ALIGN %0, 16\n", "G_ASSERT_ALIGN %0, 8\n"),
                   masked_join=("%6(i32), %bb.2\n", "%1(i32), %bb.2\n"),
                   masked_loop=("G_PHI %2(i32), %bb.0", "G_PHI %1(i32), %bb.0"))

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

        def changed():
            """The snapshots of llc with the changes of CHANGED. A run without proofs gives the snapshots."""
            shot = gmir("pass", INPUT, "--llc", LLC, "--diff-only", "--output", cls.root / "raw", env=environment({}))
            if shot.returncode:
                raise AssertionError(shot.stdout + shot.stderr)
            for side, name in (("base", "before.mir"), ("head", "after.mir")):
                head, *parts = re.split(r"(?m)^(?=---\nname: )", (cls.root / "raw" / f"0-{side}.mir").read_text())
                for k, part in enumerate(parts):
                    function = re.match(r"---\nname: +(\S+)", part)[1]
                    if function in cls.CHANGED:
                        old, new = cls.CHANGED[function]
                        if part.count(old) != 1:
                            raise AssertionError((function, side, old))
                        parts[k] = part.replace(old, new)
                (cls.root / name).write_text(head + "".join(parts))
            return finish(cls.root / "wrong", "diff", cls.root / "before.mir", cls.root / "after.mir", "--forward")
        with ThreadPoolExecutor(2) as pool:
            wrong = pool.submit(changed)
            report = finish(cls.root / "out", "pass", INPUT, "--llc", LLC)
            cls.wrong = wrong.result()["functions"]
        cls.result, = report["runs"]
        cls.rows = cls.result["functions"]

    def path(self, name, out="out"):
        path, = (self.root / out).glob(f"evidence/*-{name}")
        return path

    def test_the_change_is_proved_with_facts(self):
        """Free inputs refute the region. The facts of the unchanged code before it exclude these inputs."""
        for name in self.USED:
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row["scope"]), (PROVED, "Function"), row)
                self.assertIn("PROVED", [x.get("context") for x in row["regions"]])
                doc, graphs, jobs = evidence(self.path(name))
                self.assertEqual(region_program.check(doc, graphs, jobs)["theorem"], region_program.THEOREM)
                step, = [s for b in doc["blocks"] for s in b["steps"] if "context" in s]
                self.assertTrue(step["context"]["defs"])
                if name.endswith("_in_arm"):
                    continue  # The planner can take the definition into this region. It never takes a PHI of another block.
                region, = [x for x in row["regions"] if x["id"] == step["context"]["region"]]
                self.assertEqual((region["status"], region["context"]), ("REGION_REFUTED", "PROVED"))
                # The producer is unchanged code outside the region: the fact is about a PHI.
                self.assertIn("value", [x[0] for x in step["context"]["defs"]])
                record, = [x for x in json.loads((self.path(name) / "instances.json").read_text())["instances"]
                           if x["regionId"] == region["id"]]
                covered = expand(record["coveredIds"]["old"], len(graphs["old"]["instrs"]))
                self.assertNotIn("phi", [graphs["old"]["instrs"][i]["opKey"] for i in covered])
        # The facts of the join and of the loop have one reason for each edge.
        for name, blocks in dict(masked_join=[1, 2], masked_loop=[0, 1]).items():
            self.assertEqual(sorted({x["from"] for x in evidence(self.path(name))[0]["joins"]}), blocks)

    def test_an_inverted_branch_gives_no_wrong_verdict(self):
        """The aligner can pair two similar arms the wrong way. The change is correct, so it is never refuted."""
        self.assertNotEqual(self.rows["masked_join_inverted"]["status"], REFUTED)

    def test_the_combiner_keeps_a_mask_that_counts(self):
        text = (self.root / "out/0-head.mir").read_text()
        body = text[text.index("\nname:            byte_in_arm_wide"):].partition("\n...")[0]
        self.assertRegex(body, r"= G_AND %5, %4\n")
        self.assertEqual(self.rows["byte_in_arm_wide"]["status"], PROVED)

    def test_a_reachable_witness_refutes_the_change(self):
        for name in self.CHANGED:
            with self.subTest(name):
                row = self.wrong[name]
                self.assertEqual((row["status"], row["scope"]), (REFUTED, "Function"), row)

    def test_the_evidence_names_the_compiler(self):
        """The snapshots come from one run of the real pass. No file was changed by hand."""
        capture = json.loads((self.path("byte_in_arm") / "capture.json").read_text())
        self.assertEqual((capture["source"], capture["pairCheck"]["status"]), ("paired-replay", "pass"), capture["pairCheck"])
        self.assertEqual(self.result["cut"], "-run-pass=amdgpu-prelegalizer-combiner")
        self.assertEqual(capture["captureCompiler"]["sha256"], hashlib.sha256(Path(LLC).resolve().read_bytes()).hexdigest())


if __name__ == "__main__":
    unittest.main()
