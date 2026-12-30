"""The nine historical cases (28B11, 28B12) and the demonstration with a real ZEXTLOAD.

`Historical` runs each case and its mutant through `gmir diff` and strict replay. `Demonstration` starts from a frozen
compiler run: its provenance, the proofs, a mutant of one instruction, and the answer without the memory operand.
"""
import hashlib
import json
from pathlib import Path
import re
import tempfile
import unittest

import historical_cases
import native_report
import region_fixtures as fx
import region_graph
import region_memory
import test_memory_forms
import test_memory
from flag_cases import PROVED, REFUTED
from test_memory_forms import run
from test_region_report import environment, replay
from test_regions import gmir

CAPTURES = fx.ROOT / "tests/gmir/fixtures/historical-loads"
FIXTURE = fx.ROOT / "tests/gmir/fixtures/zextload-from-and"


def cases():
    found = {}
    for name, (_, old, new, wrong) in historical_cases.CASES.items():
        found[name] = old, new, PROVED
        # The rewrite of the pass, applied to the function with the smaller mask or width.
        found[name + "_mutant"] = wrong, new, REFUTED
    return found


def select(*ids):
    names = [n for i in ids for n in historical_cases.ID[i]]
    return {n: c for n, c in cases().items() if n.removesuffix("_mutant") in names}


class Historical(test_memory_forms.FormPairs, unittest.TestCase):
    """28B11 and 28B12. The expected result of each case is a proof, and that of each mutant is a refutation."""
    IDS = ("28B11", "28B12")
    SELECT = staticmethod(select)

    def test_the_operand_of_the_old_counterexample_is_impossible(self):
        """An earlier tool gave 0xffffffff to the changed operation. No byte in memory gives this operand."""
        for name, (_, old, new, _) in historical_cases.CASES.items():
            mask = next((x for x in old if "G_AND" in x), None)
            if not mask:
                continue
            # Loading the all-ones byte still clears every bit above bit seven.
            regs = dict.fromkeys(("$vgpr0_vgpr1", "$vgpr2_vgpr3"), 0x1000) | {"$vgpr6": 0}
            state = test_memory.State(regs, {(0, 0x1000): 255}, {(0, 0x1000): 1})
            self.assertEqual(run(new, state, ())[0], 255, name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_proof_uses_the_facts_of_both_loads(self):
        """28B11: where the fact about the minimum and the maximum is used."""
        for name in ("remove_and_255_smin_zextload", "remove_and_255_smax_zextload", "sext_inreg_s32_select_sextload_from_1"):
            doc = json.loads((self.evidence(name) / "memory.json").read_bytes())
            rules = [s["rule"] for b in doc["blocks"] for s in b["steps"]]
            self.assertEqual(rules.count("load"), 2, (name, rules))
            self.assertIn("merge", rules, name)
            self.assertLess(rules.index("merge"), rules.index("known"), name)

    def test_the_bodies_are_those_of_the_compiler(self):
        for name, (file, old, new, _) in historical_cases.CASES.items():
            for side, body in (("before", old), ("after", new)):
                rows = region_graph.read_functions((CAPTURES / file / f"{side}.mir").read_text())[name]["body"]
                rows = [x["text"].strip() for x in rows]
                self.assertEqual(["bb.0:", *(x for x in rows if not x.startswith("bb."))], body, (name, side))


def expected_output(text):
    """The CHECK lines of the LLVM test, as {function: patterns}."""
    found, name = {}, None
    for line in text.splitlines():
        if m := re.match(r"\s*; (?:CHECK|GCN)(-LABEL|-NEXT|): (.*)", line):
            if m[1] == "-LABEL":
                name = m[2].removeprefix("name: ")
                found[name] = []
            else:
                found[name].append(m[2].strip())
    return found


def same_output(patterns, body):
    """The body of the function has exactly the lines that the test expects. The names of the registers can differ."""
    names, k = {}, 0
    body = [x for x in body if not x.startswith("bb.")]
    patterns = [x for x in patterns if x != "{{  $}}"]
    if len(body) != len(patterns):
        return False
    for pattern, line in zip(patterns, body):
        text, groups = "", []
        for part in re.split(r"(\[\[.*?\]\](?=[:(, ]|$))", pattern):
            if m := re.fullmatch(r"\[\[(\w+):(.*)\]\]", part):
                text += f"({m[2]})"
                groups.append(m[1])
            elif m := re.fullmatch(r"\[\[(\w+)\]\]", part):
                text += re.escape(names[m[1]])
            else:
                text += re.escape(part)
        m = re.fullmatch(text, line)
        if not m:
            return False
        names.update(zip(groups, m.groups()))
    return True


@fx.real_library_check
class Demonstration(unittest.TestCase):
    """A real ZEXTLOAD, from the memory operand to the theorem about the function."""
    # The changed functions of the compiler run. The two volatile loads have no verdict.
    PROOFS = ("zextload_from_inreg", "zext_inreg_8_zextload_s32", "zext_inreg_16_zextload_s32", "zext_inreg_8_zextload_s8",
              "zext_inreg_16_zextload_s16")
    GAPS = ("zext_inreg_8_zextload_s8_volatile", "zext_inreg_16_zextload_s16_volatile")
    SAME = ("zext_inreg_7_zextload_s32", "zext_inreg_9_zextload_s32")

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.source = {n: (FIXTURE / f).read_text() for n, f in (("before", "before.mir"), ("after", "after.mir"), ("log", "pass.log"))}
        run = gmir("offline", fx.offline(cls.root / "in", dict(base=cls.source)), "--output", cls.root / "out", "--no-cache",
                   env=environment({}))
        if run.returncode:
            raise AssertionError(run.stdout + run.stderr)
        report = json.loads((cls.root / "out/report.json").read_text())
        cls.rows = report["runs"][0]["functions"]
        code, cls.answer, err = replay(cls.root / "out")
        if code:
            raise AssertionError(err)

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_provenance_is_complete(self):
        doc = json.loads((FIXTURE / "provenance.json").read_text())
        self.assertEqual(set(doc["files"]), {p.name for p in FIXTURE.iterdir()} - {"provenance.json"})
        for name, row in doc["files"].items():
            self.assertEqual(hashlib.sha256((FIXTURE / name).read_bytes()).hexdigest(), row["sha256"], name)
        known = json.loads((fx.ROOT / "docs/phase26/coverage.json").read_text())
        compiler, keys = known["memory"]["compilers"]["historical"], ("version", "sourceRevision", "sha256")
        self.assertEqual({k: doc["compiler"][k] for k in keys}, {k: compiler[k] for k in keys})
        self.assertEqual(doc["testCommit"], known["modelPin"])
        # The digests of the capture before the edit are those that the frozen scope names.
        workload, = (w for w in known["memory"]["workloads"] if w["name"] == Path(doc["test"]).stem)
        self.assertEqual({w: doc["files"][w + ".mir"]["captured"] for w in ("before", "after")},
                         {w: workload["capture"][w] for w in ("before", "after")})
        self.assertIn("-run-pass=" + doc["passName"], doc["run"])
        self.assertIn("# RUN: " + doc["run"], (FIXTURE / "input.mir").read_text())

    def test_the_compiler_output_is_what_the_llvm_test_expects(self):
        """The CHECK lines of the test at the model pin describe the output of this older compiler."""
        expected = expected_output((FIXTURE / "input.mir").read_text())
        found = region_graph.read_functions(self.source["after"])
        self.assertEqual(set(expected), set(found))
        for name, patterns in expected.items():
            body = [x["text"].strip() for x in found[name]["body"] if x["text"].strip()]
            self.assertTrue(same_output(patterns, body), (name, patterns, body))
        self.assertFalse(same_output(expected["zext_inreg_8_zextload_s8"], [x["text"].strip() for x in found["zext_inreg_16_zextload_s16"]["body"]]))

    def test_the_pass_run_has_a_proof(self):
        self.assertEqual({*self.PROOFS, *self.GAPS, *self.SAME}, set(self.rows))
        for name in self.PROOFS:
            row = self.rows[name]
            self.assertEqual((row["status"], row["scope"], row["pairCheck"], row["captureSource"]),
                             ("PROVED", "Function", "pass", "paired-replay"), (name, row))
        for name in self.GAPS:
            row = self.rows[name]
            self.assertEqual(row["status"], "UNSUPPORTED", (name, row))
            self.assertIn("volatile-effect", (row.get("function") or {}).get("reason") or row["reason"], name)
        for name in self.SAME:
            self.assertEqual(self.rows[name]["status"], "NO_GMIR_CHANGE", name)
        found = {x["name"]: x for x in self.answer["manifests"]}
        for name in self.PROOFS:
            self.assertEqual((found[name]["status"], found[name]["claim"]["status"]), ("ACCEPTED", "PROVED"), name)

    @native_report.retired(native_report.DOCUMENTS)
    def test_from_the_memory_operand_to_the_theorem(self):
        """The evidence has each part of the chain: text, effect, fact, relation and theorem."""
        name = "zext_inreg_8_zextload_s32"
        path, = (self.root / "out").glob(f"**/evidence/*-{name}")
        sizes = {}
        for side in ("old", "new"):
            graph = json.loads((path / f"graph.{side}.json").read_bytes())
            effect, = region_memory.effects(graph).values()
            sizes[side] = effect["kind"], effect["size"], effect["align"], effect["extend"]
        self.assertEqual(sizes, dict(old=("load", 4, 4, "none"), new=("load", 1, 4, "zero")))
        doc = json.loads((path / "memory.json").read_bytes())
        rules = [s["rule"] for b in doc["blocks"] for s in b["steps"]]
        self.assertIn("narrow", rules)
        self.assertTrue(any(m["bits"] for m in doc["memories"]))
        self.assertEqual(set(self.rows[name]["function"]["axioms"]), {"propext", "Classical.choice", "Quot.sound"})


@fx.real_library_check
class Mutants(unittest.TestCase):
    """The same compiler run with one other instruction in four functions."""
    # Name: function, text in the output of the compiler, text of the mutant, end of the new function in the counterexample.
    # No old function here has high bits without a rule. A refutation runs the old side with each choice of these bits.
    REFUTED = {
        "sign": ("zext_inreg_8_zextload_s32", "G_ZEXTLOAD", "G_SEXTLOAD", "returns"),
        "size": ("zext_inreg_16_zextload_s32", "(load (s16), align 4", "(load (s8), align 4", "returns"),
        "alignment": ("zextload_from_inreg", "(load (s64), addrspace 1)", "(load (s64), align 16, addrspace 1)", "undefined")}
    # The operand is the premise about the size and the alignment. Without it, the tool does not guess.
    MISSING = "zext_inreg_8_zextload_s8", " :: (load (s8), addrspace 1)", ""

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root, after = Path(tmp.name), (FIXTURE / "after.mir").read_text()
        for function, old, new in (*(x[:3] for x in cls.REFUTED.values()), cls.MISSING):
            start = after.index(f"\nname:            {function}\n")
            end = after.index("\n...\n", start)
            assert after[start:end].count(old) == 1, function
            after = after[:start] + after[start:end].replace(old, new) + after[end:]
        (root / "after.mir").write_text(after)
        done = gmir("diff", FIXTURE / "before.mir", root / "after.mir", "--forward", "--output", root / "out", env=environment({}))
        native_report.completed(done)
        cls.rows = native_report.functions(root / "out")
        code, cls.answer, err = replay(root / "out")
        if code:
            raise AssertionError(err)

    def test_a_mutant_of_one_instruction_is_refuted(self):
        found = {x["name"]: x for x in self.answer["manifests"]}
        for name, (function, _, _, end) in self.REFUTED.items():
            with self.subTest(name):
                row = self.rows[function]
                self.assertEqual((row["status"], row["scope"]), ("REFUTED", "Function"), row)
                self.assertEqual(row["function"]["ends"], dict(old="returns", new=end))
                self.assertEqual((found[function]["status"], found[function]["claim"]["status"]), ("ACCEPTED", "REFUTED"))

    def test_without_the_memory_operand_there_is_no_verdict(self):
        row = self.rows[self.MISSING[0]]
        self.assertEqual(row["status"], "UNSUPPORTED", row)
        self.assertIn("missing-memory-operand", (row.get("function") or {}).get("reason") or row["reason"])


if __name__ == "__main__":
    unittest.main()
