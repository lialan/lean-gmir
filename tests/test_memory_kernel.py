"""Real AMDGPU functions whose only output is memory (28D11).

Each fixture is the output of one run of LLVM's AMDGPUPreLegalizerCombiner, and nothing in it was changed.

* `Kernel`: `shuffle_vector_to_copy`, from the test of the pass, loads a vector from local memory (space 3), selects one element
  and stores it. The pass loads only this element.
* `Compute`: load, arithmetic and store in global memory (space 1). LLVM made the functions from the IR in `input.ll`.

The claims are about one execution context and sequential memory. They say nothing about other waves that use the same memory.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

# This import gives the path of the product modules.
import region_fixtures as fx
import region_graph
import region_memory
import region_unread
from region_program import Rejected
from test_memory import JOBS
from test_historical_loads import expected_output, same_output
from test_region_report import environment, replay
from test_regions import gmir

FIXTURE = fx.ROOT / "tests/gmir/fixtures/memory-only-kernel"
NAME = "shuffle_vector_to_copy"
# One change in the output of the pass: (old text, new text, end of the new function).
MUTANTS = {
    # The element 5 and not the element 4 of the vector.
    "value": ("G_CONSTANT i32 8", "G_CONSTANT i32 10", "returns"),
    # The store goes to the address of the load.
    "address": ("G_STORE %5(s16), %1(p3)", "G_STORE %5(s16), %0(p3)", "returns"),
    # The complete element and the two bytes behind it.
    "alignment": ("(store (s16), addrspace 3)", "(store (s16), align 8, addrspace 3)", "undefined")}


def function(text):
    start = text.index(f"\nname:            {NAME}\n")
    return start, text.index("\n...\n", start)


@fx.real_library_check
class Kernel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.source = {n: (FIXTURE / f).read_text() for n, f in (("before", "before.mir"), ("after", "after.mir"), ("log", "pass.log"))}
        directory = fx.offline(cls.root / "in", dict(base=cls.source), name="amdgpu-prelegalizer-combiner")
        cls.rows = {None: cls.report(gmir("offline", directory, "--output", cls.root / "out", "--no-cache", env=environment({})),
                                     cls.root / "out")["runs"][0]["functions"]}
        cls.answers = {None: cls.accepted(cls.root / "out")}
        start, end = function(cls.source["after"])
        for name, (old, new, _) in MUTANTS.items():
            text = cls.source["after"]
            assert text[start:end].count(old) == 1, name
            (cls.root / f"{name}.mir").write_text(text[:start] + text[start:end].replace(old, new) + text[end:])
            out = cls.root / name
            cls.rows[name] = cls.report(gmir("diff", FIXTURE / "before.mir", cls.root / f"{name}.mir", "--forward", "--output", out,
                                             env=environment({})), out)["functions"]
            cls.answers[name] = cls.accepted(out)

    @staticmethod
    def report(run, out):
        if run.returncode:
            raise AssertionError(run.stdout + run.stderr)
        return json.loads((out / "report.json").read_text())

    @staticmethod
    def accepted(out):
        code, answer, err = replay(out)
        if code:
            raise AssertionError(err)
        return {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in answer["manifests"]}

    def test_the_provenance_is_complete(self):
        doc = json.loads((FIXTURE / "provenance.json").read_text())
        self.assertEqual(set(doc["files"]), {p.name for p in FIXTURE.iterdir()} - {"provenance.json"})
        for name, row in doc["files"].items():
            self.assertEqual(hashlib.sha256((FIXTURE / name).read_bytes()).hexdigest(), row["sha256"], name)
        # The capture does not name its compiler, so the fixture says only what its output shows.
        self.assertEqual((doc["compiler"]["sourceCommit"], doc["compiler"]["behavior"]), (None, doc["testCommit"]))
        self.assertIn("# RUN: " + doc["run"], (FIXTURE / "input.mir").read_text().replace(" -verify-machineinstrs", ""))

    def test_the_compiler_output_is_what_the_llvm_test_expects(self):
        patterns = expected_output((FIXTURE / "input.mir").read_text())[NAME]
        body = [x["text"].strip() for x in region_graph.read_functions(self.source["after"])[NAME]["body"] if x["text"].strip()]
        self.assertTrue(same_output(patterns, body), (patterns, body))

    def test_the_only_output_is_memory(self):
        contract = json.loads((self.path() / "contract.json").read_bytes())
        self.assertEqual((contract["observations"], contract["memory"]["spaces"]), ([], [3]))
        self.assertEqual({k: contract["memory"][k] for k in region_memory.MODEL}, region_memory.MODEL)
        # The run names the triple and no processor. The contract says so, and the claim does not depend on the processor.
        self.assertEqual((contract["target"]["status"], contract["target"]["differs"], contract["target"]["statements"]),
                         ("open", [], "target-independent"))
        self.assertIn("amdgpu9.00-amd-amdhsa", json.loads((FIXTURE / "provenance.json").read_text())["run"])

    def path(self, name="out"):
        found, = (self.root / name).glob(f"**/evidence/*-{NAME}")
        return found

    def test_the_operands_of_the_compiler_are_the_effects(self):
        """Load, selection and store, with the size, the alignment and the space of each memory operand."""
        effects = {}
        for side in ("old", "new"):
            graph = json.loads((self.path() / f"graph.{side}.json").read_bytes())
            effects[side] = [(e["kind"], e["place"][1], e["size"], e["align"]) for e in region_memory.effects(graph).values()]
        self.assertEqual(effects["new"], [("load", 3, 2, 2), ("store", 3, 2, 2)])
        # The complete vector is the first access. It has the permission and the alignment of the instruction.
        self.assertEqual((effects["old"][0], effects["old"][-1]), (("load", 3, 16, 8), ("store", 3, 2, 2)))

    def test_the_pass_is_proved_and_replayed(self):
        row, found = self.rows[None][NAME], self.answers[None][NAME]
        self.assertEqual((row["status"], row["scope"], row["basis"], row["captureSource"]),
                         ("PROVED", "Function", "function-theorem", "paired-replay"), row)
        self.assertEqual((found["status"], found["claim"]["status"]), ("ACCEPTED", "PROVED"))
        self.assertEqual(set(row["function"]["axioms"]), {"propext", "Classical.choice", "Quot.sound"})

    def test_a_choice_with_a_reader_is_not_removed(self):
        """The source has a choice of 128 bits without a reader. Another list of registers is refused by the kernel."""
        path = self.path("value")
        graphs, made, doc = {s: json.loads((path / f"graph.{s}.json").read_bytes()) for s in ("old", "new")}, *(
            json.loads((path / f"{n}.json").read_bytes()) for n in ("contract", "refutation"))
        blocks = region_memory.programs(graphs, made)[0]["old"].blocks
        idle = region_unread.unread(blocks)
        # The vector is one choice for each of its 8 lanes.
        self.assertEqual([i[:2] for i in blocks[0][0] if i[0] == "pick"], [("pick", 16)] * 8)
        self.assertEqual(len(idle), 8)
        stored = [i[1]["reg"] for i in blocks[0][0] if i[0] == "access" and i[1]["kind"] == "store"]
        self.assertFalse(set(stored) & set(idle))
        with patch.object(region_unread, "unread", lambda _: [*idle, *stored]), self.assertRaisesRegex(Rejected, "did not confirm"):
            region_memory.check_refutation(graphs, doc["inputs"], doc["ends"], doc["memory"], made)

    def test_each_mutant_is_refuted_and_replayed(self):
        for name, (_, _, end) in MUTANTS.items():
            with self.subTest(name):
                row, found = self.rows[name][NAME], self.answers[name][NAME]
                self.assertEqual((row["status"], row["scope"]), ("REFUTED", "Function"), row)
                self.assertEqual(row["function"]["ends"], dict(old="returns", new=end))
                self.assertEqual((found["status"], found["claim"]["status"]), ("ACCEPTED", "REFUTED"))


@fx.real_library_check
class Compute(unittest.TestCase):
    """`load_compute_store` stores `16 * byte + 3`, and the pass puts the extension into the load. `add_twice` stores `word + 7 + 9`,
    and the pass adds 16."""
    FIXTURE = fx.ROOT / "tests/gmir/fixtures/load-compute-store"
    FUNCTIONS = ("add_twice", "load_compute_store")
    # Changes in the output of the pass, one for each function. The expected verdict of each change is REFUTED.
    MUTANTS = dict(
        value=dict(load_compute_store=("G_CONSTANT i32 3", "G_CONSTANT i32 5"), add_twice=("G_CONSTANT i32 16", "G_CONSTANT i32 17")),
        address=dict(load_compute_store=("%0(p1) :: (store (i32) into %ir.dst", "%1(p1) :: (store (i32) into %ir.src"),
                     add_twice=("%0(p1) :: (store (i32) into %ir.dst", "%1(p1) :: (store (i32) into %ir.src")),
        extension=dict(load_compute_store=("G_ZEXTLOAD", "G_SEXTLOAD")))

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.source = {n: (cls.FIXTURE / f).read_text() for n, f in (("before", "before.mir"), ("after", "after.mir"), ("log", "pass.log"))}
        directory = fx.offline(cls.root / "in", dict(base=cls.source), name="amdgpu-prelegalizer-combiner")

        def one(name):
            out = cls.root / (name or "out")
            if name is None:
                run = gmir("offline", directory, "--output", out, "--no-cache", env=environment({}))
                return Kernel.report(run, out)["runs"][0]["functions"], Kernel.accepted(out)
            text = cls.source["after"]
            for function, (old, new) in cls.MUTANTS[name].items():
                start = text.index(f"\nname:            {function}\n")
                end = text.index("\n...\n", start)
                assert text[start:end].count(old) == 1, (name, function)
                text = text[:start] + text[start:end].replace(old, new) + text[end:]
            (cls.root / f"{name}.mir").write_text(text)
            run = gmir("diff", cls.FIXTURE / "before.mir", cls.root / f"{name}.mir", "--forward", "--output", out, env=environment({}))
            return Kernel.report(run, out)["functions"], Kernel.accepted(out)
        with ThreadPoolExecutor(JOBS) as pool:
            cls.found = dict(zip((None, *cls.MUTANTS), pool.map(one, (None, *cls.MUTANTS))))

    def test_the_provenance_is_complete(self):
        doc = json.loads((self.FIXTURE / "provenance.json").read_text())
        self.assertEqual(set(doc["files"]), {p.name for p in self.FIXTURE.iterdir()} - {"provenance.json"})
        for name, row in doc["files"].items():
            self.assertEqual(hashlib.sha256((self.FIXTURE / name).read_bytes()).hexdigest(), row["sha256"], name)
        self.assertRegex(doc["compiler"]["sha256"], "^[0-9a-f]{64}$")

    def test_the_effects_are_a_load_and_a_store_in_global_memory(self):
        for name, size in dict(load_compute_store=1, add_twice=4).items():
            path, = (self.root / "out").glob(f"**/evidence/*-{name}")
            contract = json.loads((path / "contract.json").read_bytes())
            self.assertEqual((contract["observations"], contract["memory"]["spaces"]), ([], [1]))
            self.assertEqual({k: contract["memory"][k] for k in region_memory.MODEL}, region_memory.MODEL)
            for side in ("old", "new"):
                graph = json.loads((path / f"graph.{side}.json").read_bytes())
                self.assertEqual([(e["kind"], e["place"], e["size"], e["align"]) for e in region_memory.effects(graph).values()],
                                 [("load", ("space", 1), size, size), ("store", ("space", 1), 4, 4)], (name, side))
                self.assertIn("G_ADD", [x["opKey"] for x in graph["instrs"]])

    def test_the_pass_is_proved_and_replayed(self):
        rows, answers = self.found[None]
        for name in self.FUNCTIONS:
            row, found = rows[name], answers[name]
            self.assertEqual((row["status"], row["scope"], row["basis"], row["captureSource"]),
                             ("PROVED", "Function", "function-theorem", "paired-replay"), row)
            self.assertEqual((found["status"], found["claim"]["status"]), ("ACCEPTED", "PROVED"))

    def test_each_mutant_is_refuted_and_replayed(self):
        for mutant, changed in self.MUTANTS.items():
            rows, answers = self.found[mutant]
            for name in self.FUNCTIONS:
                want = "REFUTED" if name in changed else "PROVED"
                with self.subTest((mutant, name)):
                    self.assertEqual((rows[name]["status"], rows[name]["scope"]), (want, "Function"), rows[name])
                    self.assertEqual((answers[name]["status"], answers[name]["claim"]["status"]), ("ACCEPTED", want))
                    if want == "REFUTED":
                        # Both sides return, so the difference is a byte of the memory.
                        self.assertEqual(rows[name]["function"]["ends"], dict(old="returns", new="returns"))


if __name__ == "__main__":
    unittest.main()
