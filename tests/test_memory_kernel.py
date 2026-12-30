"""Real AMDGPU functions whose only output is memory (28D11).

Each fixture is the output of one run of LLVM's AMDGPUPreLegalizerCombiner, and nothing in it was changed.

* `Kernel`: `shuffle_vector_to_copy`, from the test of the pass, loads a vector from local memory (space 3), selects one element
  and stores it. The pass loads only this element.
* `Compute`: load, arithmetic and store in global memory (space 1). LLVM made the functions from the IR in `input.ll`.

The claims are about one execution context and sequential memory. They say nothing about other waves that use the same memory.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

# This import gives the path of the product modules.
import native_report
import region_fixtures as fx
import region_graph
import region_memory
import region_unread
from region_program import Rejected
from slots import each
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


def changed_text(text, changes):
    """One replacement in each named function."""
    for name, (old, new) in changes.items():
        start = text.index(f"\nname:            {name}\n")
        end = text.index("\n...\n", start)
        assert text[start:end].count(old) == 1, name
        text = text[:start] + text[start:end].replace(old, new) + text[end:]
    return text


@fx.real_library_check
class Kernel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.source = {n: (FIXTURE / f).read_text() for n, f in (("before", "before.mir"), ("after", "after.mir"), ("log", "pass.log"))}
        directory = fx.offline(cls.root / "in", dict(base=cls.source), name="amdgpu-prelegalizer-combiner")

        def one(name):
            out = cls.root / (name or "out")
            if name is None:
                run = gmir("offline", directory, "--output", out, "--no-cache", env=environment({}))
                return cls.report(run, out)["runs"][0]["functions"], cls.accepted(out)
            run = gmir("diff", FIXTURE / "before.mir", cls.root / f"{name}.mir", "--forward", "--output", out, env=environment({}))
            return cls.report(run, out)["functions"], cls.accepted(out)
        for name, (old, new, _) in MUTANTS.items():
            (cls.root / f"{name}.mir").write_text(changed_text(cls.source["after"], {NAME: (old, new)}))
        names = None, *MUTANTS
        found = each(one, names)
        cls.rows, cls.answers = ({n: x[k] for n, x in zip(names, found)} for k in (0, 1))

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
        return {x["name"]: x for x in native_report.manifests(out, answer)}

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
        target = contract["targetCompatibility"]
        self.assertEqual((target["status"], target["differs"], target["statements"]),
                         ("open", [], "target-independent"))
        self.assertIn("amdgpu9.00-amd-amdhsa", json.loads((FIXTURE / "provenance.json").read_text())["run"])

    def path(self, name="out"):
        found, = (self.root / name).glob(f"**/evidence/*-{NAME}")
        return found

    @native_report.retired(native_report.DOCUMENTS)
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

    @native_report.retired(native_report.DOCUMENTS)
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


@unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
class Verifier(unittest.TestCase):
    def test_each_snapshot_and_each_mutant_is_valid_mir(self):
        def verify(text):
            with tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "input.mir"
                path.write_text(text)
                return subprocess.run([fx.LLC, "-run-pass=none", "-verify-machineinstrs", "-o", os.devnull, path], capture_output=True, text=True)
        texts = {}
        for folder, names, mutants in ((FIXTURE, (NAME,), {n: {NAME: x[:2]} for n, x in MUTANTS.items()}),
                                       (Compute.FIXTURE, Compute.FUNCTIONS, Compute.MUTANTS)):
            for side in ("before", "after"):
                texts[folder.name, side] = (folder / f"{side}.mir").read_text()
            for mutant, changed in mutants.items():
                texts[folder.name, mutant] = changed_text((folder / "after.mir").read_text(), changed)
        for key, text in texts.items():
            with self.subTest(key):
                run = verify(text)
                self.assertEqual(run.returncode, 0, run.stderr[:3000])
        # The tool really examines the function: without its memory operand the store is no legal instruction.
        text = texts[FIXTURE.name, "after"]
        self.assertIn(" :: (store (s16), addrspace 3)", text)
        run = verify(text.replace(" :: (store (s16), addrspace 3)", ""))
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("must have one mem operand", run.stderr)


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
            (cls.root / f"{name}.mir").write_text(changed_text(cls.source["after"], cls.MUTANTS[name]))
            run = gmir("diff", cls.FIXTURE / "before.mir", cls.root / f"{name}.mir", "--forward", "--output", out, env=environment({}))
            return Kernel.report(run, out)["functions"], Kernel.accepted(out)
        names = None, *cls.MUTANTS
        cls.found = dict(zip(names, each(one, names)))

    def test_the_provenance_is_complete(self):
        doc = json.loads((self.FIXTURE / "provenance.json").read_text())
        self.assertEqual(set(doc["files"]), {p.name for p in self.FIXTURE.iterdir()} - {"provenance.json"})
        for name, row in doc["files"].items():
            self.assertEqual(hashlib.sha256((self.FIXTURE / name).read_bytes()).hexdigest(), row["sha256"], name)
        self.assertRegex(doc["compiler"]["sha256"], "^[0-9a-f]{64}$")

    @native_report.retired(native_report.DOCUMENTS)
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


@fx.real_library_check
class NativeCompute(unittest.TestCase):
    def test_volatile_store_prefix(self):
        entry = ["%0:_(i32) = COPY $vgpr0", "%1:_(i32) = COPY $vgpr1",
                 "%2:_(p1) = COPY $vgpr2_vgpr3", "%3:_(p1) = G_IMPLICIT_DEF"]
        first = "G_STORE %0(i32), %3(p1) :: (volatile store (i32), addrspace 1)"
        second = "G_STORE %1(i32), %2(p1) :: (volatile store (i32), addrspace 1)"
        writes = [f"G_STORE %{i}(i32), %2(p1) :: (store (i32), addrspace 1)" for i in (4, 5)]
        prefix = entry + [first, second]
        old = ["%4:_(i32) = G_UDIV %0, %1", writes[0], "%5:_(i32) = G_UREM %0, %1", writes[1]]
        new = ["%4:_(i32), %5:_(i32) = G_UDIVREM %0, %1", *writes]
        escape = writes[1].replace("%2(", "%3(")
        pairs = {
            "same": (prefix + old, prefix + new),
            "reordered": (prefix + old, entry + [second, first] + new),
            "escaped": (prefix + old[:-1] + [escape], prefix + new[:-1] + [escape]),
            "wrong_tail": (prefix + old, prefix + new[:1] + writes[::-1]),
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for i, side in enumerate(("old.mir", "new.mir")):
                (root / side).write_text(fx.module({n: sides[i] for n, sides in pairs.items()}))
            run = gmir("diff", root / "old.mir", root / "new.mir", "--forward",
                       "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 6, run.stderr + run.stdout)
            rows = json.loads(run.stdout)["runs"][0]["functions"]
            self.assertEqual({n: r["status"] for n, r in rows.items()},
                             {"same": "PROVED", "reordered": "UNSUPPORTED",
                              "escaped": "UNSUPPORTED", "wrong_tail": "UNKNOWN"})
            row = rows["same"]
            self.assertEqual((row["scope"], row["theorem"]), ("Function", "programVerified"))
            self.assertEqual(row["composition"], "volatile-prefix/v1")
            self.assertEqual(row["memory"]["prefixLength"], len(prefix))
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            binding = out / f"binding-{row['index']}.json"
            task = json.loads(binding.read_text())
            events = task["volatilePrefix"]
            self.assertEqual([x["mnemonic"] for x in events[-2:]], ["G_STORE"] * 2)
            events[-2], events[-1] = events[-1], events[-2]
            binding.write_text(json.dumps(task))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_ordered_divrem_stores(self):
        def pair(op, ty, swap=False):
            inputs = ("$vgpr0", "$vgpr1") if ty == "i32" else ("$vgpr0_vgpr1", "$vgpr2_vgpr3")
            entry = [f"%0:_({ty}) = COPY {inputs[0]}", f"%1:_({ty}) = COPY {inputs[1]}",
                     "%2:_(p1) = COPY $vgpr4_vgpr5", "%3:_(p1) = COPY $vgpr6_vgpr7"]
            writes = [f"G_STORE %{i + 4}({ty}), %{i + 2}(p1) :: (store ({ty}), align 4, addrspace 1)"
                      for i in range(2)]
            before = entry + [f"%4:_({ty}) = G_{op}DIV %0, %1", writes[0],
                              f"%5:_({ty}) = G_{op}REM %0, %1", writes[1]]
            after = entry + [f"%4:_({ty}), %5:_({ty}) = G_{op}DIVREM %0, %1"]
            return before, after + (writes[::-1] if swap else writes)

        pairs = {"signed_lanes": pair("S", "<2 x i32>"), "unsigned": pair("U", "i32"),
                 "alias": pair("U", "i32", swap=True)}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            for k, side in enumerate(("before.mir", "after.mir")):
                (root / side).write_text(fx.module({n: sides[k] for n, sides in pairs.items()}))
            run = gmir("diff", root / "before.mir", root / "after.mir", "--forward",
                       "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 4, run.stderr + run.stdout)
            rows = json.loads(run.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for name, row in rows.items():
                self.assertEqual(row["status"], "REFUTED" if name == "alias" else "PROVED", row)
                self.assertEqual((row["scope"], row["theorem"]), ("Function", "programVerified"))
                self.assertEqual(row["memory"]["spaces"], [1])
            alias = rows["alias"]
            self.assertEqual(alias["ends"], {"old": "returns", "new": "returns"})
            self.assertIn([[0, 4], [0, 1]], alias["witness"][1])
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            binding = out / f"binding-{alias['index']}.json"
            task = json.loads(binding.read_text())
            self.assertEqual(task["storeFormat"], "OrderedStores/v1")
            code = task["effects"][1]["insts"]
            self.assertEqual([inst[3] for inst in code[-2:]], ["G_STORE", "G_STORE"])
            code[-2], code[-1] = code[-1], code[-2]
            binding.write_text(json.dumps(task))
            self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

    def test_load_compute_store(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        fixture = Compute.FIXTURE
        before = fixture / "before.mir"
        after = (fixture / "after.mir").read_text()
        saved = fx.offline(root / "in", dict(base=dict(before=before.read_text(), after=after,
                           log=(fixture / "pass.log").read_text())), name="amdgpu-prelegalizer-combiner")
        changes = {
            "value": {"add_twice": (4096, 144, 145), "load_compute_store": (4096, 3, 5)},
            "extension": {"load_compute_store": (4097, 8, 248)},
            "address": {"add_twice": (4100, 128, 144), "load_compute_store": (4100, 128, 3)},
        }

        def check(case):
            out = root / case
            if case == "original":
                args = ("offline", saved)
            else:
                right = root / f"{case}.mir"
                right.write_text(changed_text(after, Compute.MUTANTS[case]))
                args = ("diff", before, right, "--forward")
            run = gmir(*args, "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(run.returncode, 0 if case == "original" else 4, run.stderr)
            report = json.loads(run.stdout)
            self.assertEqual(report["engine"], "llvm-cpp")
            rows = report["runs"][0]["functions"]
            self.assertEqual(set(rows), set(Compute.FUNCTIONS))
            for name, row in rows.items():
                change = changes.get(case, {}).get(name)
                self.assertEqual(row["status"], "REFUTED" if change else "PROVED", row)
                self.assertEqual(row["scope"], "Function")
                self.assertEqual(row["memory"]["spaces"], [1])
                if change:
                    addr, old, new = change
                    self.assertEqual(row["ends"], {"old": "returns", "new": "returns"})
                    self.assertIn([[0, addr], [old, new]], row["witness"][1])
                binding = out / f"binding-{row['index']}.json"
                for stream in json.loads(binding.read_text())["effects"]:
                    load, = stream["loads"]
                    self.assertEqual(len(load[1]), 2)
                    width = 8 if name == "load_compute_store" else 32
                    self.assertEqual(load[3:], [width, 1, str(width // 8), 1, 64])
                    self.assertEqual(stream["insts"][-1][5:], ["4", 1])
                    self.assertEqual(stream["insts"][-1][3], "G_STORE")
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            if case == "original":
                task = json.loads(binding.read_text())
                task["effects"][1]["loads"][0][1].reverse()
                binding.write_text(json.dumps(task))
                self.assertNotEqual(gmir("replay", "--strict", "--evidence", out).returncode, 0)

        each(check, ["original", *Compute.MUTANTS])


if __name__ == "__main__":
    unittest.main()
