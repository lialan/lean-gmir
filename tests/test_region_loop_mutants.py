"""Six wrong versions of the real count-mask loop. None of them may be proved.

The source snapshot is the real `before.mir`. Each target is the real `after.mir` with one small
text edit. Each pair goes through `gmir diff --forward`, in the default mode and with `--total`,
and strict replay checks each output directory again.
"""
import json
import os
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
import region_program
import region_replay
from region_core.exec import run
from region_replay import project
from region_semantics import Semantics
from slots import each
from test_regions import gmir


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


PAIR = fx.ROOT / "tests/gmir/fixtures/24.0.0git/count-mask"
NAME = "count_mask"
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
TOTAL = "total_on_admissible_inputs"
MODES = {"default": (), "total": ("--total",)}
CONCLUSIONS = {"default": region_program.CONCLUSION, "total": TOTAL}
NOT_REFINES = "¬ GMIR.Program.RefinesOn Refutation.old Refutation.new (GMIR.EntryContract.Holds Refutation.inputs)"

# Each mutant: the text edits of `after.mir`, the input n, and the expected outputs (source, target) for n.
# "limit" means that the target uses all its steps and does not stop.
MUTANTS = dict(
    # A. The accumulator starts at 1. The zero test keeps the constant 0.
    A=([("    %4:_(s32) = G_CONSTANT i32 15\n",
         "    %4:_(s32) = G_CONSTANT i32 15\n    %14:_(s32) = G_CONSTANT i32 1\n"),
        ("%7:_(s32) = G_PHI %1(s32), %bb.0", "%7:_(s32) = G_PHI %14(s32), %bb.0")], 0, (0, 1)),
    # B. The loop leaves when the counter is not zero.
    B=([("G_ICMP intpred(eq)", "G_ICMP intpred(ne)")], 1, (1, 0)),
    # C. The mask is 14, not 15.
    C=([("G_CONSTANT i32 15", "G_CONSTANT i32 14")], 1, (1, 0)),
    # D. The accumulator PHI keeps its old value on the back edge.
    D=([("%12(s32), %bb.2", "%7(s32), %bb.2")], 1, (1, 0)),
    # E. The counter step adds 0, so the target loop does not stop for n != 0.
    E=([("%13:_(s32) = G_CONSTANT i32 -1", "%13:_(s32) = G_CONSTANT i32 0")], 1, (1, "limit")),
    # F. The exit returns the counter, not the accumulator.
    F=([("$sgpr0 = COPY %7(s32)", "$sgpr0 = COPY %5(s32)")], 1, (1, 0)),
)
# The remaining mutant diverges.
REFUTED = ("A", "B", "C", "D", "F")


def mutate(text, edits):
    for old, new in edits:
        if text.count(old) != 1:
            raise AssertionError(f"edit target is not unique: {old!r}")
        text = text.replace(old, new)
    return text


def observed_output(text, side, n):
    """The Python model: run one snapshot on input n. Return the output or the stop status."""
    graph = project(text, NAME, side)[2]
    from test_worker import explicit
    inputs = {"$sgpr0": n} if "$sgpr0" in graph.locations else {}
    with explicit(inputs):
        result = run(graph, inputs, Semantics, limit=2000)
    if result["status"] != "done":
        return result["status"]
    value, = result["observed"].values()
    return value


@unittest.skipIf(os.environ.get("GMIR_MIR_ENGINE") == "paired", "native reports")
class NativeLoopMutants(unittest.TestCase):
    @staticmethod
    def loop_pairs():
        before = (PAIR / "before.mir").read_text()
        after = (PAIR / "after.mir").read_text()
        targets = {"original": after}
        targets.update({name: mutate(after, edits) for name, (edits, _, _) in MUTANTS.items()})
        # The incrementing counter can outlast the search without repeating.
        targets["long_run"] = mutate(after, [("G_CONSTANT i32 -1", "G_CONSTANT i32 1")])

        def body(text):
            return [line.strip() for line in text.split("body:", 1)[1].splitlines()[1:-1] if line.strip()]

        return {name: (body(before), body(text)) for name, text in targets.items()}

    def test_block_order(self):
        from test_region_discovery import count_mask_variants, reorder_blocks, swap_exit_and_latch

        cases = count_mask_variants()
        old, new = cases["cm"]
        cases["one_side"] = old, swap_exit_and_latch(new)
        # The exit now uses the accumulator before either PHI is defined.
        # This permutation differs from its inverse.
        order = [0, 3, 1, 2]
        cases = {"rotate": (old, reorder_blocks(new, order)), **cases}
        mutants = self.loop_pairs()
        for name in ("C", "E"):
            cases[name] = old, reorder_blocks(mutants[name][1], order)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = [root / "old.mir", root / "new.mir"]
            for side, path in enumerate(paths):
                path.write_text(fx.module({name: pair[side] for name, pair in cases.items()}))
            for mode, args in MODES.items():
                out = root / mode
                done = gmir("diff", *paths, *args, "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
                self.assertEqual(done.returncode, 4, done.stderr)
                rows = json.loads(done.stdout)["runs"][0]["functions"]
                self.assertEqual(set(rows), set(cases))
                for name, row in rows.items():
                    expected = "REFUTED" if name in MUTANTS else "PROVED"
                    self.assertEqual((row["status"], row["forwardStatus"]), (expected, expected), name)
                    self.assertEqual(row["scope"], "Function")
                    self.assertEqual(row["reverse"]["status"], expected, name)
                    binding = out / f"binding-{row['index']}.json"
                    want = [0, 1, 3, 2] if name == "one_side" else order if name in ("rotate", "C", "E") else None
                    self.assertEqual(json.loads(binding.read_bytes()).get("blockOrder"), want, name)
                self.assertEqual(rows["E"]["ends"], {"old": "returns", "new": "diverges"})
                self.assertEqual(rows["E"]["cycles"], {"new": {"lead": 3, "period": 2}})
                self.assertEqual(rows["C"]["ends"], {"old": "returns", "new": "returns"})
                (a, b), = rows["C"]["witness"][1]
                self.assertNotEqual(a, b)
                row = rows["rotate"]
                for direction, perm in ((row, "[0,3,1,2]"), (row["reverse"], "[0,2,3,1]")):
                    source = (out / direction["claim"]).read_text()
                    self.assertIn(f"Program.Refines.relabel (order := {perm})", source)
                replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
                self.assertEqual(replay.returncode, 0, replay.stderr)
                self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
                binding = out / f"binding-{row['index']}.json"
                content = json.loads(binding.read_bytes())
                content["blockOrder"] = [0, 2, 3, 1]
                binding.write_text(json.dumps(content, sort_keys=True, separators=(",", ":")) + "\n")
                rejected = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
                self.assertNotEqual(rejected.returncode, 0)
                self.assertIn(f"mismatched {binding.name}", rejected.stderr)

    def test_total_endings(self):
        from test_region_compose import spin

        pairs = self.loop_pairs()
        # The accumulator PHI now precedes the countdown. Both updates use G_ADD.
        def swap(lines):
            lines = lines.copy()
            i = next(i for i, line in enumerate(lines) if "G_PHI" in line)
            lines[i], lines[i + 1] = lines[i + 1], lines[i]
            return lines

        pairs["swapped"] = tuple(map(swap, reversed(pairs["original"])))
        pairs["spin"] = (spin(False, False), spin(True, False))
        pairs["down"] = (spin(False, True), spin(True, True))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "proof"
            old, new = root / "old.mir", root / "new.mir"
            for side, path in enumerate((old, new)):
                path.write_text(fx.module({name: pair[side] for name, pair in pairs.items()}))
            done = gmir("diff", old, new, "--forward", "--total", "--strict-ci", "--output", out,
                        timeout=fx.COMMAND_LIMIT)
            self.assertEqual(done.returncode, 4, done.stderr)
            rows = json.loads(done.stdout)["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            for name, row in rows.items():
                self.assertEqual(row["conclusion"], TOTAL)
                self.assertEqual(row["admissible"], {"definedOn": [[32, 1 << 20]]})
                if name == "long_run":
                    self.assertEqual(row["status"], "UNKNOWN")
                    self.assertNotIn("claim", row)
                    self.assertNotIn("cycles", row)
                    continue
                negative = name in MUTANTS or name == "spin"
                self.assertEqual(row["status"], "REFUTED" if negative else "PROVED", name)
                self.assertEqual((row["scope"], row["theorem"]), ("Function", "totalVerified"))
                source = (out / row["claim"]).read_text()
                self.assertIn("theorem totalVerified : " + ("¬" if negative else "") + "beforeP.Total", source)
                if name in REFUTED:
                    self.assertEqual(row["ends"], dict(old="returns", new="returns"))
                    (a, b), = row["witness"][1]
                    self.assertNotEqual(a, b)
            self.assertEqual(rows["E"]["ends"], dict(old="returns", new="diverges"))
            self.assertEqual(rows["E"]["cycles"], {"new": {"lead": 3, "period": 2}})
            self.assertEqual(rows["spin"]["ends"], dict(old="diverges", new="diverges"))
            self.assertEqual(set(rows["spin"]["cycles"]), {"old", "new"})
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            first = out / rows["original"]["claim"]
            original = first.read_text()
            self.assertIn("ctr := some", original)
            first.write_text(original.replace("stage := 4", "stage := 0", 1))
            self.assertNotEqual(first.read_text(), original)
            rejected = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("claim rejected", rejected.stderr)

    def test_complete_endings(self):
        pairs = self.loop_pairs()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "proof"
            old, new = root / "old.mir", root / "new.mir"
            old.write_text(fx.module({name: pair[0] for name, pair in pairs.items()}))
            new.write_text(fx.module({name: pair[1] for name, pair in pairs.items()}))
            done = gmir("diff", old, new, "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(done.returncode, 4, done.stderr)
            report = json.loads(done.stdout)
            self.assertEqual(report["engine"], "llvm-cpp")
            rows = report["runs"][0]["functions"]
            self.assertEqual(set(rows), set(pairs))
            self.assertEqual(rows["original"]["status"], "PROVED")
            self.assertEqual(rows["long_run"]["status"], "UNKNOWN")
            self.assertNotIn("cycles", rows["long_run"])
            for name in MUTANTS:
                row = rows[name]
                for side in (row, row["reverse"]):
                    self.assertEqual(side["status"], "REFUTED", name)
                    self.assertEqual(side["scope"], "Function")
                    self.assertEqual(side["theorem"], "programVerified")
                    if name in REFUTED:
                        self.assertEqual(side["ends"], dict(old="returns", new="returns"))
                        (a, b), = side["witness"][1]
                        self.assertNotEqual(a, b)
            cycle = rows["E"]
            self.assertEqual(cycle["ends"], dict(old="returns", new="diverges"))
            self.assertEqual(cycle["reverse"]["ends"], dict(old="diverges", new="returns"))
            self.assertEqual(cycle["witness"], [[1], [[1], []]])
            self.assertEqual(cycle["reverse"]["witness"], [[1], [[], [1]]])
            self.assertEqual(cycle["cycles"], {"new": {"lead": 3, "period": 2}})
            self.assertEqual(cycle["reverse"]["cycles"], {"old": cycle["cycles"]["new"]})
            replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertEqual(replay.returncode, 0, replay.stderr)
            self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
            cycle["cycles"]["new"]["period"] = 0
            (out / "report.json").write_text(json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n")
            rejected = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("mismatched report.json", rejected.stderr)


class LoopMutants(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        root = Path(cls.tmp.name)
        cls.before = (PAIR / "before.mir").read_text()
        cls.after = (PAIR / "after.mir").read_text()
        cls.targets = {"identity": cls.after}
        for name, (edits, _, _) in MUTANTS.items():
            cls.targets[name] = mutate(cls.after, edits)
        jobs = []
        for name, text in cls.targets.items():
            (root / (name + ".mir")).write_text(text)
            jobs += [(name, mode) for mode in MODES]

        def diff(job):
            name, mode = job
            out = root / f"{name}-{mode}"
            done = gmir("diff", PAIR / "before.mir", root / (name + ".mir"), "--forward", *MODES[mode], "--output", out)
            if done.returncode:
                return job, (done, None, None, None)
            row = json.loads((out / "report.json").read_bytes())["functions"][NAME]
            evidence, = out.glob("evidence/*")
            try:
                answer, = region_replay.strict(evidence)["manifests"]
            except Exception as error:  # noqa: BLE001 - the test reports the rejection
                answer = error
            return job, (done, row, evidence, answer)
        # Each run takes about 50 s, most of it in Lean. Run them side by side.
        cls.runs = dict(each(diff, jobs))

    def result(self, name, mode):
        done, row, evidence, answer = self.runs[name, mode]
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        return row, evidence, answer

    def replayed(self, row, answer):
        """Strict replay accepts the directory, and its function result is the row's."""
        if isinstance(answer, Exception):
            self.fail(f"strict replay rejected the evidence: {answer!r}")
        self.assertEqual(answer["status"], "ACCEPTED")
        function = answer["function"]
        if row["function"] is None:
            self.assertIsNone(function)
            return
        self.assertEqual((function["status"], function["conclusion"]), (row["function"]["status"], row["conclusion"]))
        self.assertEqual(function["theorem"], row["function"]["theorem"])
        self.assertEqual(function.get("inputs"), row["function"].get("inputs"))

    def test_each_edit_changes_the_target(self):
        for name, (edits, _, _) in MUTANTS.items():
            with self.subTest(name):
                self.assertNotEqual(self.targets[name], self.after)
                for _, new in edits:
                    self.assertIn(new, self.targets[name])

    def test_the_python_model_shows_each_difference(self):
        for name, (_, n, (old, new)) in MUTANTS.items():
            with self.subTest(name):
                self.assertEqual((observed_output(self.before, "old", n), observed_output(self.targets[name], "new", n)), (old, new))
                # The unmodified target agrees with the source on the same input.
                self.assertEqual(observed_output(self.after, "new", n), old)

    def test_the_unmodified_pair_is_proved_in_both_modes(self):
        for mode in MODES:
            with self.subTest(mode):
                row, evidence, answer = self.result("identity", mode)
                self.assertEqual((row["status"], row["scope"], row["basis"], row["function"]["status"]),
                                 ("PROVED", "Function", "function-theorem", "PROVED"))
                self.assertEqual((row["conclusion"], row["function"]["axioms"]), (CONCLUSIONS[mode], AXIOMS))
                if mode == "total":
                    self.assertTrue(row["function"]["theorem"].startswith(
                        "GMIR.Program.Total Composition.old Composition.new (GMIR.DefinedOn [(32, "))
                else:
                    self.assertEqual(row["function"]["theorem"], region_program.RESTRICTED)
                self.assertTrue((evidence / "function.json").exists())
                self.assertFalse((evidence / "refutation.json").exists())
                self.replayed(row, answer)

    def test_no_mutant_is_proved(self):
        for name in MUTANTS:
            for mode in MODES:
                with self.subTest(name=name, mode=mode):
                    row, evidence, _ = self.result(name, mode)
                    self.assertNotIn("PROVED", (row["status"], (row["function"] or {}).get("status")))
                    self.assertNotEqual(row["basis"], "function-theorem")
                    self.assertFalse((evidence / "function.json").exists())

    def test_the_kernel_refutes_each_wrong_result(self):
        """A, B, C, D, F: Lean runs both functions on one entry state and the results differ."""
        for name in REFUTED:
            for mode in MODES:
                with self.subTest(name=name, mode=mode):
                    row, evidence, answer = self.result(name, mode)
                    self.assertEqual((row["status"], row["scope"], row["basis"]), ("REFUTED", "Function", "function-refutation"))
                    self.assertEqual(row["conclusion"], CONCLUSIONS[mode])
                    self.assertIsNone(row.get("reason"))
                    function = row["function"]
                    inputs = function["inputs"]
                    self.assertEqual(set(inputs), {"$sgpr0"})
                    self.assertEqual((function["status"], function["axioms"]), ("REFUTED", AXIOMS))
                    # The kernel theorem negates the conclusion of its mode. With `--total` the kernel
                    # also checks that the entry state is an admissible input.
                    if mode == "total":
                        self.assertTrue(function["theorem"].startswith(
                            "¬ GMIR.Program.Total Refutation.old Refutation.new (GMIR.DefinedOn [(32, "))
                    else:
                        self.assertEqual(function["theorem"], NOT_REFINES)
                    self.assertTrue((evidence / "refutation.json").exists())
                    refutation = json.loads((evidence / "refutation.json").read_bytes())
                    self.assertEqual((refutation["inputs"], refutation["conclusion"], refutation["theorem"]),
                                     (inputs, CONCLUSIONS[mode], function["theorem"]))
                    n = inputs["$sgpr0"]
                    before = observed_output(self.before, "old", n)
                    after = observed_output(self.targets[name], "new", n)
                    self.assertIsInstance(before, int)
                    self.assertIsInstance(after, int)
                    self.assertNotEqual(before, after)
                    self.replayed(row, answer)
                    self.assertIn("refutation", answer["rechecked"])

    def test_a_proof_of_divergence_is_a_counterexample(self):
        """E: the target loop never stops. The step limit alone refutes nothing. The recorded cycle does.

        The bounded run only shows that the target uses all its steps. The evidence names a cycle,
        and the kernel proves from it that the target diverges where the source returns.
        """
        for mode in MODES:
            with self.subTest(mode):
                row, evidence, answer = self.result("E", mode)
                self.assertEqual((row["status"], row["scope"], row["basis"]), ("REFUTED", "Function", "function-refutation"))
                self.assertEqual(row["conclusion"], CONCLUSIONS[mode])
                function = row["function"]
                self.assertEqual((function["ends"], function["axioms"], function["assumptions"]),
                                 (dict(old="returns", new="diverges"), AXIOMS, ["entry:gmir-entry-v2"]))
                self.assertNotEqual(function["inputs"]["$sgpr0"], 0)
                self.assertEqual(row["regionCounts"], {"REGION_PROVED": 2, "REGION_REFUTED": 1})
                end = json.loads((evidence / "refutation.json").read_bytes())["ends"]["new"]
                self.assertEqual(end["kind"], "diverges")
                self.assertFalse((evidence / "function.json").exists())
                self.replayed(row, answer)
                self.assertEqual(answer["function"]["ends"], function["ends"])


if __name__ == "__main__":
    unittest.main()
