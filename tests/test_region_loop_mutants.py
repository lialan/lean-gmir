"""Six wrong versions of the real count-mask loop. None of them may be proved.

The source snapshot is the real `before.mir`. Each target is the real `after.mir` with one small
text edit. Each pair goes through `gmir diff`, in the default mode and with `--total`, and strict replay checks each output
directory again.
"""
import json
from pathlib import Path
import tempfile
import unittest

import region_fixtures as fx
from test_regions import gmir


def setUpModule():
    # The subject is strict replay, tampering or the library audit.
    fx.real_library_checks()


PAIR = fx.ROOT / "tests/gmir/fixtures/24.0.0git/count-mask"
TOTAL = "total_on_admissible_inputs"
MODES = {"default": (), "total": ("--total",)}

# Each mutant: the text edits of `after.mir`, the least input n with a difference, and the outputs (source, target) for n, found
# by hand. "diverges" means that the target does not stop.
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
    E=([("%13:_(s32) = G_CONSTANT i32 -1", "%13:_(s32) = G_CONSTANT i32 0")], 1, (1, "diverges")),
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


if __name__ == "__main__":
    unittest.main()
