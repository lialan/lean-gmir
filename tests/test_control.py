"""Control flow, observations and poison in the function theorem (B01): acceptance cases B21 to B28.

`Meaning` makes Lean check tests/RegionControl.lean. `Production` runs the pairs of control_cases.py
through `gmir diff` and strict replay, and compares the verdicts with `run`, an interpreter of the MIR
text that uses nothing of the pipeline.
"""
import json
import os
from pathlib import Path
import re
import tempfile
import unittest

import control_cases
import division_cases
import flag_cases
import region_fixtures as fx
import region_replay
import shift_cases
import test_flags
from flag_cases import OPEN, PROVED, REFUTED
from region_core.canon import RegionError
from test_flags import TRAP, allowed, observed, registers, seen, signed
from test_region_replay import edit, reseal
from test_regions import gmir
if __package__:  # loaded as tests.<module> (python -m unittest tests.<module>)
    from .library_isolation import real_library_check
else:
    from library_isolation import real_library_check

SOURCE = (fx.ROOT / "tests/RegionControl.lean").read_text()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FUEL = 80


def compare(predicate, w, a, b):
    if predicate[0] == "s":
        a, b = signed(a, w), signed(b, w)
    return int(dict(eq=a == b, ne=a != b, lt=a < b, le=a <= b, gt=a > b, ge=a >= b)[predicate.lstrip("us") or predicate])


def run(lines, inputs, fuel=FUEL):
    """The observation (`test_flags.seen`), TRAP, or None if the execution is longer than `fuel` blocks."""
    blocks, name = {}, "bb.0"
    for line in lines:
        if re.fullmatch(r"bb\.\d+:", line):
            name = line[:-1]
        elif not line.startswith("successors:"):
            blocks.setdefault(name, []).append(line)
    regs, types = dict(inputs), dict.fromkeys(inputs, 32)
    last, name = None, "bb.0"
    for _ in range(fuel):
        code = blocks[name]
        # All PHIs read the state before the edge.
        phis = [re.match(r"(%\d+):_\(i(\d+)\) = G_PHI (.*)", x) for x in code if " = G_PHI " in x]
        merged = {}
        for m in phis:
            (value, w), = [(v, int(m[2])) for v, block in re.findall(r"(%\d+)\(i\d+\), %(bb\.\d+)", m[3]) if block == last]
            merged[m[1]] = regs[value], w
        for reg, (value, w) in merged.items():
            regs[reg], types[reg] = value, w
        after = None
        for line in code[len(phis):]:
            if line.startswith("S_ENDPGM"):
                return seen(code, regs, types)
            if line.startswith("G_BR"):
                if line.startswith("G_BRCOND"):
                    taken = regs[re.search(r"%\d+", line)[0]]
                    if taken is None:
                        return TRAP
                    if not taken:
                        continue
                after = line.split("%")[-1]
                break
            target, _, text = line.partition(" = ")
            place, _, typ = target.partition(":")
            w = int(re.search(r"i(\d+)\)", typ)[1]) if typ else 32
            *flags, op = re.match(r"(?:[a-z]+ )*[A-Z_]+", text)[0].split()
            names = re.findall(r"%\d+|\$\w+", text)
            args = [regs[x] for x in names]
            if op == "G_CONSTANT":
                literal = text.split()[-1]
                regs[place] = dict(true=1, false=0).get(literal) if literal in ("true", "false") else int(literal) % (1 << w)
            elif op == "COPY":
                regs[place], = args
            elif op == "G_ICMP":
                predicate = re.search(r"intpred\((\w+)\)", text)[1]
                regs[place] = None if None in args else compare(predicate, types[names[0]], *args)
            else:
                regs[place] = test_flags.value(op, flags, w, args, [types[x] for x in names])
                if regs[place] == TRAP:
                    return TRAP
            types[place] = w
        if after is None:
            return seen(code, regs, types)
        last, name = name, after
    return None


class Meaning(test_flags.Comparison, unittest.TestCase):
    def test_the_theorems(self):
        """Lean accepts tests/RegionControl.lean, and its theorems use the standard axioms only."""
        self.assertIsNone(re.search(r"\b(sorry|admit|native_decide|axiom)\b", SOURCE.replace("#print axioms", "")))
        output = "\n".join(self.lean(SOURCE.replace("import GMIR\n", "", 1)))
        named = re.findall(r"^#print axioms (\S+)$", SOURCE, re.M)
        self.assertEqual(len(named), 24)
        for name in named:
            found = re.search(rf"'{re.escape(name)}' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            self.assertTrue(found, name)
            self.assertLessEqual({x.strip() for x in (found[2] or "").split(",") if x.strip()}, AXIOMS, name)

    def test_the_interpreter(self):
        """`run` separates poison, undefined behavior and an execution without an end."""
        cases = control_cases.build()
        given = registers((5, 5))
        self.assertEqual(observed(run(cases["observe_poison"][0], registers((3, 1)))), {"$vgpr0": None})
        self.assertEqual(run(cases["branch_condition_nsw"][0], registers(((1 << 31) - 1, 1))), TRAP)
        self.assertEqual(run(cases["loop_body"][0], given), ("S_ENDPGM 0", (("$vgpr0", 32, 15),)))
        self.assertIsNone(run(cases["loop_body"][0], registers((1 << 31, 0))))
        # Only the operands of the return count, also if the function does not write one of them.
        for last, want in (("S_ENDPGM 0, implicit $vgpr0", [("$vgpr0", 32, 3)]), ("S_ENDPGM 0", []),
                           ("S_ENDPGM 0, implicit $vgpr1, implicit $vgpr2", [("$vgpr1", 32, 9), ("$vgpr2", 32, 3)])):
            found = run(["%0:_(i32) = COPY $vgpr0", "$vgpr2 = COPY %0(i32)", last], registers((3, 9)))
            self.assertEqual(found, ("S_ENDPGM 0", tuple(want)))
        # (i, s, u) = (3, y, 1), (2, 1, y), (1, y, 1), (0, 1, y): the PHIs exchange s and u.
        self.assertEqual(observed(run(cases["loop_parallel_phis"][0], registers((3, 9)))), {"$vgpr0": 1})
        self.assertEqual(observed(run(cases["loop_parallel_phis"][0], registers((2, 9)))), {"$vgpr0": 9})

    def test_loop_entry_and_first_back_edge(self):
        source, target, _ = control_cases.build()["loop_body"]
        for lines in (source, target):
            self.assertEqual(observed(run(lines, registers((0, 7)))), {"$vgpr0": 0})
            self.assertEqual(observed(run(lines, registers((1, 7)))), {"$vgpr0": 1})


@real_library_check
@unittest.skipIf(os.environ.get("GMIR_MIR_ENGINE") == "paired", "native reports")
class NativeBranches(unittest.TestCase):
    def check_pair(self, source, target, out, code):
        result = gmir("diff", source, target, "--strict-ci", "--output", out, timeout=fx.COMMAND_LIMIT)
        self.assertEqual(result.returncode, code, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["engine"], "llvm-cpp")
        replay = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
        self.assertEqual(replay.returncode, 0, replay.stderr)
        self.assertEqual(json.loads(replay.stdout)["status"], "ACCEPTED")
        return report["runs"][0]

    def test_llvm_inverted_branches(self):
        fixture = fx.ROOT / "tests/gmir/fixtures/23.1.4/branches"
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out"
            result = self.check_pair(fixture / "before.mir", fixture / "after.mir", out, 0)
            rows = result["functions"]
            self.assertEqual(set(rows), {"two_jump", "two_inverted"})
            self.assertEqual(len(result["unchangedFunctions"]), 6)
            for row in rows.values():
                self.assertEqual(row["basis"], "two-function-theorems")
                self.assertEqual(row["composition"], "block-lockstep")
            # The compared bits disagree locally. The destinations agree only after inversion.
            jump = rows["two_jump"]
            self.assertEqual(jump["regions"][0]["status"], "REGION_REFUTED")
            binding = out / f"binding-{jump['index']}.json"
            doc = json.loads(binding.read_text())
            self.assertTrue(doc["blocks"][0].pop("flip"))
            binding.write_text(json.dumps(doc))
            bad = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn(binding.name, bad.stderr)

    def test_loop_accumulator_overflow(self):
        cases = {}
        control_cases.loops(cases)
        old, new, _ = cases["loop_sum_nuw"]
        with tempfile.TemporaryDirectory() as tmp:
            source, target, out = (Path(tmp) / n for n in ("old.mir", "new.mir", "out"))
            for path, body in ((source, old), (target, new)):
                # Exchange the trip count and the summand in the second loop.
                swapped = [line.replace("$vgpr0", "$tmp").replace("$vgpr1", "$vgpr0").replace("$tmp", "$vgpr1")
                           if "COPY $vgpr" in line else line
                           for line in body]
                path.write_text(fx.module({"sum": body, "swapped": swapped}))
            rows = self.check_pair(source, target, out, 4)["functions"]
            self.assertEqual(set(rows), {"sum", "swapped"})
            for name, row in rows.items():
                with self.subTest(name):
                    self.assertEqual(row["forwardStatus"], PROVED)
                    back = row["reverse"]
                    self.assertEqual((back["scope"], back["status"]), ("Function", REFUTED))
                    self.assertEqual(back["ends"], {"old": "returns", "new": "returns"})
                    values, outputs = back["witness"]
                    inputs = registers(values if name == "sum" else values[::-1])
                    before, after = run(new, inputs), run(old, inputs)
                    self.assertFalse(allowed(before, after))
                    self.assertEqual(outputs, [[observed(before)["$vgpr0"], None]])

    def test_parallel_phis(self):
        cases = {}
        control_cases.merges(cases)
        control_cases.loops(cases)
        names = ("phi_order", "phi_correlated", "loop_phi_order", "loop_parallel_phis")
        with tempfile.TemporaryDirectory() as tmp:
            source, target, out = (Path(tmp) / n for n in ("old.mir", "new.mir", "out"))
            for i, file in enumerate((source, target)):
                bodies = {n: cases[n][i] for n in names}
                lines = list(bodies["phi_order"])
                if i:
                    lines[-3], lines[-2] = lines[-2], lines[-3]
                bodies["reordered_copies"] = lines
                file.write_text(fx.module(bodies))
            rows = self.check_pair(source, target, out, 4)["functions"]
            self.assertEqual(set(rows), set(bodies))
            for name, row in rows.items():
                with self.subTest(name):
                    expected = PROVED if name == "reordered_copies" else cases[name][2]
                    self.assertEqual(row["scope"], "Function")
                    self.assertEqual((row["forwardStatus"], row["reverse"]["status"]), (expected, expected))
                    if expected == REFUTED:
                        old, new, _ = cases[name]
                        inputs = registers(row["witness"][0])
                        self.assertFalse(allowed(run(old, inputs), run(new, inputs)))
            first, second = rows["phi_correlated"]["witness"][1]
            self.assertEqual(first[0], first[1])
            self.assertNotEqual(second[0], second[1])
            binding = out / f"binding-{rows['reordered_copies']['index']}.json"
            doc = json.loads(binding.read_text())
            observed = doc["blocks"][-1]["observations"]
            self.assertEqual(observed, [[32, 1048576], [32, 1048577]])
            observed.pop()
            binding.write_text(json.dumps(doc))
            bad = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn(binding.name, bad.stderr)

    def test_diamonds(self):
        cases = {}
        control_cases.branches(cases)
        # A dead quotient still traps on the path that executes it.
        left = "%a:_(i32) = G_ADD %x, %one\n"
        right = "%b:_(i32) = COPY %y(i32)\n"
        extra = "%dead:_(i32) = G_UDIV %x, %y\n"
        control_cases.both(cases, "extra_div", control_cases.diamond(left, right),
                           control_cases.diamond(extra + left, right), REFUTED, PROVED)
        names = ("invert_nsw", "invert_add_nsw", "invert_remainder", "invert_remainder_wrong",
                 "extra_div", "invert_ult", "invert_xor", "invert_two_branches", "invert_two_branches_wrong",
                 "invert_successors_only", "invert_signedness")
        with tempfile.TemporaryDirectory() as tmp:
            source, target, out = (Path(tmp) / n for n in ("old.mir", "new.mir", "out"))
            for i, file in enumerate((source, target)):
                file.write_text(fx.module({n: cases[n][i] for n in names}))
            rows = self.check_pair(source, target, out, 4)["functions"]
            self.assertEqual(set(rows), set(names))
            for name, row in rows.items():
                with self.subTest(name):
                    old, new, expected = cases[name]
                    self.assertEqual(row["scope"], "Function")
                    self.assertEqual(row["forwardStatus"], expected)
                    self.assertEqual(row["reverse"]["status"], cases[name + "_back"][2])
                    if expected == REFUTED:
                        inputs = registers(row["witness"][0])
                        self.assertFalse(allowed(run(old, inputs), run(new, inputs)))
            self.assertEqual(rows["extra_div"]["ends"], {"old": "returns", "new": "undefined"})
            self.assertEqual(rows["extra_div"]["witness"][0][1], 0)
            binding = out / f"binding-{rows['invert_remainder']['index']}.json"
            doc = json.loads(binding.read_text())
            step = doc["blocks"][0]
            self.assertTrue(step["flip"])
            self.assertEqual(len(step["reverseDag"]["outputs"]), len(step["outputs"]) + 1)
            step["reverseDag"]["outputs"].pop()
            binding.write_text(json.dumps(doc))
            bad = gmir("replay", "--strict", "--evidence", out, timeout=fx.COMMAND_LIMIT)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn(binding.name, bad.stderr)


@real_library_check
class LocalPairs(test_flags.Pairs):
    """Keep semantic expectations separate from cases with only a checked local refutation."""

    def test_verdicts_and_strict_replay(self):
        self.cases = self.cases.copy()
        for name in self.LOCAL:
            source, target, _ = self.cases[name]
            self.cases[name] = source, target, OPEN
            with self.subTest(name):
                row = self.rows[name]
                self.assertEqual((row["status"], row["basis"], row["scope"]), ("REGIONS_REFUTED", "regions", "ValueSlice"))
                self.assertGreater(row["regionCounts"]["REGION_REFUTED"], 0)
        super().test_verdicts_and_strict_replay()


@real_library_check
class Production(LocalPairs, unittest.TestCase):
    CASES = control_cases
    SHARDS = 16
    LOCAL = ()
    UNDECIDED = (*test_flags.Pairs.UNDECIDED, "REGIONS_REFUTED")

    def test_the_verdicts_agree_with_langref(self):
        """Check the kernel inputs and the semantics of the loops and the unselected shift."""
        for name, (source, target, expected) in self.cases.items():
            with self.subTest(name):
                self.assertNotEqual(expected, OPEN)
                if name == "select_guards_shift_back":
                    given = registers((1, 32))  # The select masks a poison shift.
                elif expected == REFUTED:
                    given = registers((None, None)) | self.rows[name]["function"]["inputs"]
                else:
                    given = registers((None, None))  # Refinement with poison live-ins.
                before, after = run(source, given, 5000), run(target, given, 5000)
                self.assertNotIn(None, (before, after))
                self.assertEqual(allowed(before, after), expected != REFUTED, given)

    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    def test_the_complement_is_in_the_evidence(self):
        """B24: the relation of the branch is the complement, and Lean checks it."""
        for name, want in dict(invert_ult=1, invert_xor=1, loop_inverted=1, invert_nsw_back=1, phi_order=0,
                               loop_body=0, invert_two_branches=1).items():
            with self.subTest(name):
                text = (self.evidence(name) / "composition.json").read_text()
                self.assertEqual('"flips"' in text, bool(want))

    def test_a_division_can_give_the_complement(self):
        """One region can trap and gives the complement. The step has the reason of the trap and the mark."""
        for name in ("invert_remainder", "invert_remainder_back"):
            doc = json.loads((self.evidence(name) / "composition.json").read_text())
            step, = [s for b in doc["blocks"] for s in b["steps"] if "traps" in s]
            with self.subTest(name):
                self.assertEqual(step["flips"], [True])
                self.assertTrue(step["traps"]["show"])

    def test_a_forged_complement_is_rejected(self):
        """A certificate that omits or moves the complement gives no function theorem."""
        def omit_output(doc):
            del doc["blocks"][0]["steps"][1]["flips"]

        def omit_claim(doc):
            del doc["relations"][1]["flips"]

        def claim_equality(doc):
            omit_output(doc)
            (a, b), = doc["relations"][1].pop("flips")
            doc["relations"][1]["pairs"] = [[1, a, b]]
        path = self.evidence("invert_ult")
        before = {p: p.read_bytes() for p in path.iterdir() if p.is_file()}
        for change in (omit_output, omit_claim, claim_equality):
            try:
                edit(path, "composition.json", change)
                reseal(path)
                with self.subTest(change.__name__), self.assertRaises((RegionError, region_replay.proof.Rejected)):
                    region_replay.strict(path)
            finally:
                for p, data in before.items():
                    p.write_bytes(data)

    def test_evidence_with_exchanged_successors_is_rejected(self):
        """A graph with another branch is not a graph of the captured MIR."""
        def exchange(doc):
            edges = [e for e in doc["edges"] if e["condition"]]
            self.assertEqual(len(edges), 2)
            for e in edges:
                e["condition"]["when"] = not e["condition"]["when"]
        for name, side in (("invert_successors_only", "new"), ("invert_ult", "old")):
            path = self.evidence(name)
            before = {p: p.read_bytes() for p in path.iterdir() if p.is_file()}
            try:
                edit(path, f"graph.{side}.json", exchange)
                reseal(path)
                with self.subTest(name), self.assertRaises((RegionError, region_replay.proof.Rejected)):
                    region_replay.strict(path)
            finally:
                for p, data in before.items():
                    p.write_bytes(data)

    def test_poison_and_undefined_behavior_are_distinct(self):
        """A dead poison value is no counterexample. A branch on poison and a division by poison are."""
        self.assertEqual(self.rows["dead_poison_back"]["status"], "PROVED")
        for name in ("branch_equal_arms_nsw_back", "dead_division_by_poison_back"):
            given = registers((None, None)) | self.rows[name]["function"]["inputs"]
            source, target, _ = self.cases[name]
            with self.subTest(name):
                self.assertEqual(run(target, given), TRAP)
                self.assertNotEqual(run(source, given), TRAP)
        given = registers((None, None)) | self.rows["observe_poison_back"]["function"]["inputs"]
        self.assertEqual(observed(run(self.cases["observe_poison_back"][1], given)), {"$vgpr0": None})


class Ledger(unittest.TestCase):
    """docs/phase26/package-b.md is the index of B01 to B28. Each row names pairs with their verdict.

    The Production class of each case module checks these verdicts in the pipeline and in strict replay.
    """

    def test_each_case_has_evidence(self):
        text = (fx.ROOT / "docs/phase26/package-b.md").read_text()
        rows = {m[1]: m.groups()[1:] for m in re.finditer(r"^\| (B\d\d) \| (.*) \| (.*) \| (.*) \|$", text, re.M)}
        self.assertEqual(sorted(rows), [f"B{k:02}" for k in range(1, 29)])
        known = dict(flag=flag_cases.build(), shift=shift_cases.build(), division=division_cases.build(),
                     control=control_cases.build())
        for key, columns in rows.items():
            with self.subTest(key):
                self.assertTrue(any("`" in x for x in columns))
                for want, cell in zip((PROVED, REFUTED, OPEN), columns, strict=True):
                    found = re.findall(r"`(\w+):(\w+)`", cell)
                    self.assertEqual(len(found), cell.count("`") // 2)
                    for module, name in found:
                        self.assertEqual(known[module][name][2], want, name)


if __name__ == "__main__":
    print(json.dumps(sorted(control_cases.build()), indent=1))
