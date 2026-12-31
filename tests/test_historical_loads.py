"""The nine historical cases (28B11, 28B12) and the demonstration with a real ZEXTLOAD.

`Historical` runs each case and its mutant through `gmir diff` and strict replay. `Demonstration` starts from a frozen
compiler run: its provenance, the proofs, a mutant of one instruction, and the answer without the memory operand.
"""
from pathlib import Path
import re
import tempfile
import unittest

import historical_cases
import native_report
import region_fixtures as fx
import test_memory_forms
import test_memory
from flag_cases import PROVED, REFUTED
from test_memory_forms import run
from test_region_report import environment, replay
from test_regions import gmir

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


def function_body(text, name):
    """The lines of the body of one function in a MIR file."""
    part, = [x for x in text.split("\n---\n") if re.search(rf"^name: +{re.escape(name)}$", x, re.M)]
    return [x.strip() for x in part.split("\nbody: ")[1].splitlines()[1:] if x.strip() and x != "..."]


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
    # The changed functions of the compiler run. Two of them have a volatile load.
    PROOFS = ("zextload_from_inreg", "zext_inreg_8_zextload_s32", "zext_inreg_16_zextload_s32", "zext_inreg_8_zextload_s8",
              "zext_inreg_16_zextload_s16", "zext_inreg_8_zextload_s8_volatile", "zext_inreg_16_zextload_s16_volatile")
    SAME = ("zext_inreg_7_zextload_s32", "zext_inreg_9_zextload_s32")

    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.source = {n: (FIXTURE / f).read_text() for n, f in (("before", "before.mir"), ("after", "after.mir"), ("log", "pass.log"))}
        texts = {k: cls.source[k] for k in ("before", "after")}
        native_report.completed(gmir("offline", fx.offline(cls.root / "in", dict(base=texts)), "--output", cls.root / "out",
                                     env=environment({})))
        cls.rows = native_report.functions(cls.root / "out")
        cls.answers = {x["name"]: x for x in native_report.accepted(cls.root / "out", replay(cls.root / "out"))}

    def test_the_log_belongs_to_the_snapshots(self):
        """The two dumps of the pass in the log are the two snapshots. The compiler wrote all three files in one run.

        The registers %k have a name. Such a register has no number in a snapshot, but it has one in the compiler.
        """
        with tempfile.TemporaryDirectory() as tmp:
            run = gmir("offline", fx.offline(Path(tmp) / "in", dict(base=self.source)), "--output", Path(tmp) / "out", env=environment({}))
            native_report.completed(run)
            rows = native_report.functions(Path(tmp) / "out")
        for name in self.PROOFS:
            self.assertEqual((rows[name]["captureSource"], rows[name]["pairCheck"]), ("paired-replay", "pass"), name)

    def test_the_compiler_output_is_what_the_llvm_test_expects(self):
        """The CHECK lines of the test at the model pin describe the output of this older compiler."""
        expected = expected_output((FIXTURE / "input.mir").read_text())
        found = {n: function_body(self.source["after"], n) for n in re.findall(r"^name: +(\S+)$", self.source["after"], re.M)}
        self.assertEqual(set(expected), set(found))
        for name, patterns in expected.items():
            body = found[name]
            self.assertTrue(same_output(patterns, body), (name, patterns, body))
        self.assertFalse(same_output(expected["zext_inreg_8_zextload_s8"], found["zext_inreg_16_zextload_s16"]))

    def test_the_pass_run_has_a_proof(self):
        self.assertEqual({*self.PROOFS, *self.SAME}, set(self.rows))
        for name in self.PROOFS:
            with self.subTest(name):
                row, again = self.rows[name], self.answers[name]
                self.assertEqual((row["status"], row["scope"]), ("PROVED", "Function"), row)
                self.assertEqual((again["status"], again["claim"]["status"]), ("ACCEPTED", "PROVED"))
        for name in self.SAME:
            self.assertEqual(self.rows[name]["status"], native_report.UNCHANGED, name)


@fx.real_library_check
class Mutants(unittest.TestCase):
    """The same compiler run with one other instruction in three functions."""
    # Name: function, text in the output of the compiler, text of the mutant, end of the new function in the counterexample.
    # No old function here has high bits without a rule. A refutation runs the old side with each choice of these bits.
    REFUTED = {
        "sign": ("zext_inreg_8_zextload_s32", "G_ZEXTLOAD", "G_SEXTLOAD", "returns"),
        "size": ("zext_inreg_16_zextload_s32", "(load (s16), align 4", "(load (s8), align 4", "returns"),
        "alignment": ("zextload_from_inreg", "(load (s64), addrspace 1)", "(load (s64), align 16, addrspace 1)", "undefined")}
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        out = Path(tmp.name) / "out"
        native_report.completed(cls.compare(Path(tmp.name), [x[:3] for x in cls.REFUTED.values()]))
        cls.rows = native_report.functions(out)
        cls.answers = {x["name"]: x for x in native_report.accepted(out, replay(out))}

    @staticmethod
    def compare(root, changes):
        """`gmir diff` of the compiler run with changes in its output: (function, old text, new text)."""
        after = (FIXTURE / "after.mir").read_text()
        for function, old, new in changes:
            start = after.index(f"\nname:            {function}\n")
            end = after.index("\n...\n", start)
            assert after[start:end].count(old) == 1, function
            after = after[:start] + after[start:end].replace(old, new) + after[end:]
        (root / "after.mir").write_text(after)
        return gmir("diff", FIXTURE / "before.mir", root / "after.mir", "--forward", "--output", root / "out", env=environment({}))

    def test_a_mutant_of_one_instruction_is_refuted(self):
        found = self.answers
        for name, (function, _, _, end) in self.REFUTED.items():
            with self.subTest(name):
                row = self.rows[function]
                self.assertEqual((row["status"], row["scope"]), ("REFUTED", "Function"), row)
                self.assertEqual(row["function"]["ends"], dict(old="returns", new=end))
                self.assertEqual((found[function]["status"], found[function]["claim"]["status"]), ("ACCEPTED", "REFUTED"))

    def test_without_the_memory_operand_the_file_is_refused(self):
        """The operand is the premise about the size and the alignment. LLVM accepts no load without it."""
        with tempfile.TemporaryDirectory() as tmp:
            run = self.compare(Path(tmp), [("zext_inreg_8_zextload_s8", " :: (load (s8), addrspace 1)", "")])
            self.assertEqual((run.returncode, run.stdout), (2, ""), run.stderr)
            self.assertIn("must have one mem operand", run.stderr)


if __name__ == "__main__":
    unittest.main()
