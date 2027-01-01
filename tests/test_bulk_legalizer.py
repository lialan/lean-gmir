"""Copies, moves and fills that LLVM's Legalizer wrote as loads and stores for AMDGPU (28D09, with 28D01 to 28D04).

The fixture is the output of one run of the pass, and nothing in it was changed. The first class compares it through `gmir diff`
and strict replay. Then one operand of each expansion is different. The IR body has facts that a counterexample could violate, so
there is no verdict. Without the IR bodies the function must be refuted.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

# This import gives the path of the product modules.
import region_fixtures as fx
from slots import each
import test_memory_kernel
from native_report import Limit, at_limit
from gmir_cli import environment, gmir

FIXTURE = fx.ROOT / "tests/gmir/fixtures/bulk-legalizer"
# Function: (operation before the pass, old text after the pass, its mutant, end of the mutant).
FUNCTIONS = {
    # The load reads the destination, so the source is not copied.
    "copy_word": ("G_MEMCPY", "G_LOAD %1(p1)", "G_LOAD %0(p1)", "returns"),
    "copy_inline": ("G_MEMCPY_INLINE", "G_LOAD %1(p1)", "G_LOAD %0(p1)", "returns"),
    "move_word": ("G_MEMMOVE", "G_LOAD %1(p1)", "G_LOAD %0(p1)", "returns"),
    # The copy permits an address with the alignment 4.
    "copy_local": ("G_MEMCPY", "%ir.dst, align 4, addrspace 3", "%ir.dst, addrspace 3", "undefined"),
    # The first byte of the word is 0.
    "fill_word": ("G_MEMSET", "G_CONSTANT i32 16843009", "G_CONSTANT i32 16843008", "returns"),
    "fill_zero": ("G_MEMSET", "G_CONSTANT i64 0", "G_CONSTANT i64 1", "returns")}
# Known limits (docs/supported.md, "Block copies and fills"). The three correct or wrong pairs have no verdict.
PASS_LIMITS = {"fill_word": Limit("PROVED", "UNKNOWN", "no proof, and no counterexample because the tool does not use a fact of the LLVM IR: "
                                  "align 4 of an argument of a call in the LLVM IR")}
MUTANT_LIMITS = {
    "copy_inline": Limit("REFUTED", "UNKNOWN", "no proof, and no counterexample because equal ranges have two rules: G_MEMCPY_INLINE"),
    "copy_local": Limit("REFUTED", "UNKNOWN", "kernel did not discharge the complete claim")}
# These expansions are correct and have no verdict: the reason is an attribute without a model, and it is named.
OPEN = {"copy_two_accesses": "unsupported G_PTR_ADD: instruction flags", "copy_constant": "G_MEMCPY: unsupported memory operand"}


@fx.real_library_check
class Legalizer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.before, cls.after = ((FIXTURE / f"{side}.mir").read_text() for side in ("before", "after"))
        cls.changed = test_memory_kernel.changed_text(cls.after, {n: row[1:3] for n, row in FUNCTIONS.items()})
        (cls.root / "mutant.mir").write_text(cls.changed)
        for name, text in dict(before=cls.before, mutant=cls.changed).items():
            text, count = re.subn(r"    call void @llvm\.mem.*\n    ret void\n", "    unreachable\n", text)
            assert count == len(FUNCTIONS) + len(OPEN), count
            (cls.root / f"{name}-stubs.mir").write_text(text)

        def one(pair):
            old, new = pair
            out = cls.root / new.stem
            run = gmir("diff", old, new, "--forward", "--output", out, env=environment({}))
            kernel = test_memory_kernel.Kernel
            return kernel.report(run, out), kernel.accepted(out)
        old = FIXTURE / "before.mir"
        cls.real, cls.stated, cls.wrong = each(one, ((old, FIXTURE / "after.mir"), (old, cls.root / "mutant.mir"),
                                                     (cls.root / "before-stubs.mir", cls.root / "mutant-stubs.mir")))

    def test_the_provenance_is_complete(self):
        doc = json.loads((FIXTURE / "provenance.json").read_text())
        self.assertEqual(set(doc["files"]), {p.name for p in FIXTURE.iterdir()} - {"provenance.json"})
        for name, row in doc["files"].items():
            self.assertEqual(hashlib.sha256((FIXTURE / name).read_bytes()).hexdigest(), row["sha256"], name)
        self.assertRegex(doc["compiler"]["sha256"], "^[0-9a-f]{64}$")

    def test_the_pass_changed_each_bulk_operation(self):
        for name, (opcode, *_) in FUNCTIONS.items():
            parts = [text[text.index(f"\nname:            {name}\n"):].split("\n...\n")[0] for text in (self.before, self.after)]
            self.assertEqual([f"{opcode} " in x for x in parts], [True, False], name)
            self.assertEqual(["G_STORE " in x for x in parts], [False, True], name)

    def test_the_pass_is_proved_and_replayed(self):
        rows, answers = self.real
        self.assertEqual(set(rows), {*FUNCTIONS, *OPEN})
        for name in FUNCTIONS:
            with self.subTest(name):
                if name in PASS_LIMITS:
                    at_limit(self, rows[name], PASS_LIMITS[name], answers[name])
                    continue
                self.assertEqual((rows[name]["status"], rows[name]["scope"], rows[name]["basis"]),
                                 ("PROVED", "Function", "function-theorem"), rows[name])
                self.assertEqual((answers[name]["status"], answers[name]["claim"]["status"]), ("ACCEPTED", "PROVED"))

    def test_an_attribute_without_a_model_is_the_reason(self):
        for rows, answers in (self.real, self.stated, self.wrong):
            for name, reason in OPEN.items():
                self.assertEqual(rows[name]["status"], "UNSUPPORTED", rows[name])
                self.assertEqual(rows[name]["reason"], reason, name)
                self.assertEqual((answers[name]["status"], answers[name]["claim"]["status"]), ("ACCEPTED", "UNSUPPORTED"))
                self.assertFalse(answers[name].get("function"))

    def test_a_fact_of_the_body_prevents_a_refutation(self):
        rows, answers = self.stated
        for name, (opcode, *_) in FUNCTIONS.items():
            with self.subTest(name):
                self.assertEqual(rows[name]["status"], "UNKNOWN", rows[name])
                self.assertIn("align 4 of an argument of a call in the LLVM IR", rows[name]["reason"])
                self.assertEqual("a call of llvm.memcpy" in rows[name]["reason"], opcode.startswith("G_MEMCPY"), rows[name])
                self.assertEqual((answers[name]["status"], answers[name]["claim"]["status"]), ("ACCEPTED", "UNKNOWN"))

    def test_each_mutant_is_refuted_and_replayed(self):
        rows, answers = self.wrong
        for name, (*_, end) in FUNCTIONS.items():
            with self.subTest(name):
                if name in MUTANT_LIMITS:
                    at_limit(self, rows[name], MUTANT_LIMITS[name], answers[name])
                    continue
                self.assertEqual((rows[name]["status"], rows[name]["scope"]), ("REFUTED", "Function"), rows[name])
                self.assertEqual(rows[name]["function"]["ends"], dict(old="returns", new=end))
                self.assertEqual((answers[name]["status"], answers[name]["claim"]["status"]), ("ACCEPTED", "REFUTED"))

    @unittest.skipUnless(fx.LLC, "no llc: set LLC or PATH")
    def test_each_snapshot_is_valid_mir(self):
        for name, text in dict(before=self.before, after=self.after, mutant=self.changed).items():
            path = self.root / f"verify-{name}.mir"
            path.write_text(text)
            run = subprocess.run([fx.LLC, "-run-pass=none", "-verify-machineinstrs", "-o", os.devnull, path], capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, (name, run.stderr[:3000]))


if __name__ == "__main__":
    unittest.main()
