"""Wide integers, partial liveness, the barrier and real Combiner and Legalizer functions (Phase 2.7, 27B13 to 27B18).

`Wide`, `Legalizer` and `Combiner` run the pairs through `gmir diff` and strict replay.

The Combiner input is the frozen capture tests/gmir/fixtures/24.0.0git/combine-binop. Its two files are untouched output
of `llc`. `RealLegalizer` has the same for the Legalizer: tests/gmir/fixtures/24.0.0git/legalizer-integer, with the dump
frames of the pass and the identity of the compiler. `RealCarry` has the same for legalizer-carry, a run on a test of LLVM
with a chain of carries. `Legalizer` has more functions, from the recorded output in the tests of LLVM (legalizer_cases.py).
A mutant changes one operand, opcode or literal of the output.
"""
import hashlib
from pathlib import Path
import re
import tempfile
import types
import unittest

import legal_pairs
import legalizer_cases
import native_report
import region_fixtures as fx
import scalar_cases
import test_flags
import wide_cases
from flag_cases import PROVED, REFUTED
from slots import each
from gmir_cli import environment, gmir, replay
CAPTURE = fx.FROZEN / "combine-binop"
# Function: (old text, new text) of its mutant in the recorded output.
MUTANTS = {
    "test_and_mask_hi_rhs": ("G_CONSTANT i32 0", "G_CONSTANT i32 1"),
    "test_and_mask_hi_lhs": ("%8(i32), %5(i32)", "%6(i32), %5(i32)"),
    "test_and_mask_hi_48bit_mask_rhs": ("i32 -65536", "i32 -65535"),
    "test_and_mask_lo_rhs": ("G_ZEXT", "G_SEXT"),
    "test_and_mask_lo_36bit_mask_rhs": ("%8(i32), %3(i32)", "%3(i32), %8(i32)"),
    "test_and_mask_hi_with_merge_unmerge": ("$sgpr1 = COPY %1(i32)", "$sgpr1 = COPY %10(i32)"),
    "test_or_mask_hi_rhs": ("i32 -1", "i32 -2"),
    "test_or_mask_lo_rhs": ("%6(i32), %7(i32)", "%7(i32), %6(i32)"),
    "test_and_both_constants": ("i64 591751049", "i64 591751048"),
}
# The Combiner does not change this function.
UNCHANGED = {"test_and_mask_hi_16bit_mask_rhs"}
UNPROVED = set()

# The same for the frozen Legalizer capture.
LEGALIZED = fx.FROZEN / "legalizer-integer"
LEGALIZED_MUTANTS = {
    "add_i17": ("G_SEXT_INREG %8, 17", "G_SEXT_INREG %8, 16"),
    "and_i8": ("i32 255", "i32 127"),
    "select_i8": ("%7, %8", "%8, %7"),
    "saddo": ("G_XOR %8, %7", "G_OR %8, %7"),  # The overflow bit. The sum stays correct.
    "ssubo": ("intpred(slt), %0(i32), %1", "intpred(sle), %0(i32), %1"),
    "umulo": ("G_UMULH", "G_SMULH"),
    "smulo": ("i32 31", "i32 30"),
    "insert_i32": ("%3(i32), %1(i32)", "%4(i32), %1(i32)"),  # The low half.
    "unmerge_i8": ("i32 16", "i32 8"),
}
# The Legalizer does not change these functions.
LEGAL = {"add_i64", "sub_i64", "and_i64", "xor_i64", "shl_i16", "zext_i64", "sext_i64"}
LEGALIZED_UNPROVED = set()

# The same for the frozen Legalizer capture of legalize-add.mir: 96-bit addition as a chain of carries.
CARRY = fx.FROZEN / "legalizer-carry"
CARRY_MUTANTS = {"test_add_s96": ("G_UADDE %5, %8, %12", "G_UADDE %5, %8, %10")}  # The carry of the wrong word.
CARRY_LEGAL = {"test_add_s32", "test_add_s16", "test_add_v2s16", "test_add_s64"}
# A vector with an odd number of lanes.
CARRY_UNPROVED = {"test_add_v3s16"}


def functions(path):
    """The bodies of a MIR file by function."""
    return functions_of(path.read_text())


def functions_of(text):
    out = {}
    for doc in re.split(r"^---\n", text, flags=re.M):
        if name := re.search(r"^name: +(\S+)$", doc, re.M):
            body = doc.partition("body: ")[2].partition("\n...")[0]
            out[name[1]] = [s.strip() for s in body.splitlines()[1:] if s.strip()]
    return out


def mutated(text, mutants):
    """The output of a pass with one changed place in each function of `mutants`."""
    docs = re.split(r"(?m)^(?=---\n)", text)
    for k, doc in enumerate(docs):
        name = re.search(r"^name: +(\S+)$", doc, re.M)
        if name and name[1] in mutants:
            old, new = mutants[name[1]]
            assert doc.count(old) == 1, name[1]
            docs[k] = doc.replace(old, new)
    return "".join(docs)


def entered(text):
    """The same file with the live-ins of each function. The frozen files have none, and the driver reads no register without one."""
    head, *docs = re.split(r"(?m)^(?=---\n)", text)
    for k, doc in enumerate(docs):
        top, start, body = doc.partition("  bb.0:\n")
        if start and "liveins:" not in body:
            used = fx.read_first([s.strip() for s in ["bb.0:", *body.splitlines()] if s.strip() != "..."])
            docs[k] = f"{top}{start}    liveins: {', '.join(used)}\n{body}"
    return head + "".join(docs)


class Pairs(legal_pairs.Verified, test_flags.Pairs):
    """The production run of `test_flags.Pairs`. The certified counterexamples are checked with `run` of this file."""


@fx.real_library_check
class Wide(Pairs, unittest.TestCase):
    CASES = wide_cases
    SHARDS = 6


@fx.real_library_check
class Legalizer(Pairs, unittest.TestCase):
    CASES = legalizer_cases
    SHARDS = 4


@fx.real_library_check
class Copies(Pairs, unittest.TestCase):
    """27B01: a COPY of a narrow value from a register."""
    CASES = types.SimpleNamespace(build=scalar_cases.copies)
    MODULE = staticmethod(lambda functions: legal_pairs.text(functions, full=False))
    SHARDS = 1


@fx.real_library_check
class Captured:
    """An untouched capture, and the same capture with one changed operand in some functions."""
    DIRECTORY = MUTANTS = UNCHANGED = UNPROVED = None

    @classmethod
    def verify(cls, key, after, out):
        """Run the production command on the file before the pass and the file `after`."""
        raise NotImplementedError

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        (cls.root / "mutant.mir").write_text(mutated((cls.DIRECTORY / "after.mir").read_text(), cls.MUTANTS))

        def side(item):
            key, after = item
            out = cls.root / key
            done = cls.verify(key, after, out)
            native_report.completed(done)
            code, answer, err = replay(out)
            if code:
                raise AssertionError(err)
            return native_report.functions(out), {x["name"]: x for x in native_report.manifests(out, answer)}
        found = each(side, (("real", cls.DIRECTORY / "after.mir"), ("mutant", cls.root / "mutant.mir")))
        cls.rows, cls.replays = (dict(zip(("real", "mutant"), x)) for x in zip(*found))

    def test_the_real_transformations_are_proved(self):
        rows, names = self.rows["real"], set(functions(self.DIRECTORY / "after.mir"))
        self.assertEqual(names - self.UNCHANGED, rows.keys() - self.UNCHANGED)
        self.assertLessEqual(self.MUTANTS.keys(), names - self.UNCHANGED - self.UNPROVED)
        for name, row in rows.items():
            with self.subTest(name):
                if name in self.UNPROVED:
                    self.assertNotIn(row["status"], (PROVED, REFUTED))
                elif name in self.UNCHANGED:
                    self.assertNotEqual(row["status"], REFUTED)
                else:
                    self.assertEqual((row["status"], row["scope"], (row["function"] or {}).get("axioms")),
                                     (PROVED, "Function", test_flags.AXIOMS), row.get("reason"))

    def test_each_mutant_is_refuted(self):
        for name in self.MUTANTS:
            with self.subTest(name):
                row = self.rows["mutant"][name]
                self.assertEqual((row["status"], (row["function"] or {}).get("status")), (REFUTED, REFUTED), row.get("reason"))

    def test_strict_replay(self):
        for key, rows in self.rows.items():
            for name in set(rows) - self.UNCHANGED:
                with self.subTest(key=key, name=name):
                    again, want = self.replays[key][name], REFUTED if key == "mutant" and name in self.MUTANTS else PROVED
                    if name in self.UNPROVED and want == PROVED:
                        self.assertEqual(again["claim"]["status"], rows[name]["status"])
                        self.assertFalse(again["function"])
                        continue
                    self.assertEqual((again["status"], again["claim"]["status"], (again["function"] or {}).get("status")),
                                     ("ACCEPTED", want, want))


@fx.real_library_check
class Combiner(Captured, unittest.TestCase):
    """The two files of the capture through `gmir diff`."""
    DIRECTORY, MUTANTS, UNCHANGED, UNPROVED = CAPTURE, MUTANTS, UNCHANGED, UNPROVED

    @classmethod
    def verify(cls, key, after, out):
        return gmir("diff", CAPTURE / "before.mir", after, "--forward", "--output", out, env=environment({}))


@fx.real_library_check
class RealLegalizer(Captured, unittest.TestCase):
    """The complete capture through `gmir offline`, with the live-ins that the frozen files do not have.

    The untouched side includes the log, so the tool compares both files with the dump frames of the pass. A mutant has
    no log, because no pass wrote it.
    """
    DIRECTORY, MUTANTS, UNCHANGED, UNPROVED = LEGALIZED, LEGALIZED_MUTANTS, LEGAL, LEGALIZED_UNPROVED

    @classmethod
    def verify(cls, key, after, out):
        texts = fx.same_inputs(entered((cls.DIRECTORY / "before.mir").read_text()), entered(after.read_text()))
        sides = dict(zip(("before", "after"), texts, strict=True))
        if key == "real":
            sides["log"] = (cls.DIRECTORY / "pass.log").read_text()
        source = fx.offline(cls.root / ("in-" + key), dict(base=sides), name="legalizer")
        return gmir("offline", source, "--output", out, env=environment({}))

    def test_the_capture_is_one_run_of_the_legalizer(self):
        lines = (self.DIRECTORY / "SHA256SUMS").read_text().splitlines()
        self.assertEqual({x.split()[1] for x in lines}, {"input.mir", "before.mir", "after.mir", "pass.log"})
        for line in lines:
            sha, file = line.split()
            self.assertEqual(hashlib.sha256((self.DIRECTORY / file).read_bytes()).hexdigest(), sha, file)
        before, after = functions(self.DIRECTORY / "before.mir"), functions(self.DIRECTORY / "after.mir")
        self.assertEqual(self.rows["real"].keys(), before.keys())
        for name, row in self.rows["real"].items():
            with self.subTest(name):
                self.assertEqual((row["captureSource"], row["pairCheck"]), ("paired-replay", "pass"))
                self.assertEqual(before[name] != after[name], name not in self.UNCHANGED)
        # No log pairs the two files of the mutants.
        for name, row in self.rows["mutant"].items():
            with self.subTest(name, side="mutant"):
                self.assertEqual((row["captureSource"], row["pairCheck"]), ("supplied", "not-run"))


@fx.real_library_check
class RealCarry(RealLegalizer):
    """The capture of legalize-add.mir. The mutant of `test_add_s96` has one wrong carry operand."""
    DIRECTORY, MUTANTS, UNCHANGED, UNPROVED = CARRY, CARRY_MUTANTS, CARRY_LEGAL, CARRY_UNPROVED


if __name__ == "__main__":
    unittest.main()
