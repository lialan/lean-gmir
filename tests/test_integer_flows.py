"""Wide integers, partial liveness, the barrier and real Combiner and Legalizer functions (Phase 2.7, 27B13 to 27B18).

`Reference` interprets the MIR text on exact integers and uses nothing of the pipeline. It decides each pair on sampled
inputs. `Wide`, `Legalizer` and `Combiner` run the pairs through `gmir diff` and strict replay.

The Combiner input is the frozen capture tests/gmir/fixtures/24.0.0git/combine-binop. Its two files are untouched output
of `llc`. The Legalizer input is in legalizer_cases.py. A mutant changes one operand, opcode or literal of the output.
"""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import re
import tempfile
import unittest

import legalizer_cases
import region_fixtures as fx
import test_flags
import wide_cases
from flag_cases import PROVED, REFUTED
from region_core.exec import POISON
from test_region_report import environment, replay
from test_regions import gmir
from test_scalar_domains import reference

UNDEFINED = "undefined"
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
# Correct changes without a function proof. In the first one the region reads a producer that is not next to it
# (`try-other-cut`). In the second one the search leaves an open goal for the local statement.
UNPROVED = {"test_and_mask_hi_with_merge_unmerge", "test_or_mask_hi_with_merge_unmerge"}


def width(ty):
    return int(re.fullmatch(r"[si](\d+)", ty)[1])


def parts(name):
    """The 32-bit registers of a physical register."""
    kind = name[1]
    return [f"{kind}{n}" for n in re.findall(r"gpr(\d+)", name)]


def run(lines, given, choose=lambda w: 0):
    """The physical output registers of a straight-line body, by 32-bit register. None is poison.

    `given` has one value for each 32-bit register. `choose` gives the value of each choice.
    """
    regs, sizes, state, written = {}, {}, dict(given), {}
    for line in lines:
        target, _, code = line.rpartition(" = ")
        if not target:
            continue
        names = re.findall(r"%\w+|\$\w+", code)
        if target[0] == "$":
            value, places = regs[names[0]], parts(target)
            assert sizes[names[0]] == 32 * len(places), line
            for k, r in enumerate(places):
                state[r] = written[r] = None if value is None else value >> 32 * k & 0xffffffff
            continue
        defs = [(n, width(t)) for n, t in re.findall(r"(%\w+):_\((\w+)\)", target)]
        *flags, op = re.match(r"(?:[a-z]+ )*[A-Z_0-9]+", code)[0].split()
        out = [w for _, w in defs]
        if op == "COPY" and names[0][0] == "$":
            values = [state[r] for r in parts(names[0])]
            assert out == [32 * len(values)], line
            result = [None if None in values else sum(v << 32 * k for k, v in enumerate(values))]
        elif op == "G_CONSTANT":
            result = [int(code.split()[-1]) % (1 << out[0])]
        elif op == "G_IMPLICIT_DEF":
            result = [choose(out[0])]
        else:
            args, widths = [regs[n] for n in names], [sizes[n] for n in names]
            result = apply(op, flags, out, args, widths, code, choose)
            if result == UNDEFINED:
                return UNDEFINED
        for (n, w), v in zip(defs, result, strict=True):
            assert v is None or 0 <= v < 1 << w, (line, v)
            regs[n], sizes[n] = v, w
    return written


def apply(op, flags, out, args, widths, code, choose):
    w = out[0]
    if op == "COPY":
        return args
    if op == "G_FREEZE":
        return [choose(w) if args[0] is None else args[0]]
    if op == "G_ANYEXT":
        return [None if args[0] is None else choose(w - widths[0]) << widths[0] | args[0]]
    if op == "G_MERGE_VALUES":
        return [None if None in args else sum(v << widths[0] * k for k, v in enumerate(args))]
    if op == "G_UNMERGE_VALUES":
        assert sum(out) == widths[0], code
        return [None if args[0] is None else args[0] >> w * k & (1 << w) - 1 for k in range(len(out))]
    if flags:
        assert op in ("G_ADD", "G_SUB", "G_MUL", "G_SHL"), code
        return [test_flags.value(op, flags, w, args, widths)]
    key = op
    if op == "G_ICMP":
        key += ":" + re.search(r"intpred\((\w+)\)", code)[1]
    found = reference(key, widths, out, args)
    return UNDEFINED if found == test_flags.TRAP else list(found)


def allowed(source, target):
    return source == UNDEFINED or target != UNDEFINED and all(v is None or v == target[k] for k, v in source.items())


def inputs(lines):
    return sorted({r for line in lines if re.search(r"= COPY \$", line) for r in parts(line.rpartition("COPY ")[2])})


def disagreements(source, target, rng, count=400):
    """Sampled inputs whose target result no source execution permits. Only a target may have a choice here."""
    names, limits = inputs(source + target), (0, 1, 2, 0x7fff, 0x8000, 0xffff, (1 << 31) - 1, 1 << 31, (1 << 32) - 2, (1 << 32) - 1)
    bad = []
    for k in range(count):
        given = {n: rng.choice(limits) if rng.random() < 0.6 else rng.getrandbits(32) for n in names}
        if k < len(limits):
            given = dict.fromkeys(names, limits[k])
        old = run(source, given)
        if old != run(source, given, lambda w: (1 << w) - 1):
            # The source permits several results. The sampled target result must be one with the same fixed bits.
            low, high = old, run(source, given, lambda w: (1 << w) - 1)
            new = run(target, given)
            if any(None not in (a, b) and (new[r] is None or (new[r] ^ a) & ~(a ^ b)) for r, a, b in
                   ((r, low[r], high[r]) for r in low)):
                bad.append(given)
        elif not all(allowed(old, run(target, given, choose)) for choose in (lambda w: 0, lambda w: (1 << w) - 1)):
            bad.append(given)
    return bad


def functions(path):
    """The bodies of a MIR file by function."""
    out = {}
    for doc in re.split(r"^---\n", path.read_text(), flags=re.M):
        if name := re.search(r"^name: +(\S+)$", doc, re.M):
            body = doc.partition("body: ")[2].partition("\n...")[0]
            out[name[1]] = [s.strip() for s in body.splitlines()[1:] if s.strip()]
    return out


def combiner():
    """name: (input body, output body, expected verdict), with the mutants."""
    before, after = functions(CAPTURE / "before.mir"), functions(CAPTURE / "after.mir")
    out = {n: (before[n], after[n], PROVED) for n in before}
    for name, (old, new) in MUTANTS.items():
        assert sum(s.count(old) for s in after[name]) == 1, (name, old)
        out[name + "_mutant"] = before[name], [s.replace(old, new) for s in after[name]], REFUTED
    return out


class Reference(unittest.TestCase):
    def test_the_expected_verdicts(self):
        rng = random.Random(7)
        for group in (wide_cases.build(), legalizer_cases.build(), combiner()):
            for name, (source, target, expected) in group.items():
                if name in ("barrier_is_no_freeze", "undef_high_half"):
                    continue  # `test_choices` has these pairs. Their source has a choice.
                with self.subTest(name):
                    bad = disagreements(list(source), list(target), rng)
                    self.assertEqual(bool(bad), expected == REFUTED, bad[:1])

    def test_choices(self):
        cases = wide_cases.build()
        source, target, _ = cases["barrier_is_no_freeze"]
        given = dict.fromkeys(inputs(source), (1 << 32) - 1)
        self.assertEqual([*run(target, given).values()], [None])
        for value in (0, 255):
            self.assertEqual([*run(source, given, lambda w: value).values()], [value])
        source, target, _ = cases["undef_high_half"]
        given = dict.fromkeys(inputs(source), 0x10)
        self.assertEqual([*run(target, given).values()], [0])
        self.assertTrue(all(run(source, given, lambda w: k)["v0"] & 0xff == 0x10 for k in range(1 << 8)))

    def test_the_examples_of_the_assignment(self):
        """0x00000000ffffffff + 1 needs the carry of the low word."""
        source, target, _ = legalizer_cases.build()["add_s96"]
        given = dict(v0=0xffffffff, v1=0, v2=0, v3=1, v4=0, v5=0)
        self.assertEqual(run(source, given), dict(v0=0, v1=1, v2=0))
        self.assertEqual(run(target, given), run(source, given))


class Pairs(test_flags.Pairs):
    """The production run of `test_flags.Pairs`. The counterexamples and samples are checked with `run` of this file."""

    def test_the_verdicts_agree_with_langref(self):
        for name, (source, target, expected) in self.cases.items():
            if expected != REFUTED or name in ("barrier_is_no_freeze", "undef_high_half", "anyext_low_part"):
                continue  # `Reference` decides the other pairs, and these three have a choice in the source.
            with self.subTest(name):
                # The input of the kernel theorem is a counterexample here too. A register without a value is poison.
                given = dict.fromkeys(inputs([*source, *target]))
                for place, value in self.rows[name]["function"]["inputs"].items():
                    for k, r in enumerate(parts(place)):
                        given[r] = None if value in (None, POISON) else value >> 32 * k & 0xffffffff
                self.assertFalse(allowed(run(source, given), run(target, given)), given)


@fx.real_library_check
class Wide(Pairs, unittest.TestCase):
    CASES = wide_cases
    SHARDS = 6


@fx.real_library_check
class Legalizer(Pairs, unittest.TestCase):
    CASES = legalizer_cases
    SHARDS = 4


@fx.real_library_check
class Combiner(unittest.TestCase):
    """The untouched capture, and the same capture with one changed operand in some functions."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name)
        text = (CAPTURE / "after.mir").read_text()
        docs = re.split(r"(?m)^(?=---\n)", text)
        for k, doc in enumerate(docs):
            name = re.search(r"^name: +(\S+)$", doc, re.M)
            if name and name[1] in MUTANTS:
                old, new = MUTANTS[name[1]]
                assert doc.count(old) == 1, name[1]
                docs[k] = doc.replace(old, new)
        (cls.root / "mutant.mir").write_text("".join(docs))

        def side(key, after):
            out = cls.root / key
            done = gmir("diff", CAPTURE / "before.mir", after, "--forward", "--output", out, env=environment({}))
            if done.returncode:
                raise AssertionError(done.stdout + done.stderr)
            code, answer, err = replay(out)
            if code:
                raise AssertionError(err)
            rows = json.loads((out / "report.json").read_text())["functions"]
            return rows, {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in answer["manifests"]}
        with ThreadPoolExecutor(2) as pool:
            found = list(pool.map(side, ("real", "mutant"), (CAPTURE / "after.mir", cls.root / "mutant.mir")))
        cls.rows, cls.replays = (dict(zip(("real", "mutant"), x)) for x in zip(*found))

    def test_the_real_transformations_are_proved(self):
        rows = self.rows["real"]
        self.assertEqual(set(functions(CAPTURE / "after.mir")) - UNCHANGED, {n for n in rows if n not in UNCHANGED})
        for name, row in rows.items():
            if name in UNPROVED:
                self.assertNotIn(row["status"], (PROVED, REFUTED), name)
            elif name not in UNCHANGED:
                with self.subTest(name):
                    self.assertEqual((row["status"], row["scope"], row["function"]["axioms"]),
                                     (PROVED, "Function", test_flags.AXIOMS), row.get("reason"))

    def test_each_mutant_is_refuted(self):
        before, after = functions(CAPTURE / "before.mir"), functions(self.root / "mutant.mir")
        for name in MUTANTS:
            with self.subTest(name):
                row = self.rows["mutant"][name]
                self.assertEqual((row["status"], row["function"]["status"]), (REFUTED, REFUTED), row.get("reason"))
                given = dict.fromkeys(inputs(before[name] + after[name]))
                for place, value in row["function"]["inputs"].items():
                    for k, r in enumerate(parts(place)):
                        given[r] = value >> 32 * k & 0xffffffff
                self.assertFalse(allowed(run(before[name], given), run(after[name], given)), given)

    def test_strict_replay(self):
        for key, rows in self.rows.items():
            for name in set(rows) - UNCHANGED:
                with self.subTest(key=key, name=name):
                    again, want = self.replays[key][name], REFUTED if key == "mutant" and name in MUTANTS else PROVED
                    if name in UNPROVED and want == PROVED:
                        self.assertEqual(again["claim"]["status"], rows[name]["status"])
                        self.assertFalse(again["function"])
                        continue
                    self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
                                     ("ACCEPTED", want, want))


if __name__ == "__main__":
    unittest.main()
