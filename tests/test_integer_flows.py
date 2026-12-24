"""Wide integers, partial liveness, the barrier and real Combiner and Legalizer functions (Phase 2.7, 27B13 to 27B18).

`Reference` interprets the MIR text on exact integers and uses nothing of the pipeline. It decides each pair on sampled
inputs. `Wide`, `Legalizer` and `Combiner` run the pairs through `gmir diff` and strict replay.

The Combiner input is the frozen capture tests/gmir/fixtures/24.0.0git/combine-binop. Its two files are untouched output
of `llc`. `RealLegalizer` has the same for the Legalizer: tests/gmir/fixtures/24.0.0git/legalizer-integer, with the dump
frames of the pass and the identity of the compiler. `RealCarry` has the same for legalizer-carry, a run on a test of LLVM
with a chain of carries. `Legalizer` has more functions, from the recorded output in the tests of LLVM (legalizer_cases.py).
A mutant changes one operand, opcode or literal of the output.
"""
import hashlib
import json
from pathlib import Path
import random
import re
import tempfile
import types
import unittest

import legal_mir
import legal_pairs
import legalizer_cases
import region_fixtures as fx
import region_capture
import scalar_cases
import test_flags
import test_multi_result
import wide_cases
from flag_cases import PROVED, REFUTED
from region_core.exec import POISON
from slots import each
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
# A correct change without a function proof: the search leaves an open goal for the local statement.
UNPROVED = {"test_or_mask_hi_with_merge_unmerge"}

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
# Correct changes without a function proof: free bits of a G_ANYEXT after arithmetic.
LEGALIZED_UNPROVED = {"add_i8", "sub_i8", "mul_i8", "add_nuw_i8", "shl_i8", "lshr_i8", "ashr_i8", "freeze_i8"}

# The same for the frozen Legalizer capture of legalize-add.mir: 96-bit addition as a chain of carries.
CARRY = fx.FROZEN / "legalizer-carry"
CARRY_MUTANTS = {"test_add_s96": ("G_UADDE %5, %8, %12", "G_UADDE %5, %8, %10")}  # The carry of the wrong word.
CARRY_LEGAL = {"test_add_s32", "test_add_s16", "test_add_v2s16", "test_add_s64"}
# Correct changes without a function proof. The first one has a vector of an odd number of lanes. The second one has free
# bits of a G_ANYEXT after arithmetic.
CARRY_UNPROVED = {"test_add_v3s16", "test_add_s7"}


def width(ty):
    """The width of a type. A register of a floating-point type has the bits of its value."""
    return int(re.fullmatch(r"(?:[sif]|bf)(\d+)", ty)[1])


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
            # A narrow value has the low bits here (`scalar_cases.copies`).
            assert out[0] <= 32 * len(values), line
            result = [None if None in values else sum(v << 32 * k for k, v in enumerate(values)) & (1 << out[0]) - 1]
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
    if op == "G_BITCAST":
        assert widths == out, code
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
    if op in ("G_SEXT_INREG", "G_EXTRACT", "G_INSERT"):
        if None in args:
            return [None]
        n = int(code.rpartition(", ")[2])
        if op == "G_SEXT_INREG":
            low = args[0] & (1 << n) - 1
            return [(low - (low >> n - 1 << n)) % (1 << w)]
        if op == "G_EXTRACT":
            return [args[0] >> n & (1 << w) - 1]
        return [args[0] & ~((1 << widths[1]) - 1 << n) | args[1] << n]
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


def permitted(source, target, given, choose=lambda w: 0):
    """The target result is a result of the source. Both sides start with `given`, and `choose` gives the choices of the target.

    Each choice of the source is a number of bits. The result of the source must be linear in these bits for exclusive or, as in
    the cases here: then each bit of a result is fixed, or it is the exclusive or of some choices. `run` checks this on pairs of bits.
    """
    sizes = []
    zero = run(source, given, lambda w: sizes.append(w) or 0)
    new = run(target, given, choose)
    if UNDEFINED in (zero, new) or None in zero.values() or not sizes:
        assert zero == run(source, given, lambda w: (1 << w) - 1), "a choice decides about a value"
        return allowed(zero, new)
    total = sum(sizes)

    def chosen(bits):
        rest = iter(sizes)

        def choose(w):
            nonlocal bits
            assert next(rest) == w, "a choice decides about the next choice"
            bits, value = bits >> w, bits & (1 << w) - 1
            return value
        return join(run(source, given, choose))

    def join(state):
        return sum(v << 32 * k for k, (_, v) in enumerate(sorted(state.items())))
    base = join(zero)
    steps = [chosen(1 << k) ^ base for k in range(total)]
    for a in range(total):
        for b in range(a):
            assert chosen(1 << a | 1 << b) == base ^ steps[a] ^ steps[b], "the choices are not independent"
    if None in new.values():
        return False
    # Gaussian elimination: the difference must be an exclusive or of the steps.
    rest, basis = join(new) ^ base, []
    for x in steps:
        for y in basis:
            x = min(x, x ^ y)
        if x:
            basis.append(x)
    for y in sorted(basis, reverse=True):
        rest = min(rest, rest ^ y)
    return rest == 0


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


def captured(directory, mutants):
    """name: (input body, output body, expected verdict) of a frozen capture, with the mutants and without vectors."""
    before, after = functions(directory / "before.mir"), functions(directory / "after.mir")
    out = {n: (before[n], after[n], PROVED) for n in before if not any(re.search(r"<\d+ x ", s) for s in before[n])}
    for name, (old, new) in mutants.items():
        assert sum(s.count(old) for s in after[name]) == 1, (name, old)
        out[name + "_mutant"] = before[name], [s.replace(old, new) for s in after[name]], REFUTED
    return out


class Reference(unittest.TestCase):
    def test_the_expected_verdicts(self):
        rng = random.Random(7)
        for group in (wide_cases.build(), legalizer_cases.build(), captured(CAPTURE, MUTANTS),
                      captured(LEGALIZED, LEGALIZED_MUTANTS), captured(CARRY, CARRY_MUTANTS)):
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
        # `permitted` says the same as each choice of the source, also for a target that is one of them.
        source, target, _ = cases["undef_high_half"]
        for value in (0x10, 0x23, 0xff, 0x1ff):
            given = dict.fromkeys(inputs(source), value)
            every = [run(source, given, lambda w: k) for k in range(1 << 8)]
            for goal in (target, target[:1] + target[-1:], [s.replace("i32 15", "i32 255") for s in target], [s.replace("i32 15", "i32 4095") for s in target]):
                goal = [s.replace("%3(i32)", "%0(i32)") for s in goal] if len(goal) == 2 else goal
                with self.subTest(value=value, goal=goal):
                    self.assertEqual(permitted(source, goal, given), run(goal, given) in every)

    def test_the_examples_of_the_assignment(self):
        """0x00000000ffffffff + 1 needs the carry of the low word."""
        source, target, _ = legalizer_cases.build()["add_s96"]
        given = dict(v0=0xffffffff, v1=0, v2=0, v3=1, v4=0, v5=0)
        self.assertEqual(run(source, given), dict(v0=0, v1=1, v2=0))
        self.assertEqual(run(target, given), run(source, given))
        # The same example with 64 bits. The correct chain gives the high word 1, and the chain without the carry gives 0.
        given = dict(v0=0xffffffff, v1=0, v2=1, v3=0)
        for name, high in (("wide_add", 1), ("broken_add", 0)):
            source, target = (legal_mir.wide(x) for x in test_multi_result.cases()[name])
            with self.subTest(name):
                self.assertEqual([*run(source, given).values()], [0, 1])
                self.assertEqual([*run(target, given).values()], [0, high])


class Pairs(legal_pairs.Verified, test_flags.Pairs):
    """The production run of `test_flags.Pairs`. The counterexamples and samples are checked with `run` of this file."""

    def test_the_verdicts_agree_with_langref(self):
        """No result of the source permits the result of the target. Three sources have a choice (`permitted`)."""
        for name, (source, target, expected) in self.cases.items():
            if expected != REFUTED:
                continue  # `Reference` decides the other pairs.
            with self.subTest(name):
                # The input of the kernel theorem is a counterexample here too. A register without a value is poison.
                given = dict.fromkeys(inputs([*source, *target]))
                for place, value in self.rows[name]["function"]["inputs"].items():
                    for k, r in enumerate(parts(place)):
                        given[r] = None if value in (None, POISON) else value >> 32 * k & 0xffffffff
                self.assertFalse(permitted(source, target, given), given)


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
    PREFIX = ""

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
            if done.returncode:
                raise AssertionError(done.stdout + done.stderr)
            code, answer, err = replay(out)
            if code:
                raise AssertionError(err)
            rows = json.loads((out / "report.json").read_text())["functions"]
            return ({n.removeprefix(cls.PREFIX): r for n, r in rows.items() if n.startswith(cls.PREFIX)},
                    {x["evidence"].split("/")[-1].split("-", 1)[1]: x for x in answer["manifests"]})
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
                    self.assertEqual((row["status"], row["scope"], row["function"]["axioms"]),
                                     (PROVED, "Function", test_flags.AXIOMS), row.get("reason"))

    def test_each_mutant_is_refuted(self):
        before, after = functions(self.DIRECTORY / "before.mir"), functions(self.root / "mutant.mir")
        for name in self.MUTANTS:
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
            for name in set(rows) - self.UNCHANGED:
                with self.subTest(key=key, name=name):
                    again, want = self.replays[key][name], REFUTED if key == "mutant" and name in self.MUTANTS else PROVED
                    if name in self.UNPROVED and want == PROVED:
                        self.assertEqual(again["claim"]["status"], rows[name]["status"])
                        self.assertFalse(again["function"])
                        continue
                    self.assertEqual((again["status"], again["claim"]["status"], again["function"]["status"]),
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
    """The complete capture through `gmir offline`. The evidence has the compiler identity of identity.json.

    The untouched side includes the log, so the tool compares both files with the dump frames of the pass. A mutant has
    no log, because no pass wrote it.
    """
    DIRECTORY, MUTANTS, UNCHANGED, UNPROVED = LEGALIZED, LEGALIZED_MUTANTS, LEGAL, LEGALIZED_UNPROVED
    PREFIX = "base.after_refines_base.before:"

    @classmethod
    def verify(cls, key, after, out):
        sides = dict(before=(cls.DIRECTORY / "before.mir").read_text(), after=after.read_text())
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
        texts = fx.saved(self.DIRECTORY.name)
        before, after = functions(self.DIRECTORY / "before.mir"), functions(self.DIRECTORY / "after.mir")
        for name in before:
            with self.subTest(name):
                found = region_capture.pair_check(texts["before"], texts["after"], texts["log"], name, passes=["legalizer"])
                self.assertEqual(found["status"], "pass", found)
                self.assertEqual(before[name] != after[name], name not in self.UNCHANGED)
        # The evidence names this compiler, and its own pair check has the same result.
        compiler = json.loads((fx.FROZEN / "identity.json").read_text())["llc"]
        records = [json.loads(x.read_text()) for x in (self.root / "real/evidence").glob("*/capture.json")]
        records = {r["pairing"]["function"]: r for r in records if r["pairing"]["function"] in before}
        self.assertEqual(records.keys(), before.keys())
        for name, r in records.items():
            with self.subTest(name):
                self.assertEqual((r["captureCompiler"]["sha256"], r["pairCheck"]["status"]), (compiler["sha256"], "pass"))


@fx.real_library_check
class RealCarry(RealLegalizer):
    """The capture of legalize-add.mir. The mutant of `test_add_s96` has one wrong carry operand."""
    DIRECTORY, MUTANTS, UNCHANGED, UNPROVED = CARRY, CARRY_MUTANTS, CARRY_LEGAL, CARRY_UNPROVED


if __name__ == "__main__":
    unittest.main()
