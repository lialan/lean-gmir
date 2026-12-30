"""One proof and one refutation in production for each scalar opcode of the function model (Phase 2.7, 27B01, 27B16).

`Inventory` compares the pairs with the opcode list of test_scalar_forms.py. `Production` runs them through
`gmir diff` and strict replay. The definitions below use unbounded integers and lists of bits, and nothing of the
pipeline.
"""
import functools
import json
from pathlib import Path
import re
import tempfile
import types
from typing import NamedTuple
import unittest
from unittest import mock

import bit_cases
import choice_cases
import division_cases
import field_cases
import fixed_cases
import flag_cases
import join_cases
import legal_pairs
import legalizer_cases
import native_report
import region_fixtures as fx
import rounding_cases
import scalar_cases
import shift_cases
import test_fields
import test_flags
import test_multi_result
import wide_cases
from region_graph import PAIRS, opcode_table
from test_fields import join, split
from test_fixed_point import Readings
from test_flags import signed
from test_region_report import environment
from test_regions import gmir
from test_scalar_forms import FAMILIES, OPEN, ABSENT
from worker import HEADER

PREDICATES = dict(eq=int.__eq__, ne=int.__ne__, lt=int.__lt__, gt=int.__gt__, le=int.__le__, ge=int.__ge__)


def limits(w, sign):
    return (-(1 << w - 1), (1 << w - 1) - 1) if sign else (0, (1 << w) - 1)


def clamp(x, w, sign):
    low, high = limits(w, sign)
    return min(max(x, low), high)


def leading(bits):
    """The number of equal bits at the start of the list, for the value of its first bit."""
    return next((k for k, b in enumerate(bits) if b != bits[0]), len(bits))


def carryless(a, b, w):
    bits = [0] * (2 * w)
    for i, x in enumerate(split(a, w)):
        for j, y in enumerate(split(b, w)):
            bits[i + j] ^= x & y
    return bits


def zeros(bits):
    return next((k for k, b in enumerate(bits) if b), len(bits))


def integers(sign, f):
    """An operation on the operands as integers."""
    return lambda w, args, sizes: f(*(signed(x, v) if sign else x for x, v in zip(args, sizes)), w)


def funnel(w, high, low, amount, left):
    bits, n = split(low, w) + split(high, w), amount % w
    return join(bits[w - n:2 * w - n] if left else bits[n:n + w])


OPERATIONS = {
    "G_ABS": integers(True, lambda a, w: abs(a)),
    "G_ABDS": integers(True, lambda a, b, w: abs(a - b)), "G_ABDU": integers(False, lambda a, b, w: abs(a - b)),
    "G_SMIN": integers(True, lambda a, b, w: min(a, b)), "G_SMAX": integers(True, lambda a, b, w: max(a, b)),
    "G_UMIN": integers(False, lambda a, b, w: min(a, b)), "G_UMAX": integers(False, lambda a, b, w: max(a, b)),
    "G_SAVGFLOOR": integers(True, lambda a, b, w: (a + b) // 2), "G_UAVGFLOOR": integers(False, lambda a, b, w: (a + b) // 2),
    "G_SAVGCEIL": integers(True, lambda a, b, w: -(-(a + b) // 2)), "G_UAVGCEIL": integers(False, lambda a, b, w: -(-(a + b) // 2)),
    "G_SCMP": integers(True, lambda a, b, w: (a > b) - (a < b)), "G_UCMP": integers(False, lambda a, b, w: (a > b) - (a < b)),
    "G_SMULH": integers(True, lambda a, b, w: a * b // 2 ** w), "G_UMULH": integers(False, lambda a, b, w: a * b // 2 ** w),
    "G_SADDSAT": integers(True, lambda a, b, w: clamp(a + b, w, True)), "G_UADDSAT": integers(False, lambda a, b, w: clamp(a + b, w, False)),
    "G_SSUBSAT": integers(True, lambda a, b, w: clamp(a - b, w, True)), "G_USUBSAT": integers(False, lambda a, b, w: clamp(a - b, w, False)),
    # The amount is unsigned and below the width in all pairs here.
    "G_SSHLSAT": lambda w, args, sizes: clamp(signed(args[0], w) * 2 ** args[1], w, True),
    "G_USHLSAT": lambda w, args, sizes: clamp(args[0] * 2 ** args[1], w, False),
    "G_TRUNC_SSAT_S": integers(True, lambda a, w: clamp(a, w, True)), "G_TRUNC_SSAT_U": integers(True, lambda a, w: clamp(a, w, False)),
    "G_TRUNC_USAT_U": integers(False, lambda a, w: clamp(a, w, False)),
    "G_FSHL": lambda w, args, sizes: funnel(w, *args, True), "G_FSHR": lambda w, args, sizes: funnel(w, *args, False),
    "G_ROTL": lambda w, args, sizes: funnel(w, args[0], *args, True), "G_ROTR": lambda w, args, sizes: funnel(w, args[0], *args, False),
    "G_CTPOP": lambda w, args, sizes: sum(split(args[0], sizes[0])),
    "G_CTLZ": lambda w, args, sizes: zeros(split(args[0], sizes[0])[::-1]), "G_CTTZ": lambda w, args, sizes: zeros(split(args[0], sizes[0])),
    "G_CTLZ_ZERO_POISON": lambda w, args, sizes: zeros(split(args[0], sizes[0])[::-1]) if args[0] else None,
    "G_CTTZ_ZERO_POISON": lambda w, args, sizes: zeros(split(args[0], sizes[0])) if args[0] else None,
    # The copies of the sign bit after the sign bit.
    "G_CTLS": lambda w, args, sizes: leading(split(args[0], sizes[0])[::-1]) - 1,
    "G_BITREVERSE": lambda w, args, sizes: join(split(args[0], w)[::-1]),
    "G_BSWAP": lambda w, args, sizes: int.from_bytes(args[0].to_bytes(w // 8, "little"), "big"),
    "G_CLMUL": lambda w, args, sizes: join(carryless(*args, w)[:w]), "G_CLMULH": lambda w, args, sizes: join(carryless(*args, w)[w:]),
    "G_CLMULR": lambda w, args, sizes: join(carryless(*args, w)[w - 1:2 * w - 1])}


def operation(f):
    def value(w, args, sizes, code):
        r = None if None in args else f(w, args, sizes)
        return r if r is None else r % (1 << w)
    return value


def icmp(w, args, sizes, code):
    if None in args:
        return None
    kind = re.search(r"intpred\((\w+)\)", code)[1]
    sign = kind[0] == "s"
    return int(PREDICATES[kind if kind in ("eq", "ne") else kind[1:]](*(signed(x, sizes[0]) if sign else x for x in args)))


def inreg(w, args, sizes, code):
    if args[0] is None:
        return None
    n = int(code.rpartition(", ")[2])
    return signed(args[0] % (1 << n), n) % (1 << w)


def promise(keeps):
    """An assertion gives its operand, or poison if the operand does not have the bits that the immediate promises."""
    def value(w, args, sizes, code):
        return args[0] if args[0] is not None and keeps(split(args[0], w), int(code.rpartition(", ")[2])) else None
    return value


test_fields.REFERENCES.update(
    {name: operation(f) for name, f in OPERATIONS.items()}, G_ICMP=icmp, G_SEXT_INREG=inreg,
    G_ASSERT_ZEXT=promise(lambda bits, n: not any(bits[n:])), G_ASSERT_SEXT=promise(lambda bits, n: len(set(bits[n - 1:])) == 1),
    G_ASSERT_ALIGN=promise(lambda bits, n: zeros(bits) >= min(n.bit_length() - 1, len(bits))))


def changed(source, target):
    """The opcodes of the old side that take part in the change: no instruction of the new side has the same operation on the same values.

    A value is the term of its operations. An addition or a subtraction of zero, G_XOR with zero and a COPY do not change a value, so
    an operation behind such an instruction does not take part. An operation whose result nobody reads does not take part either.
    If an operation has several results, the place that observes each of them is a part of the change.
    """
    def terms(lines):
        found, out, ends = {}, [], []
        for line in lines:
            left, equal, code = line.partition(" = ")
            names = re.findall(r"(%\w+):", left)
            if not equal or not names:
                ends += [found[x] for x in re.findall(r"%\w+", line) if x in found]
                continue
            term = re.sub(r"%\w+(?:\([^()]*\))?", lambda m: str(found.get(re.match(r"%\w+", m[0])[0], m[0])), code)
            parts = re.fullmatch(r"(COPY|G_ADD|G_SUB|G_XOR) (<\d+>)(?:, (<\d+>))?", term)
            zero = next((k for t, k in out if t == "G_CONSTANT i32 0"), None)
            if parts and (parts[1] == "COPY" or parts[3] == zero):
                found[names[0]] = parts[2]
                continue
            key = next((k for t, k in out if t == term), f"<{len(out)}>")
            if key == f"<{len(out)}>":
                out.append((term, key))
            for slot, name in enumerate(names):
                found[name] = key if len(names) == 1 else f"{key}#{slot}"
        # Write each reference with its complete term, so the two sides have one language.
        whole = {}
        for term, key in out:
            whole[key] = re.sub(r"<\d+>", lambda m: "(" + whole[m[0]] + ")", term)
        code, read = {k: t for t, k in out}, set()
        places = {f"{whole[x.partition('#')[0]]} {x.partition('#')[2]} at {k}" for k, x in enumerate(ends) if "#" in x}
        while ends:
            one = ends.pop()
            if one not in read:
                read.add(one)
                ends += re.findall(r"<\d+>(?:#\d+)?", code[one.partition("#")[0]])
        # `#1` after a term is its second result, so a read of the other result is a change too.
        return {whole[k.partition("#")[0]] + k.partition("#")[1] + k.partition("#")[2] for k in read} | places
    old, new = (terms(x.splitlines() if isinstance(x, str) else x) for x in (source, target))
    return {op for term in old - new for op in re.findall(r"^(?:[a-z]+ )*(G_[A-Z0-9_]+)", term)}


# The function pipeline has no statement about the rounding direction of a quotient, so its proofs change an operand of the quotient
# only. The arithmetic itself has the lowering theorems of GMIR/FixedDivision.lean and GMIR/FixedWide.lean, in a standalone rewrite.
STANDALONE = {"G_SDIVFIX": "sdivfix", "G_UDIVFIX": "udivfix-zero", "G_SDIVFIXSAT": "sdivfix16", "G_UDIVFIXSAT": "udivfixsat"}


class Inventory(unittest.TestCase):
    def test_freeze_before_zero_extension(self):
        before, after = several()["freeze_byte_wrong"]
        self.assertEqual((before(128, 0), after(128, 0)), (Result(128), Result(0)))
        self.assertEqual(before(None, 0), Result(0, 255))
        self.assertTrue(before(None, 0).allows(Result(255)))
        self.assertFalse(before(None, 0).allows(Result(256)))
        self.assertTrue(after(None, 0).allows(Result(256)))

    def test_doubling_a_frozen_word_allows_exactly_even_results(self):
        before, after = several()["freeze_twice"]
        self.assertEqual(before(None, 0), Result(0, 0xfffffffe))
        self.assertEqual(before(None, 0), after(None, 0))
        self.assertEqual(before(0x80000001, 0), Result(2))

    def test_what_takes_part(self):
        """An operation behind an addition of zero does not take part, and an exchange of its operands does."""
        def pair(a, b):
            return changed(*(fx.block(x + "\n%r = G_SDIVFIX %a, %b, 2", "%r") for x in (a, b)))
        same = "%a = COPY %x(i32)\n%b = COPY %y(i32)"
        self.assertEqual(pair("%a = G_ADD %x, #0\n%b = COPY %y(i32)", same), set())
        self.assertEqual(pair("%a = G_MUL %x, %y\n%b = COPY %y(i32)", same), {"G_MUL", "G_SDIVFIX"})
        self.assertEqual(pair("%a = COPY %y(i32)\n%b = COPY %x(i32)", same), {"G_SDIVFIX"})

    @fx.real_library_check
    def test_the_arithmetic_of_a_quotient_has_a_direct_proof(self):
        """Each of the four operations against its lowering to a wider division, through `gmir verify`."""
        with tempfile.TemporaryDirectory() as tmp:
            paths = [fx.ROOT / f"examples/{n}.mir" for n in STANDALONE.values()]
            for op, path in zip(STANDALONE, paths):
                old, _, new = path.read_text().partition("=>")
                self.assertRegex(old, op + r"\b")
                self.assertNotIn("DIVFIX", new)
            run = gmir("verify", *paths, "--output", Path(tmp) / "out")
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            rows = json.loads((Path(tmp) / "out/report.json").read_text())["results"]
            self.assertEqual([x["status"] for x in rows], [flag_cases.PROVED] * 4)

    def test_each_supported_opcode_has_a_proof_and_a_refutation(self):
        """The operation takes part in the change of a PROVED pair and of a REFUTED pair."""
        found = {}
        multiple = {n: (*pair, flag_cases.PROVED if n in test_multi_result.PROVED else flag_cases.REFUTED
                        if n in test_multi_result.REFUTED else flag_cases.OPEN)
                    for n, pair in test_multi_result.cases().items()} | scalar_cases.several()
        files = (scalar_cases, field_cases, fixed_cases, flag_cases, shift_cases, division_cases, rounding_cases,
                 bit_cases, wide_cases, choice_cases, legalizer_cases)
        for cases in (scalar_cases, field_cases, fixed_cases, flag_cases, shift_cases, division_cases):
            for source, target, _ in cases.build().values():
                self.assertNotEqual(source, target)
        for cases in (*(m.build() for m in files), multiple):
            for source, target, expected in cases.values():
                if source == target:
                    continue  # An identity is no evidence for an opcode.
                found.setdefault(expected, set()).update(changed(source, target))
        # test_joins.py runs these pairs. They count for the three assertions only.
        for source, _, expected in join_cases.build().values():
            found[expected] |= {"G_ASSERT_ZEXT", "G_ASSERT_SEXT", "G_ASSERT_ALIGN"} & set(re.findall(r"G_[A-Z0-9_]+", " ".join(source)))
        ops = {op for family in FAMILIES.values() for op in family} - ABSENT - OPEN.keys()
        self.assertLessEqual(PAIRS, ops)
        newer = {"G_" + op for op in scalar_cases.NEWER}
        self.assertEqual(ops - found[flag_cases.PROVED], newer | STANDALONE.keys())
        self.assertLessEqual(newer, found[flag_cases.VALID])
        self.assertEqual(ops - found[flag_cases.REFUTED], set())
        proved = " ".join(s for a, _, want in scalar_cases.pinned().values() if want == flag_cases.PROVED for s in a)
        self.assertEqual({op for op in newer if not re.search(op + r"\b", proved)}, set())
        table = opcode_table()
        # These opcodes postdate the frozen 27B01 snapshot. Their cross-version
        # translation and Lean evaluator are exercised in test_pr_replay.
        self.assertEqual(set(table["operations"]) - set(table["stable"]), newer | {"G_PEXT", "G_PDEP"})
        self.assertEqual({"G_" + re.sub(r"_(i\d+|shift)$", "", n) for n in scalar_cases.PAIRS if not n.startswith("ICMP_")}
                         - ops, set())


    def test_batch_b_has_a_legal_proof_and_a_legal_refutation_of_each_opcode(self):
        """27B01 needs both in batch B, because MachineVerifier accepts each input of the batch. An identity is no evidence."""
        import batch_b      # It imports the tables of the other test modules.
        found = {}
        for table, (build, _) in batch_b.TABLES.items():
            for name, (source, target, expected) in build().items():
                if source != target:
                    for op in re.findall(r"G_[A-Z0-9_]+", source if isinstance(source, str) else " ".join(source)):
                        found.setdefault(expected, {}).setdefault(op, set()).add(f"{table}:{name}")
        ops = {op for family in FAMILIES.values() for op in family} - ABSENT - OPEN.keys()
        self.assertEqual(ops - found[flag_cases.PROVED].keys(), set())
        self.assertEqual(ops - found[flag_cases.REFUTED].keys(), set())
        listed = batch_b.cases_of("27B01", batch_b.expectations())
        for name, want in (("bitcast_f32", flag_cases.PROVED), ("bitcast_wrong_half", flag_cases.REFUTED)):
            self.assertIn("bit:" + name, listed)
            self.assertIn("bit:" + name, found[want]["G_BITCAST"])


class Production(Readings, unittest.TestCase):
    CASES = scalar_cases
    CHOSEN = ("anyext",)

    def test_a_choice_of_the_source_gives_each_result_of_the_target(self):
        """The high bits of G_ANYEXT are free, so one permitted value is sufficient. One fixed value is not."""
        def extend(high):
            return lambda w, args, sizes, code: None if args[0] is None else high % (1 << w - sizes[0]) << sizes[0] | args[0]
        for name in self.CHOSEN:
            source, target, expected = self.cases[name]
            self.assertEqual(expected, flag_cases.PROVED)
            given = test_flags.registers((0x12345678, 1))
            with mock.patch.dict(test_fields.REFERENCES, G_ANYEXT=extend(0x1234)):
                self.assertTrue(test_flags.allowed(test_fields.run(source, given), test_fields.run(target, given)))
            with mock.patch.dict(test_fields.REFERENCES, G_ANYEXT=extend(0)):
                self.assertFalse(test_flags.allowed(test_fields.run(source, given), test_fields.run(target, given)))

    def test_implicit_def_needs_all_source_choices(self):
        row = self.rows["implicit_def"]
        self.unsupported("implicit_def", row)
        self.assertIn("source choice enumeration limit", row["diagnostics"])

    def test_the_reason_for_a_missing_proof(self):
        for name, (source, target, expected) in self.cases.items():
            if expected == flag_cases.VALID:
                with self.subTest(name):
                    self.assertNotEqual(self.rows[name]["status"], flag_cases.REFUTED)


def carried(op, x, y, c):
    """The two results of a signed or unsigned operation with a carry, from the exact value."""
    a, b = (signed(v, 32) for v in (x, y)) if op[2] == "S" else (x, y)
    exact = a + b + c if "ADD" in op else a - b - c
    low, high = limits(32, op[2] == "S")
    return exact % (1 << 32), int(not low <= exact <= high)


class Result(NamedTuple):
    """All words with the given bits outside the free mask."""
    bits: int
    free: int = 0

    def allows(self, other):
        return not ((self.bits ^ other.bits | other.free) & ~self.free)


def several():
    """The exact sets of results of %r for the given operands."""
    out = {}
    for op, plain in (("G_SADDE", int.__add__), ("G_SSUBE", int.__sub__)):
        def value(x, y, k=0, op=op):
            return Result(carried(op, x, y, int(x < y))[k])

        def parts(x, y, plain=plain):
            return Result(plain(plain(x, y), int(x < y)) % (1 << 32))
        key = op[2:].lower()
        out[key + "_value"] = value, parts
        out[key + "_value_back"] = parts, value
        out[key + "_value_wrong"] = value, lambda x, y, plain=plain: Result(plain(x, y) % (1 << 32))
        overflow = functools.partial(value, k=1)
        out[key + "_unsigned"] = overflow, lambda x, y, op=op: Result(carried(op.replace("G_S", "G_U", 1), x, y, int(x < y))[1])
        out[key + "_exchanged"] = overflow, lambda x, y, op=op: Result(carried(op, y, x, int(x < y))[1])

    # XOR cancels a shared word. Both doubling and shifting map all words onto the even words.
    out["freeze_one_value"] = lambda x, y: Result(0), lambda x, y: Result(0)
    out["freeze_twice"] = (lambda x, y: Result(0, 0xfffffffe) if x is None else Result((x + x) & 0xffffffff),
                           lambda x, y: Result(0, 0xfffffffe) if x is None else Result(x << 1 & 0xffffffff))
    out["freeze_byte_wrong"] = (lambda x, y: Result(0, 255) if x is None else Result(x & 255),
                                lambda x, y: Result(0, 0xffffffff) if x is None else Result(x & 127))
    out["umulo_signed"] = (lambda x, y: Result(int(x * y >= 1 << 32)),
                           lambda x, y: Result(int(not -(1 << 31) <= signed(x, 32) * signed(y, 32) < 1 << 31)))
    out["anyext_low_part"] = lambda x, y: Result(x & 0xffffff, 0xff000000), lambda x, y: Result(x & 0xffff)
    out["implicit_def_low_part"] = lambda x, y: Result(x & 255, 0xff00), lambda x, y: Result(x & 15)
    return out


@fx.real_library_check
class Several(legal_pairs.Verified, test_flags.Pairs, unittest.TestCase):
    CASES = types.SimpleNamespace(build=scalar_cases.several)
    SHARDS = 1

    def evidence(self, name):
        path, = self.root.glob(f"*/out/evidence/*-{name}")
        return path

    @native_report.retired(native_report.DOCUMENTS)
    def test_the_verdicts_agree_with_langref(self):
        references = several()
        self.assertEqual(references.keys(), self.cases.keys())
        for name, (_, _, expected) in self.cases.items():
            old, new = references[name]
            with self.subTest(name):
                if expected == flag_cases.PROVED:
                    x = None if name.startswith("freeze") else 1
                    self.assertTrue(old(x, 2).allows(new(x, 2)))
                if expected == flag_cases.REFUTED:
                    given = self.rows[name]["function"]["inputs"]
                    # entryRegs maps an omitted declared input to poison. Check the
                    # declaration and the actual certificate before using that rule.
                    if "$vgpr0" not in given:
                        path = self.evidence(name)
                        contract = json.loads((path / "contract.json").read_text())
                        self.assertIn("$vgpr0", {x["location"] for x in contract["entry"]["inputs"]})
                        self.assertEqual(given, json.loads((path / "refutation.json").read_text())["inputs"])
                    x, y = given.get("$vgpr0"), given.get("$vgpr1")
                    self.assertFalse(old(x, y).allows(new(x, y)), given)


@fx.real_library_check
class Pinned(Readings, unittest.TestCase):
    """The opcodes whose meaning can depend on the LLVM revision, in a capture that names the pinned revision.

    The record of this capture is synthetic: the test writes it, and no compiler wrote the texts. The class shows that
    the pipeline decides these opcodes with the semantics of the pin. It is no evidence about a compiler.
    """
    CASES = types.SimpleNamespace(build=scalar_cases.pinned)
    PREFIX = "base.after_refines_base.before:"
    FILES = "*/capture/base.{}.mir"     # `compare` gives the product a saved directory.
    COMPILER = dict(version="synthetic", commit=HEADER["llvm"], sha256="0" * 64, targets=["amdgcn"], build=[])

    @classmethod
    def compare(cls, here, before, after):
        source = fx.offline(here / "capture", dict(base=dict(before=before, after=after)), compiler=cls.COMPILER)
        return gmir("offline", source, "--output", here / "out", env=environment({}))


if __name__ == "__main__":
    unittest.main()
