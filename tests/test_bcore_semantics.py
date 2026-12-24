"""Independent expectations for dynamic bit fields and fixed point (Phase 2.7, B2 and B3).

The oracle uses exact fractions and lists of bits. It takes the two adjacent integers from exact division.

`Oracle` needs only Python. `Lean` compares GMIR/BitRange.lean and GMIR/FixedPoint.lean with the
oracle. It runs `lake env lean`, so it needs `lake build GMIR.BitRange GMIR.FixedPoint` first.
"""
import itertools
import os
import re
import subprocess
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# (signed, division, saturating)
OPS = list(itertools.product((True, False), (False, True), (False, True)))


def limits(w, signed):
    return (-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed else (0, (1 << w) - 1)


def read(w, signed, bits):
    return bits - (1 << w) if signed and bits >> (w - 1) else bits


def scales(w, signed):
    return range(w if signed else w + 1)


def permitted(op, scale, x, y):
    """All integers that differ from the exact result by less than one unit. None for a zero divisor."""
    if op[1] and y == 0:
        return None
    exact = Fraction(x << scale, y) if op[1] else Fraction(x * y, 1 << scale)
    low, rem = divmod(exact.numerator, exact.denominator)
    return [low, low + 1] if rem else [low]


def good(op, w, scale, edge, up, x, y):
    """The operation has no undefined behavior for these integers."""
    found = permitted(op, scale, x, y)
    if found is None:
        return False
    lo, hi = limits(w, op[0])
    chosen = found if edge else [found[-1] if up else found[0]]
    return op[2] or any(lo <= r <= hi for r in chosen)


def value(op, w, scale, edge, up, a, b):
    """The result bits, or None if there is no value."""
    x, y = read(w, op[0], a), read(w, op[0], b)
    found = permitted(op, scale, x, y)
    if found is None:
        return None
    lo, hi = limits(w, op[0])
    r = found[-1] if up else found[0]
    if op[2]:
        r = lo if r < lo else hi if r > hi else r
    elif not lo <= r <= hi:
        fitting = [r for r in found if lo <= r <= hi] if edge else []
        if not fitting:
            return None
        r, = fitting
    return r % (1 << w)


def field(w, signed, x, o, s):
    """The field, one bit at a time. None outside the range that the pin gives."""
    if not o < o + s <= w:
        return None
    bits = [x >> i & 1 for i in range(w)]
    part = bits[o:o + s]
    part += [part[-1] if signed else 0] * (w - s)
    return sum(b << i for i, b in enumerate(part))


# LangRef.md, "Fixed Point Arithmetic Intrinsics": operation, a, b, scale, permitted results.
S, U, MUL, DIV, SAT = True, False, False, True, True
EXAMPLES = [
    ((S, MUL, False), 3, 2, 0, {6}), ((S, MUL, False), 3, 2, 1, {3}), ((S, MUL, False), 3, -2, 1, {-3}),
    ((S, MUL, False), 3, -3, 1, {-5, -4}),
    ((U, MUL, False), 3, 2, 0, {6}), ((U, MUL, False), 3, 2, 1, {3}), ((U, MUL, False), 15, 1, 1, {7, 8}),
    ((S, MUL, SAT), 3, -3, 1, {-5, -4}), ((S, MUL, SAT), 7, 2, 0, {7}), ((S, MUL, SAT), 7, 4, 2, {7}),
    ((S, MUL, SAT), -8, 5, 2, {-8}), ((S, MUL, SAT), -8, -2, 1, {7}), ((S, MUL, SAT), 2, 4, 0, {7}),
    ((S, MUL, SAT), 2, 4, 1, {4}),
    ((U, MUL, SAT), 3, 3, 1, {4, 5}), ((U, MUL, SAT), 8, 2, 0, {15}), ((U, MUL, SAT), 8, 8, 2, {15}),
    ((U, MUL, SAT), 2, 4, 1, {4}),
    ((S, DIV, False), 6, 2, 0, {3}), ((S, DIV, False), 6, 4, 1, {3}), ((S, DIV, False), 3, -2, 1, {-3}),
    ((S, DIV, False), 3, 4, 1, {1, 2}),
    ((U, DIV, False), 6, 2, 0, {3}), ((U, DIV, False), 6, 4, 1, {3}), ((U, DIV, False), 1, -8, 4, {2}),
    ((U, DIV, False), 3, 4, 1, {1, 2}),
    ((S, DIV, SAT), 3, 4, 1, {1, 2}), ((S, DIV, SAT), -8, -1, 0, {7}), ((S, DIV, SAT), 4, 2, 2, {7}),
    ((S, DIV, SAT), -4, 1, 2, {-8}),
    ((U, DIV, SAT), 3, 4, 1, {1, 2}), ((U, DIV, SAT), 8, 2, 2, {15}),
]


class Oracle(unittest.TestCase):
    def results(self, op, w, scale, a, b):
        mask = (1 << w) - 1
        return {value(op, w, scale, False, up, a & mask, b & mask) for up in (False, True)}

    def test_reference_examples(self):
        for op, a, b, scale, want in EXAMPLES:
            with self.subTest(op=op, a=a, b=b, scale=scale):
                self.assertEqual(self.results(op, 4, scale, a, b), {r & 15 for r in want})

    def test_reference_conflict(self):
        """LangRef.md gives 7 for umul.fix.sat.i4(2, 4, 0). Its rule clamps to 15 and 8 fits, so the
        example conflicts with the rule. The rule applies."""
        self.assertEqual(self.results((U, MUL, SAT), 4, 0, 2, 4), {8})

    def test_assignment_examples(self):
        for signed in (True, False):
            self.assertEqual(self.results((signed, MUL, False), 32, 2, 12, 8), {24})
            self.assertEqual(self.results((signed, DIV, False), 32, 2, 12, 8), {6})
        self.assertEqual(self.results((S, MUL, False), 32, 2, -12, 8), {-24 & 0xffffffff})
        self.assertEqual(self.results((S, DIV, False), 32, 2, -12, 8), {-6 & 0xffffffff})
        self.assertEqual(field(32, False, 0x80, 4, 4), 8)
        self.assertEqual(field(32, True, 0x80, 4, 4), 0xfffffff8)

    def test_field_limits(self):
        self.assertEqual(field(32, True, 1 << 31, 31, 1), 0xffffffff)
        self.assertEqual(field(32, False, 1 << 31, 31, 1), 1)
        self.assertEqual(field(32, True, 0x80000001, 0, 32), 0x80000001)
        self.assertIsNone(field(32, False, 5, 0, 0))  # empty
        self.assertIsNone(field(32, False, 5, 32, 1))  # offset outside
        self.assertIsNone(field(32, False, 5, 31, 2))  # end outside

    def test_floor_and_ceiling(self):
        self.assertEqual(permitted((S, MUL, False), 1, -3, 3), [-5, -4])
        self.assertEqual(permitted((U, DIV, False), 1, 3, 2), [3])
        self.assertIsNone(permitted((U, DIV, SAT), 1, 3, 0))

    def test_limits_decide_poison(self):
        # Both endpoints fit the identity. Doubling the upper limit overflows.
        op = (S, MUL, False)
        lo, hi = limits(4, S)
        self.assertTrue(good(op, 4, 0, False, False, lo, 1))
        self.assertTrue(good(op, 4, 0, False, False, hi, 1))
        self.assertFalse(good(op, 4, 0, False, False, hi, 2))

    def test_value_and_condition_agree(self):
        # 3 * 5 / 2 has only the lower result in the signed range.
        op = (S, MUL, False)
        self.assertIsNone(value(op, 4, 1, False, True, 3, 5))
        self.assertFalse(good(op, 4, 1, False, True, 3, 5))
        self.assertEqual(value(op, 4, 1, True, True, 3, 5), 7)
        self.assertTrue(good(op, 4, 1, True, True, 3, 5))

    def test_wrong_variants_are_visible(self):
        for op in OPS:
            self.assertEqual(self.results(op, 4, 1, 2, 2), {2})
            self.assertEqual(self.results(op, 4, 2, 2, 2), {4 if op[1] else 1})
            if op[2]:
                high = limits(4, op[0])[1]
                self.assertEqual(self.results(op, 4, 1, high, 1 if op[1] else 4), {high})
                self.assertNotEqual(high, (high * 2) & 15)


def boolean(b):
    return str(b).lower()


def fixed_tables():
    """Kernel checks for the pinned LangRef examples and poison propagation."""
    for op, a, b, scale, expected in EXAMPLES:
        name = "⟨" + ",".join(map(boolean, op)) + "⟩"
        for up in (False, True):
            want = (max(expected) if up else min(expected)) & 15
            args = f"{name} 4 {scale} false {boolean(up)} {a & 15} {b & 15}"
            yield f"example : one {args} = {want} := by decide +kernel"
            yield f"example : runs {args} = 1 := by decide +kernel"
    yield "example : one ⟨true,false,false⟩ 4 1 true true 3 5 = 7 := by decide +kernel"
    yield "example : runs ⟨true,false,false⟩ 4 1 false true 3 5 = 0 := by decide +kernel"
    yield "example : runs ⟨false,true,true⟩ 4 1 false false 1 16 = 2 := by decide +kernel"
    yield "example : one ⟨false,false,false⟩ 64 0 false false (2^64) 1 = 2^64 := by decide +kernel"


def field_tables():
    for w in (4, 7, 24, 32, 64, 128):
        # Extract the sign bit, the full word, then a field running beyond the end.
        yield f"example : field true {w} {1 << (w - 1)} {w - 1} 1 = {(1 << w) - 1} := by decide +kernel"
        yield f"example : field false {w} {1 << (w - 1)} {w - 1} 1 = 1 := by decide +kernel"
        yield f"example : field false {w} 3 0 {w} = 3 := by decide +kernel"
        yield f"example : field false {w} 3 {w - 1} 2 = {1 << w} := by decide +kernel"
    yield "example : field true 4 16 0 1 = 16 := by decide +kernel"


HEAD = """import GMIR.BitRange
import GMIR.FixedPoint
open GMIR
set_option maxRecDepth 100000
def code {w : Nat} : Value w → Nat | .val b => b.toNat | .poison => 2 ^ w
def input (w i : Nat) : Value w := if i < 2 ^ w then .val (BitVec.ofNat w i) else .poison
def bit (b : Bool) : Value 1 := .val (BitVec.ofBool b)
def one (op : FixOp) (w scale : Nat) (edge up : Bool) (a b : Nat) : Nat :=
  code (op.value scale edge (input w a) (input w b) (bit up))
def runs (op : FixOp) (w scale : Nat) (edge up : Bool) (a b : Nat) : Nat :=
  code (op.runs scale edge (input w a) (input w b) (bit up))
def field (signed : Bool) (w x o s : Nat) : Nat :=
  code (dynamicField signed (input w x) (input 32 o) (input 32 s))
"""

THEOREMS = """fieldRange_iff dynamicField_source dynamicField_offset dynamicField_size dynamicField_eq
dynamicField_out bitField_bit within_unit round_exact FixOp.rounded_scale_zero round_between
fits_between readInt_bounds""".split()


class Lean(unittest.TestCase):
    """These tests run `lake env lean`, so they need the built modules."""

    def lean(self, lines):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Bcore.lean"
            path.write_text(HEAD + "\n".join(lines) + "\n")
            run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                                 env=dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4")))
        if run.returncode:
            self.fail(f"lean exited with {run.returncode}\n{run.stdout[:6000]}\n{run.stderr[:2000]}")
        return run.stdout

    def test_fields(self):
        self.lean(field_tables())

    def test_fixed_point(self):
        self.lean(fixed_tables())

    def test_axioms(self):
        output = self.lean([f"#print axioms {name}" for name in THEOREMS])
        audits = re.findall(r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
        self.assertEqual(len(audits), len(THEOREMS))
        for name, axioms in audits:
            self.assertLessEqual({a.strip() for a in axioms.split(",") if a.strip()}, AXIOMS, name)


if __name__ == "__main__":
    unittest.main()
