"""Independent expectations for dynamic bit fields and fixed point (Phase 2.7, B2 and B3).

The oracle uses exact fractions and lists of bits. It enumerates the permitted results from the
text of the pinned LangRef.md and GenericOpcode.md and does not use floor or ceiling.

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
FLAGS = list(itertools.product((False, True), (False, True)))  # (edge, up)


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
    near = int(exact)
    return [r for r in range(near - 3, near + 4) if abs(r - exact) < 1]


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
        for o, s in ((0, 0), (32, 0), (32, 1), (31, 2), (1, 32), ((1 << 32) - 1, 2)):
            self.assertIsNone(field(32, False, 5, o, s))

    def test_floor_and_ceiling(self):
        """The formulas of GMIR/FixedPoint.lean give the permitted set, for each legal scale."""
        for w in range(1, 6):
            for op in OPS:
                lo, hi = limits(w, op[0])
                for scale, x, y in itertools.product(scales(w, op[0]), range(lo, hi + 1), range(lo, hi + 1)):
                    found = permitted(op, scale, x, y)
                    if found is None:
                        continue
                    n, d = (x << scale, y) if op[1] else (x * y, 1 << scale)
                    self.assertEqual(found, sorted({n // d, -(-n // d)}))

    def test_limits_decide_poison(self):
        """`FixOp.runs` checks a poison operand only at its limits. Compare with all its values."""
        for w in range(1, 5):
            for op, (edge, up) in itertools.product(OPS, FLAGS):
                lo, hi = limits(w, op[0])
                every = range(lo, hi + 1)
                for scale in scales(w, op[0]):
                    def ok(xs, ys):
                        return all(good(op, w, scale, edge, up, x, y) for x in xs for y in ys)
                    for y in every:
                        self.assertEqual(ok(every, [y]), ok((lo, hi), [y]))
                    if not op[1]:
                        self.assertEqual(ok(every, every), ok((lo, hi), (lo, hi)))

    def test_value_and_condition_agree(self):
        """Without saturation there is a value exactly if there is no undefined behavior."""
        for w in range(1, 5):
            for op, (edge, up) in itertools.product(OPS, FLAGS):
                for scale, a, b in itertools.product(scales(w, op[0]), range(1 << w), range(1 << w)):
                    x, y = read(w, op[0], a), read(w, op[0], b)
                    self.assertEqual(value(op, w, scale, edge, up, a, b) is not None,
                                     good(op, w, scale, edge, up, x, y))

    def test_wrong_variants_are_visible(self):
        """Each operation differs from a wrong scale and from wraparound, outside the permitted set."""
        for op in OPS:
            pairs = list(itertools.product(range(16), repeat=2))
            sets = [[self.results(op, 4, s, a, b) for a, b in pairs] for s in (1, 2)]
            self.assertTrue(any(p.isdisjoint(q) and None not in p | q for p, q in zip(*sets)), op)
            if op[2]:
                wrapped = [{r & 15 for r in permitted(op, 1, read(4, op[0], a), read(4, op[0], b)) or []}
                           for a, b in pairs]
                self.assertTrue(any(q and p.isdisjoint(q) for p, q in zip(sets[0], wrapped)), op)


def boolean(b):
    return str(b).lower()


def fixed_tables():
    """Lean checks for all inputs at widths 1 to 3, and samples at larger widths."""
    lines = []
    for w in range(1, 4):
        for op, (edge, up) in itertools.product(OPS, FLAGS):
            name = "⟨" + ",".join(map(boolean, op)) + "⟩"
            lo, hi = limits(w, op[0])
            inputs = range((1 << w) + 1)  # the last index is poison
            for scale in scales(w, op[0]):
                values, runs = [], []
                for a, b in itertools.product(inputs, repeat=2):
                    poison = 1 << w in (a, b)
                    r = None if poison else value(op, w, scale, edge, up, a, b)
                    values.append(1 << w if r is None else r)
                    xs, ys = ([read(w, op[0], i)] if i < 1 << w else range(lo, hi + 1) for i in (a, b))
                    fine = all(good(op, w, scale, edge, up, x, y) for x in xs for y in ys)
                    runs.append(1 if fine else 2 if poison else 0)
                args = f"{name} {w} {scale} {boolean(edge)} {boolean(up)}"
                lines += [f"#guard values {args} == {values}", f"#guard conditions {args} == {runs}"]
    for w in (7, 8, 24, 32, 64, 128):
        for op in OPS:
            name = "⟨" + ",".join(map(boolean, op)) + "⟩"
            legal = scales(w, op[0])
            points = (0, 1, 3, (1 << (w - 1)) - 1, 1 << (w - 1), (1 << w) - 2, (1 << w) - 1)
            for scale in (legal[0], legal[len(legal) // 2], legal[-1]):
                for a, b, up in itertools.product(points, points, (False, True)):
                    r = value(op, w, scale, False, up, a, b)
                    lines.append(f"#guard one {name} {w} {scale} {boolean(up)} {a} {b} == {1 << w if r is None else r}")
    return lines


def field_tables():
    lines = []
    for w, v, signed in itertools.product(range(1, 5), range(1, 4), (True, False)):
        table = []
        for x, o, s in itertools.product(range((1 << w) + 1), range((1 << v) + 1), range((1 << v) + 1)):
            r = None if x >> w or o >> v or s >> v else field(w, signed, x, o, s)
            table.append(1 << w if r is None else r)
        lines.append(f"#guard fields {boolean(signed)} {w} {v} == {table}")
    for w, signed in itertools.product((7, 24, 32, 64, 128), (True, False)):
        top = 1 << (w - 1)
        for x in (top, top | 1, 0x55 % (1 << w)):
            for o, s in ((w - 1, 1), (0, w), (1, w - 1), (0, 0), (w, 1), (1, w), (w, 0), ((1 << 32) - 1, 2)):
                r = field(w, signed, x, o, s)
                lines.append(f"#guard field {boolean(signed)} {w} {x} {o} {s} == {1 << w if r is None else r}")
    return lines


HEAD = """import GMIR.BitRange
import GMIR.FixedPoint
open GMIR
set_option maxRecDepth 100000
def code {w : Nat} : Value w → Nat | .val b => b.toNat | .poison => 2 ^ w
def input (w i : Nat) : Value w := if i < 2 ^ w then .val (BitVec.ofNat w i) else .poison
def bit (b : Bool) : Value 1 := .val (BitVec.ofBool b)
def pairs (w : Nat) : List (Nat × Nat) :=
  (List.range (2 ^ w + 1)).flatMap fun a => (List.range (2 ^ w + 1)).map fun b => (a, b)
def values (op : FixOp) (w scale : Nat) (edge up : Bool) : List Nat :=
  (pairs w).map fun (a, b) => code (op.value scale edge (input w a) (input w b) (bit up))
def conditions (op : FixOp) (w scale : Nat) (edge up : Bool) : List Nat :=
  (pairs w).map fun (a, b) => code (op.runs scale edge (input w a) (input w b) (bit up))
def one (op : FixOp) (w scale : Nat) (up : Bool) (a b : Nat) : Nat :=
  code (op.value scale false (input w a) (input w b) (bit up))
def fields (signed : Bool) (w v : Nat) : List Nat :=
  (List.range (2 ^ w + 1)).flatMap fun x => (pairs v).map fun (o, s) =>
    code (dynamicField signed (input w x) (input v o) (input v s))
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
