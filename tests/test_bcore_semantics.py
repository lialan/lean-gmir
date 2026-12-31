"""Independent expectations for dynamic bit fields and fixed point (Phase 2.7, B2 and B3).

`Lean` compares GMIR/BitRange.lean and GMIR/FixedPoint.lean with the examples of LangRef in `EXAMPLES`. It runs `lake env lean`, so it needs `lake build GMIR.BitRange GMIR.FixedPoint` first.
"""
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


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
