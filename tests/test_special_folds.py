"""The strategy `special` (integration/families/_special.py) at 8, 16 and 64 bits, for the lowered forms of LegalizerHelper.

The pinned pairs of scalar_cases.py have 32 bits and go through the complete pipeline. This file gives the generated
theorems directly to Lean. Each correct form must have a proof with the allowed axioms, and each wrong form must not.
"""
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "integration"))
import pairs  # noqa: E402
import proof  # noqa: E402
from families import _special as special  # noqa: E402
from mir import read_rewrite  # noqa: E402
from slots import each  # noqa: E402

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TWO, ONE = "inputs %x:_(i{w}), %y:_(i{w})\n\n", "inputs %x:_(i{w})\n\n"
AVERAGE = TWO + """%a:_(i{w}) = {op} %x, %y
ret %a
=>
%p:_(i{v}) = {ext} %x
%q:_(i{v}) = {ext} %y
%r:_(i{v}) = G_ADD %p, %q
%s:_(i{v}) = G_ADD %r, i{v} {one}
%t:_(i{v}) = {shift} %s, i{v} 1
%u:_(i{w}) = G_TRUNC %t
ret %u
"""
SELECT = TWO + """%a:_(i{w}) = {op} %x, %y
ret %a
=>
%g:_(i1) = G_ICMP intpred({s}gt), %x, %y
%l:_(i1) = G_ICMP intpred({s}lt), %x, %y
%m:_(i{w}) = G_SELECT %g, i{w} {one}, i{w} 0
%n:_(i{w}) = G_SELECT %l, i{w} -1, %m
ret %n
"""
SIGN = ONE + """%a:_(i{w}) = G_CTLS %x
ret %a
=>
%s:_(i{w}) = G_ASHR %x, i{w} {n}
%z:_(i{w}) = G_XOR %s, %x
%c:_(i{w}) = G_CTLZ %z
%d:_(i{w}) = G_SUB %c, i{w} 1
ret %d
"""
PRODUCT = ONE + """%a:_(i{w}) = G_CLMUL %x, i{w} {n}
ret %a
=>
%s:_(i{w}) = G_SHL %x, i{w} 2
%z:_(i{w}) = G_XOR %s, %x
ret %z
"""

OVERFLOW = """inputs %x:_(i32), %y:_(i32)

%a:_(i32), %c:_(i1) = G_UADDO %x, %y
%r:_(i32) = G_SELECT %c, %x, %a
ret %r
=>
%b:_(i32) = G_ADD %x, %y
ret %b
"""
# The texts that proof.py reads as an open goal.
OPEN = "could not prove|unsolved goals|has failed|made no progress"


def build():
    """Each name with the rewrite and whether it is correct."""
    cases = {}
    for w in (8, 16, 64):
        for op, ext, shift in (("G_SAVG", "G_SEXT", "G_ASHR"), ("G_UAVG", "G_ZEXT", "G_LSHR")):
            for end, one in (("FLOOR", 0), ("CEIL", 1)):
                for good in (True, False):
                    text = AVERAGE.format(w=w, v=2 * w, op=op + end, ext=ext, shift=shift, one=one if good else 1 - one)
                    cases[f"{op}{end}_{w}_{good}"] = text, good
        for s in "su":
            op = f"G_{s.upper()}CMP"
            for one in (1, 2):
                cases[f"{op}_{w}_{one == 1}"] = SELECT.format(w=w, op=op, s=s, one=one), one == 1
        for good in (True, False):
            cases[f"G_CTLS_{w}_{good}"] = SIGN.format(w=w, n=w - 1 if good else w - 2), good
            cases[f"G_CLMUL_{w}_{good}"] = PRODUCT.format(w=w, n=5 if good else 3), good
    return cases


def check(path):
    """The heartbeats of Lean limit each proof."""
    run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True)
    return run.returncode, run.stdout + run.stderr


class Folds(unittest.TestCase):
    def test_correct_forms_have_a_proof_and_wrong_forms_do_not(self):
        cases = build()
        with tempfile.TemporaryDirectory() as tmp:
            paths = []
            for name, (text, _) in cases.items():
                _, dag, layout = read_rewrite(text)
                self.assertTrue(special.candidate(dag, layout), name)
                path = Path(tmp) / f"{name}.lean"
                path.write_text(proof.statement(dag, layout) + special.theorem(dag) + "\n#print axioms verified\n")
                paths.append(path)
            answers = dict(zip(cases, each(check, paths)))
            for name, (_, good) in cases.items():
                with self.subTest(name):
                    code, out = answers[name]
                    axioms = re.search(r"'verified' depends on axioms: \[(.*?)\]", out, re.S)
                    if good:
                        self.assertEqual(code, 0, out[:1500])
                        self.assertLessEqual(set(re.split(r",\s*", axioms[1])), AXIOMS)
                    else:
                        self.assertNotEqual(code, 0)
                        # The tactic must fail on the goal. An error in the generated text is another failure.
                        self.assertRegex(out, OPEN)

    def test_a_select_that_pairs_cannot_prove_is_an_open_goal(self):
        """The goal has a condition between two values. `proof.py` must get an open goal, not an unknown error."""
        _, dag, layout = read_rewrite(OVERFLOW)
        self.assertTrue(pairs.candidate(dag, layout))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "overflow.lean"
            path.write_text(proof.statement(dag, layout) + pairs.theorem(dag))
            code, out = check(path)
        self.assertNotEqual(code, 0)
        self.assertRegex(out, OPEN)


if __name__ == "__main__":
    unittest.main()
