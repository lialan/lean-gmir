"""Abstract pairs B01 to B08 and SA02 to SA06, and what must hold for them.

Run this file to write the JSON form of each graph. The JSON files are the
shared fixtures. Consumers need no parser for this text form.
"""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
import flow  # noqa: E402

ROOT = Path(__file__).resolve().parent

COUNT_PHI = """
P:
  n = copy $A
  -> H
H:
  k = phi P:n T:k1
  a = phi P:0 T:a1
  c:i1 = eq k, 0
  ? c X T
T:
  m = and k, 15
  a1 = add a, m
  k1 = sub k, 1
  -> H
X:
  $A := a
  ret $A
"""
COUNT_SLOTS = """
P:
  $B := 0
  -> H
H:
  c:i1 = eq $A, 0
  ? c X T
T:
  m = and $A, 15
  b = add $B, m
  $B := b
  a = sub $A, 1
  $A := a
  -> H
X:
  $A := $B
  ret $A
"""
COUNT_OLD = COUNT_PHI.replace("m = and k, 15\n", "w = and k, 255\n  m = and w, 15\n").replace(
    "a1 = add a, m", "a0 = add a, m\n  a1 = add a0, 0")
DIAMOND_PHI = """
P:
  x = copy $x
  y = copy $y
  c:i1 = eq x, 0
  ? c L R
L:
  l = add y, 1
  -> J
R:
  r = add x, 2
  -> J
J:
  v = phi L:l R:r
  ret v
"""
DIAMOND_SLOTS = """
P:
  c:i1 = eq $x, 0
  ? c L R
L:
  l = add $y, 1
  $S := l
  -> J
R:
  r = add $x, 2
  $S := r
  -> J
J:
  ret $S
"""
SWAP_PHI = """
P:
  x0 = copy $X
  y0 = copy $Y
  -> H
H:
  x = phi P:x0 T:y
  y = phi P:y0 T:x
  i = phi P:0 T:j
  c:i1 = eq i, 1
  ? c X T
T:
  j = add i, 1
  -> H
X:
  ret x, y
"""
SWAP_SLOTS = """
P:
  $I := 0
  -> H
H:
  c:i1 = eq $I, 1
  ? c X T
T:
  t = copy $X
  $X := $Y
  $Y := t
  $I := 1
  -> H
X:
  ret $X, $Y
"""
LOW_HALF = """
P:
  $R[0:16] := 0xabcd
  ret $R
"""
LANES = """
P:
  $M := 3
  $V := 7 if $M
  $M := 15
  -> X
X:
  $W := $V if $M
  ret $W
"""
IRREDUCIBLE = """
P:
  c:i1 = eq $x, 0
  ? c U V
U:
  d:i1 = eq $x, 1
  ? d X V
V:
  -> U
X:
  ret $x
"""
TRAMPOLINE = """
P:
  n = copy $A
  -> G
X:
  $A := a
  ret $A
T:
  m = and k, 15
  a1 = add a, m
  k1 = sub k, 1
  -> L
G:
  -> H
L:
  -> H
H:
  k = phi G:n L:k1
  a = phi G:0 L:a1
  c:i1 = eq k, 0
  ? c X T
"""
TWO = """
P:
  a = and $x, 255
  d = and $y, 127
  b = and a, 15
  e = and d, 7
  r = xor b, $y
  s = xor e, $x
  ret r, s
"""
BRANCH = """
P:
  c:i1 = eq $x, 0
  ? c L R
L:
  l = add $y, 1
  -> J
R:
  r = add $y, 2
  -> J
J:
  v = phi L:l R:r
  ret v
"""
REPEAT = """
P:
  a = add $x, 1
  c:i1 = eq a, 0
  ? c L R
L:
  b = mul a, 3
  -> J
R:
  d = mul a, 3
  -> J
J:
  v = phi L:b R:d
  w = phi L:d2 R:b2
  ret v, w
""".replace("b = mul a, 3\n", "b = mul a, 3\n  d2 = mul a, 3\n").replace("d = mul a, 3\n", "d = mul a, 3\n  b2 = mul a, 3\n", 1)
NAMES = """
P:
  a = sub $x, $y
  r = xor a, $y
  ret r
"""
STEPS = """
P:
  n = copy $A
  -> H
H:
  k = phi P:n T:k1
  c:i1 = eq k, 0
  ? c X T
T:
  %io-effect
  k1 = sub k, 1
  -> H
X:
  ret k
"""


def swap(text, *pairs):
    for a, b in pairs:
        if a not in text:
            raise ValueError("no such line: " + a)
        text = text.replace(a, b)
    return text


ESCAPE = swap(TWO, ("  ret r, s\n", "  c:i1 = eq r, 0\n  ? c X ?\nX:\n  ret r, s\n"))
# Case id to pair name to (old text, new text).
PAIRS = {
    "B01": dict(rewrite=(COUNT_OLD, COUNT_PHI), forms=(COUNT_PHI, COUNT_SLOTS)),
    "B02": dict(forms=(DIAMOND_PHI, DIAMOND_SLOTS),
                swapped=(DIAMOND_PHI, swap(DIAMOND_PHI, ("L:l R:r", "L:x R:y"))),
                swapped_slots=(DIAMOND_SLOTS, swap(DIAMOND_SLOTS, ("$S := l", "$S := $x")))),
    "B03": dict(forms=(SWAP_PHI, SWAP_SLOTS),
                sequential=(SWAP_SLOTS, swap(SWAP_SLOTS, ("$Y := t", "$Y := $X")))),
    "B04": dict(forms=(COUNT_SLOTS, COUNT_SLOTS),
                late_mask=(COUNT_SLOTS, swap(COUNT_SLOTS, ("  a = sub $A, 1\n  $A := a\n", ""), (
                    "  m = and $A, 15\n", "  a = sub $A, 1\n  $A := a\n  m = and $A, 15\n")))),
    "B05": dict(forms=(LOW_HALF, LOW_HALF), lost_high=(LOW_HALF, swap(LOW_HALF, ("$R[0:16] :=", "$R :=")))),
    "B06": dict(forms=(LANES, LANES), early_restore=(LANES, swap(LANES, ("$M := 3", "$M := 15")))),
    "B07": dict(entries=(IRREDUCIBLE, IRREDUCIBLE),
                unknown_target=(ESCAPE, swap(ESCAPE, ("  a = and $x, 255\n", ""), ("and a,", "and $x,"))),
                missing_effect=(TWO, swap(TWO, ("  ret r", "  %unknown-effect $z\n  ret r")))),
    "B08": dict(trampoline=(COUNT_PHI, TRAMPOLINE), rewrite=(COUNT_OLD, TRAMPOLINE)),
    "SA01": dict(interleaved=(TWO, swap(TWO, ("  a = and $x, 255\n", ""), ("  d = and $y, 127\n", ""),
                                        ("and a,", "and $x,"), ("and d,", "and $y,")))),
    "SA02": dict(inverted=(BRANCH, swap(BRANCH, ("? c L R", "d:i1 = xor c, 1\n  ? d R L"))),
                 wrong=(BRANCH, swap(BRANCH, ("? c L R", "? c R L")))),
    "SA03": dict(split=(COUNT_PHI, swap(COUNT_PHI, ("  k1 = sub k, 1\n  -> H", "  k1 = sub k, 1\n  -> S\nS:\n  -> H"),
                                        ("T:k1", "S:k1"), ("T:a1", "S:a1"))), repeated=(REPEAT, REPEAT)),
    "SA05": dict(names=(NAMES, swap(NAMES, ("sub $x, $y", "sub $y, $x"))),
                 conditional=(LANES, swap(LANES, ("if $M\n  $M", "if $N\n  $M")))),
    "SA06": dict(substep=(STEPS, swap(STEPS, ("  k1 = sub k, 1\n  -> H", "  -> S\nS:\n  k1 = sub k, 1\n  -> H"),
                                      ("T:k1", "S:k1")))),
}
# Zero trips, first trip, first back edge and wrap of the low nibble.
COUNTS = dict(empty=(0, 0), once=(1, 1), back_edge=(2, 3), mask_wrap=(17, 121))
LOOP = dict(header="H", latches=["T"], blocks=["H", "T"], exits=["H@0"])
# What a consumer must find. `runs` lists entry state and observed values.
EXPECTED = {
    "B01": dict(loops=[LOOP], runs=[dict(entry={"$A": n}, observed=[a]) for n, a in COUNTS.values()]),
    "B02": dict(loops=[], runs=[dict(entry={"$x": 0, "$y": 5}, observed=[6]), dict(entry={"$x": 3, "$y": 5}, observed=[5])],
                differs=["swapped", "swapped_slots"]),
    "B03": dict(runs=[dict(entry={"$X": 1, "$Y": 2}, observed=[2, 1])], differs=["sequential"],
                wrong=dict(sequential=[2, 2])),
    "B04": dict(loops=[LOOP], runs=[dict(entry={"$A": 1}, observed=[1])], differs=["late_mask"],
                wrong=dict(late_mask=[0])),
    "B05": dict(runs=[dict(entry={"$R": 0x12345678}, observed=[0x1234abcd])], differs=["lost_high"],
                wrong=dict(lost_high=[0xabcd])),
    "B06": dict(runs=[dict(entry={"$V": [10, 20, 30, 40], "$W": [0, 0, 0, 0]}, observed=[[7, 7, 30, 40]])],
                differs=["early_restore"], wrong=dict(early_restore=[[7, 7, 7, 7]])),
    "B07": dict(gaps=dict(entries="irreducible-loop", unknown_target="unknown-target", missing_effect="unknown-effect")),
    "B08": dict(cuts=["entry", "header", "exit"]),
}


def documents():
    for case, pairs in sorted(PAIRS.items()):
        for name, texts in sorted(pairs.items()):
            for side, text in zip(("old", "new"), texts, strict=True):
                yield f"{case}/{name}.{side}.json", flow.parse(text, side)
    for case, row in sorted(EXPECTED.items()):
        yield f"{case}/expected.json", row


def write(path, doc):
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    for name, doc in documents():
        write(ROOT / name, doc)
