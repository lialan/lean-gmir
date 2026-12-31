"""Check 64-bit floating-point values that a function gets and returns as two 32-bit words."""
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
gm = ".lake/build/bin/gmir"
os.environ["GMIR_LLC"] = str(root / ".build/llvm/out/bin/llc")

HEAD = '''--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
  target triple = "amdgcn-amd-amdhsa"
'''
TAIL = '''  attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
...
'''
P, L, R, N = "PROVED", "LICENSED", "REFUTED", "UNKNOWN"
LIVE = ", ".join(f"$vgpr{i}" for i in range(6))
WORDS = [f"%{x}{part}:_(i32) = COPY $vgpr{2 * at + part}" for at, x in enumerate("xyz") for part in (0, 1)]


def merge(name, low=None, high=None):
    return f"%{name}:_(f64) = G_MERGE_VALUES %{low or name + '0'}(i32), %{high or name + '1'}(i32)"


def op(name, *args, flags="", to="r"):
    return f"%{to}:_(f64) = {flags + ' ' if flags else ''}G_{name} " + ", ".join(f"%{a}" for a in args)


def split(name="r", low="r0", high="r1"):
    return f"%{low}:_(i32), %{high}:_(i32) = G_UNMERGE_VALUES %{name}(f64)"


X, Y, Z = map(merge, "xyz")
ADD = [X, Y, op("FADD", "x", "y"), split()]
# The value of the high word is poison if this addition overflows.
OVERFLOW = "%h:_(i32) = nuw G_ADD %x1, %y1"
VECTOR = ["%v:_(<2 x i32>) = G_BUILD_VECTOR %x0(i32), %x1(i32)", "%x:_(f64) = G_BITCAST %v(<2 x i32>)"]
RESULT = ["%w:_(<2 x i32>) = G_BITCAST %r(f64)", "%r0:_(i32), %r1:_(i32) = G_UNMERGE_VALUES %w(<2 x i32>)"]
FUSED = [X, Y, Z, op("FMA", "x", "y", "z", flags="contract"), split()]
SEPARATE = [X, Y, Z, op("FMUL", "x", "y", flags="contract", to="m"), op("FADD", "m", "z", flags="contract"), split()]

# Name: old side, new side, forward status and reverse status.
CASES = {
    "add": ([Z, *ADD], ADD, P, P),
    "bitcast": (ADD, [*VECTOR, Y, op("FADD", "x", "y"), *RESULT], P, P),
    "subtract": ([X, Y, op("FSUB", "x", "y", flags="nnan"), split()],
                 [X, Y, op("FNEG", "y", to="n"), op("FADD", "x", "n", flags="nnan"), split()], P, P),
    # A G_FMA with a rewrite flag has no counterexample, so the reverse direction of the two pairs has no verdict.
    "fuse": (SEPARATE, FUSED, L, N),
    # The two words of the sum are one use of the sum, so the set of permitted results is complete.
    "fuse_wrong": (SEPARATE, [X, Y, Z, op("FMA", "x", "z", "y", flags="contract"), split()], R, N),
    # The first operand of the merge has the low bits, and the first result of the unmerge gets them.
    "input_order": (ADD, [merge("x", "x1", "x0"), Y, op("FADD", "x", "y"), split()], R, R),
    "output_order": (ADD, [*ADD[:-1], split("r", "r1", "r0")], R, R),
    # One poison word makes the 64-bit value poison, and thus the two words of the result.
    "poison_word": ([OVERFLOW, merge("x", "x0", "h"), "%u0:_(i32), %r1:_(i32) = G_UNMERGE_VALUES %x(f64)", Y, op("FADD", "x", "y", to="s"),
                     "%r0:_(i32) = G_TRUNC %s(f64)"],
                    [OVERFLOW, "%r1:_(i32) = COPY %h(i32)", merge("x", "x0", "h"), Y, op("FADD", "x", "y", to="s"),
                     "%r0:_(i32), %u0:_(i32) = G_UNMERGE_VALUES %s(f64)"], P, N),
    "poison_low": ([OVERFLOW, merge("x", "x0", "h"), Y, op("FADD", "y", "y", to="s"), "%r0:_(i32), %u1:_(i32) = G_UNMERGE_VALUES %x(f64)",
                    "%u0:_(i32), %r1:_(i32) = G_UNMERGE_VALUES %s(f64)"],
                   ["%r0:_(i32) = COPY %x0(i32)", Y, op("FADD", "y", "y", to="s"), "%u0:_(i32), %r1:_(i32) = G_UNMERGE_VALUES %s(f64)"], P, R),
}


def module(side):
    names = "".join(f"  define void @{name}() #0 {{\n    unreachable\n  }}\n" for name in CASES)
    functions = ""
    for name, case in CASES.items():
        lines = [f"liveins: {LIVE}", *WORDS, *case[side], "$vgpr0 = COPY %r0(i32)", "$vgpr1 = COPY %r1(i32)",
                 "SI_RETURN implicit $vgpr0, implicit $vgpr1"]
        functions += f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"
    return HEAD + names + TAIL + functions


# The calling convention of the target gives the words of each argument.
CAPTURED = '''target triple = "amdgcn-amd-amdhsa"
define double @fused(double %x, double %y, double %z) #0 {
  %m = fmul contract double %x, %y
  %r = fadd contract double %m, %z
  ret double %r
}
define double @subtract(double %x, double %y) #0 {
  %n = fneg double %y
  %r = fadd nnan double %x, %n
  ret double %r
}
attributes #0 = { "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" }
'''


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return json.loads(result.stdout) if result.stdout else result.stderr


if __name__ == "__main__" and sys.argv[1] == "prove":
    for side in range(2):
        Path(f"words-{side}.mir").write_text(module(side))
    rows = run("diff", "words-0.mir", "words-1.mir", "--strict-ci", "--no-cache", "--output", "words", code=4)["runs"][0]["functions"]
    assert rows.keys() == CASES.keys(), rows.keys()
    for name, (_, _, forward, reverse) in CASES.items():
        row = rows[name]
        assert (row["forwardStatus"], row["reverse"]["status"]) == (forward, reverse), (name, row)
    Path("captured.ll").write_text(CAPTURED)
    rows = run("pass", "captured.ll", "--pass", "amdgpu-prelegalizer-combiner", "--run",
               "llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250 -global-isel -o - %s", "--strict-ci", "--no-cache", "--output", "captured",
               code=8)["runs"][0]["functions"]
    assert {name: row["status"] for name, row in rows.items()} == {"fused": L, "subtract": P}, rows
    assert rows["fused"]["licence"] == {"flags": ["contract"]}, rows
    for row in rows.values():
        assert row["entry"][:2] == [["VGPR0", 0], ["VGPR1", 1]] and row["exit"] == "VGPR0,VGPR1", row
    assert Path("captured/old.mir").read_text().count("G_MERGE_VALUES") == 5

if __name__ == "__main__" and sys.argv[1] == "replay":
    for directory in ("words", "captured"):
        assert run("replay", "--strict", "--evidence", directory, code=0)["status"] == "ACCEPTED", directory
    # A changed order of the words is a change of the input.
    path = Path("words/right.mir")
    saved = path.read_text()
    path.write_text(saved.replace("G_MERGE_VALUES %x0(i32), %x1(i32)", "G_MERGE_VALUES %x1(i32), %x0(i32)", 1))
    assert "mismatch" in run("replay", "--strict", "--evidence", "words", code=2)
    path.write_text(saved)
