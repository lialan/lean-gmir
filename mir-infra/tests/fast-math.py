"""Check the rewrites that a fast-math flag permits, and the flags that the two sides keep, with fixed function pairs."""
import json
import os
import re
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
REWRITES = "contract", "reassoc", "arcp", "afn"


def op(name, *args, flags="", to="r"):
    return f"%{to}:_(f32) = {flags + ' ' if flags else ''}G_{name} " + ", ".join(f"%{a}" for a in args)


def number(name, text):
    return f"%{name}:_(f32) = G_FCONSTANT float {text}"


def fused(flags="", args="xyz"):
    return [op("FMA", *args, flags=flags)]


def separate(product, total=None, name="FADD", args="mz"):
    return [op("FMUL", "x", "y", flags=product, to="m"), op(name, *args, flags=product if total is None else total)]


def inverse(flags="", args="xy", divide=None):
    """x * (1 / y)"""
    return [number("o", "1.000000e+00"), op("FDIV", "o", args[1], flags=flags if divide is None else divide, to="i"),
            op("FMUL", args[0], "i", flags=flags)]


C, A = "contract", "arcp"
THREE, THIRD = number("c", "3.000000e+00"), number("i", "0x3FD5555560000000")
PLAIN_PRODUCT = op("FMUL", "x", "y", to="m")
QUOTIENT, WRONG = [op("FDIV", "x", "y", flags=A)], [op("FDIV", "y", "x", flags="afn")]
NEGATED = op("FNEG", "z", to="n")

# Name: old side, new side, status, and the flags of the licence or a part of the reason.
CASES = {
    # The proof uses the flag of the old side. The new side can have the flag or not.
    "fuse": (separate(C), fused(C), L, [C]),
    "fuse_drop": (separate(C), fused(), L, [C]),
    "fuse_commuted": (separate(C, args="zm"), fused(), L, [C]),
    "fuse_subtract": (separate(C, name="FSUB"), [NEGATED, *fused(args="xyn")], L, [C]),
    "fuse_more_flags": (separate("nnan nsz contract"), fused("nnan nsz contract"), L, [C]),
    "reciprocal": (QUOTIENT, inverse(A), L, [A]),
    "reciprocal_drop": (QUOTIENT, inverse(), L, [A]),
    "reciprocal_constant": ([THREE, op("FDIV", "x", "c", flags=A)], [THIRD, op("FMUL", "x", "i")], L, [A]),
    # LLVM permits this rewrite in the two directions.
    "quotient": (inverse(A), QUOTIENT, L, [A]),
    "fuse_double": (separate(C), fused(C), L, [C]),
    "fuse_vector": (separate(C), fused(C), L, [C]),
    # Two rewrites in one function.
    "fuse_chain": ([op("FMUL", "x", "y", flags=C, to="m"), op("FADD", "m", "z", flags=C, to="s"), op("FMUL", "s", "y", flags=C, to="t"),
                    op("FADD", "t", "x", flags=C)], [op("FMA", "x", "y", "z", flags=C, to="s"), op("FMA", "s", "y", "x", flags=C)], L, [C]),
    # The fused result can be infinite if the two separate results are finite. Then ninf gives poison.
    "fuse_ninf": (separate("ninf contract"), fused("ninf contract"), R, None),
    # Each instruction of the expression needs the flag.
    "fuse_plain": (separate(""), fused(), R, None),
    "fuse_product": (separate(C, ""), fused(), R, None),
    "fuse_total": (separate("", C), fused(), R, None),
    "reciprocal_plain": ([op("FDIV", "x", "y")], inverse(), R, None),
    # The reverse of a contraction is not a contraction.
    "split": (fused(C), separate(C), R, None),
    # The flag does not permit these results.
    "fuse_wrong": (separate(C), fused(args="xzy"), R, None),
    "reciprocal_wrong": (QUOTIENT, inverse(args="yx"), R, None),
    # Each use of a product has its own fusion.
    "second_use": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="s"), op("FSUB", "s", "m")],
                   [PLAIN_PRODUCT, op("FMA", "x", "y", "z", to="s"), op("FSUB", "s", "m")], L, [C]),
    "second_use_wrong": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="s"), op("FSUB", "s", "m")],
                         [PLAIN_PRODUCT, op("FMA", "x", "z", "y", to="s"), op("FSUB", "s", "m")], R, None),
    # The old side has a permitted fusion, but no result depends on it.
    "dead_rewrite": ([*separate(C)[:1], op("FADD", "m", "z", flags=C, to="d"), *fused()], fused(), P, "programVerified"),
    # The new side permits a rewrite that the old side does not permit.
    "contract_added": (separate(""), separate(C), R, None),
    "arcp_added": ([op("FDIV", "x", "y")], QUOTIENT, R, None),
}
# No rewrite is necessary, so the proof has no licence. A side with fewer flags is also a permitted form.
for flag in REWRITES:
    CASES[f"{flag}_kept"] = ([op("FADD", "x", "y", flags=flag), NEGATED], [op("FADD", "x", "y", flags=flag)], P, None)
    CASES[f"{flag}_dropped"] = ([op("FADD", "x", "y", flags=flag)], [op("FADD", "x", "y")], P, None)
    CASES[f"{flag}_new"] = ([op("FADD", "x", "y")], [op("FADD", "x", "y", flags=flag)], N,
                            f"each rewrite flag of the new G_FADD: {flag}")
CASES |= {
    # The change has its own proof, which does not use the flag.
    "independent": ([op("FNEG", "x", to="n"), op("FNEG", "n", to="m"), op("FADD", "m", "y", flags=C)], [op("FADD", "x", "y")], P, None),
    "subset": ([op("FMUL", "x", "y", flags="contract reassoc arcp")], [op("FMUL", "x", "y", flags="contract arcp")], P, None),
    "not_subset": ([op("FMUL", "x", "y", flags="contract")], [op("FMUL", "x", "y", flags="contract afn")], N,
                   "each rewrite flag of the new G_FMUL: contract afn"),
    # The set of the results of a reassociation has no model.
    "reassociate": ([op("FADD", "x", "y", flags="reassoc", to="m"), op("FADD", "m", "z", flags="reassoc")],
                    [op("FADD", "y", "z", flags="reassoc", to="m"), op("FADD", "x", "m", flags="reassoc")], N, "the flag reassoc of G_FADD"),
    # An approximate value is not known. The same operation has the same value.
    "approximate": ([op("FDIV", "x", "y", flags="afn"), NEGATED], [op("FDIV", "x", "y", flags="afn")], P, "opaqueVerified"),
    "approximate_other": ([op("FDIV", "x", "y", flags="afn")], WRONG, N, "value of an operation is not known: G_FDIV with the flag afn"),
    # The model does not have each permitted form of these old sides, so a difference is no counterexample.
    "divide_to_multiply": ([op("FDIV", "y", "z", flags=A, to="p"), op("FDIV", "x", "p", flags=A)],
                           [op("FDIV", "z", "y", flags=A, to="q"), op("FMUL", "x", "q", flags=A)], N, "the flag arcp of G_FDIV and G_FDIV"),
    "multiply_to_divide": ([op("FDIV", "z", "y", flags=A, to="q"), op("FMUL", "x", "q", flags=A)],
                           [op("FDIV", "y", "z", flags=A, to="p"), op("FDIV", "x", "p", flags=A)], N, "the flag arcp of G_FDIV and G_FMUL"),
    "two_reciprocals": ([number("o", "1.000000e+00"), THREE, number("b", "7.000000e+00"), op("FDIV", "o", "c", flags=A, to="i"),
                         op("FMUL", "b", "i", flags=A, to="d"), op("FDIV", "x", "d", flags=A)],
                        [THREE, number("b", "7.000000e+00"), op("FDIV", "c", "b", flags=A, to="q"), op("FMUL", "x", "q", flags=A)], N,
                        "other reciprocals of a constant"),
    "through_integer": ([*separate(C)[:1], "%i:_(i32) = G_BITCAST %m(f32)", "%w:_(i64) = G_ZEXT %i(i32)", "%t:_(i32) = G_TRUNC %w(i64)",
                         "%n:_(f32) = G_BITCAST %t(i32)", op("FADD", "n", "z", flags=C)], fused(C), N, "the flag contract of G_FMUL and G_FADD"),
    "through_negation": ([*separate(C)[:1], op("FNEG", "m", to="n"), op("FSUB", "z", "n", flags=C)], fused(C), N,
                         "the flag contract of G_FMUL and G_FSUB"),
    "through_product": ([number("o", "1.000000e+00"), *separate(C)[:1], op("FMUL", "m", "o", to="n"), op("FADD", "n", "z", flags=C)], fused(C), N,
                        "the flag contract of G_FMUL and G_FADD"),
    "three_products": ([op("FMUL", "x", "y", flags=C, to="m"), op("FMUL", "m", "z", flags=C)],
                       [op("FMUL", "y", "z", flags=C, to="m"), op("FMUL", "x", "m", flags=C)], N, "the flag contract of G_FMUL and G_FMUL"),
    "nsz_of_sum": (separate(C, "nsz contract"), [op("FMA", "x", "y", "z", flags="nsz contract")], N, "a part of the nsz flags"),
    "wrong_constant": ([THREE, op("FDIV", "x", "c", flags=A)], [THREE, op("FMUL", "x", "c")], N, "other reciprocals of a constant"),
    "constant_factor": ([THIRD, op("FMUL", "x", "i", flags=A)], [THREE, op("FDIV", "x", "c")], N, "by the reciprocal of a constant"),
    "approximate_root": ([op("FSQRT", "x", flags="afn")], [op("FSQRT", "x")], N, "G_FSQRT"),
}
EQUIV = {
    # Forward and reverse status, and the status of the two directions together.
    "quotient": (QUOTIENT, inverse(A), L, L, L),
    "kept": ([op("FADD", "x", "y", flags=C), NEGATED], [op("FADD", "x", "y", flags=C)], P, P, P),
    "fuse": (separate(C), fused(C), L, R, R),
}


def body(name, lines):
    """The function reads only the inputs that it uses. The name of the case can select a type with 64 bits."""
    ty = {"fuse_double": "f64", "fuse_vector": "<2 x f32>"}.get(name, "f32")

    def register(at):
        return f"$vgpr{at}" if ty == "f32" else f"$vgpr{2 * at}_vgpr{2 * at + 1}"

    used = set(re.findall(r"%(\w+)", " ".join(lines)))
    entry = [f"%{x}:_({ty}) = COPY {register(at)}" for at, x in enumerate("xyz") if x in used]
    return ["bb.0:", "liveins: " + ", ".join(f"$vgpr{i}" for i in range(6)), *entry, *(line.replace("(f32)", f"({ty})") for line in lines),
            f"{register(16)} = COPY %r({ty})", f"S_ENDPGM 0, implicit {register(16)}"]


def module(cases, side):
    names = "".join(f"  define void @{name}() #0 {{\n    unreachable\n  }}\n" for name in cases)
    functions = "".join(f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n" +
                        "".join(("  " if line.startswith("bb.") else "    ") + line + "\n" for line in body(name, case[side])) + "...\n"
                        for name, case in cases.items())
    return HEAD + names + TAIL + functions


def run(*args, code):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return json.loads(result.stdout) if result.stdout else result.stderr


def compare(directory, cases, code, *options):
    paths = []
    for side in range(2):
        path = Path(f"{directory}-{side}.mir")
        path.write_text(module(cases, side))
        paths.append(path)
    report = run("diff", *paths, *options, "--strict-ci", "--no-cache", "--output", directory, code=code)
    rows = report["runs"][0]["functions"]
    assert rows.keys() == cases.keys(), rows.keys()
    return rows, report["summary"]


def decided(name, row, status, detail):
    assert row["status"] == status, (name, row)
    assert ("licence" in row, "witness" in row, "claim" in row) == (status == L, status == R, status != N), (name, row)
    if status == L:
        assert row["licence"] == {"flags": detail} and row["conclusion"] == "licensed_refinement", (name, row)
    elif status == N:
        assert detail in row["reason"], (name, row)
    elif detail:
        assert row["theorem"] == detail, (name, row)


def rewrite(name, old, new):
    text = "inputs %x:_(f32), %y:_(f32), %z:_(f32)\n" + "\n".join([*old, "ret %r", "=>", *new, "ret %r"]) + "\n"
    return text.replace("i32", "i16").replace("i64", "i32").replace("f32", "f16") if name in HALF else text


def rejected(directory, name, change, message):
    path = Path(directory) / name
    saved = path.read_text()
    changed = change(saved)
    assert changed != saved, name
    path.write_text(changed)
    error = run("replay", "--strict", "--evidence", directory, code=2)
    path.write_text(saved)
    assert message in error, error


# The rewrite path has no model of these flags. Its fallback gives the answer of the functions. A function of the fallback has no
# G_FCONSTANT.
FILES = {name: CASES[name] for name in ("fuse", "split", "contract_dropped", "contract_new", "reassociate")}
HALF = "fuse_product", "multiply_to_divide", "through_integer", "through_negation", "fuse_commuted"
FILES |= {name: CASES[name] for name in HALF}
FILES["reciprocal"] = (QUOTIENT, ["%k:_(i32) = G_CONSTANT i32 1065353216", "%o:_(f32) = G_BITCAST %k(i32)", *inverse(A)[1:]], L, [A])

if __name__ == "__main__" and sys.argv[1] == "prove":
    rows, summary = compare("licence", CASES, 4, "--forward")
    for name, (_, _, status, detail) in CASES.items():
        decided(name, rows[name], status, detail)
    count = [case[2] for case in CASES.values()].count
    assert (summary["proven"], summary["licensed"], summary["refuted"], summary["unknown"]) == tuple(map(count, (P, L, R, N))), summary
    # The verdict of a report is also different from the verdict of a plain proof.
    _, summary = compare("only", {"fuse": CASES["fuse"]}, 8, "--forward")
    assert summary["verdict"] == L and summary["proven"] == 0, summary
    _, summary = compare("mixed", {name: CASES[name] for name in ("fuse", "contract_kept")}, 8, "--forward")
    assert summary["verdict"] == L and summary["proven"] == 1, summary
    _, summary = compare("partial", {name: CASES[name] for name in ("fuse", "not_subset")}, 6, "--forward")
    assert summary["verdict"] == "PARTIAL", summary
    rows, _ = compare("both", EQUIV, 4)
    for name, (_, _, forward, reverse, status) in EQUIV.items():
        row = rows[name]
        assert (row["forwardStatus"], row["reverse"]["status"], row["status"]) == (forward, reverse, status), (name, row)
        assert ("licence" in row, "licence" in row["reverse"]) == (forward == L, reverse == L), (name, row)
        if status != R:
            assert row["conclusion"] == ("licensed_equivalence" if status == L else "behavioral_equivalence"), (name, row)
    for name, (old, new, _, _) in FILES.items():
        Path(f"file-{name}.mir").write_text(rewrite(name, old, new))
    report = run("verify", *(f"file-{name}.mir" for name in FILES), "--strict-ci", "--output", "files", code=4)
    for (name, (_, _, status, detail)), row in zip(FILES.items(), report["results"], strict=True):
        assert row["status"] == status, (name, row)
        if status == N:
            assert detail in row["reason"] and "replay" not in row, (name, row)
            continue
        assert row["path"] == "function" and row["replay"] == "ACCEPTED", (name, row)
        assert row.get("licence") == ({"flags": detail} if status == L else None), (name, row)

if __name__ == "__main__" and sys.argv[1] == "replay":
    for directory in ("licence", "only", "mixed", "partial", "both", "files"):
        assert run("replay", "--strict", "--evidence", directory, code=0)["status"] == "ACCEPTED", directory
    # A changed answer, a changed flag, a changed theorem and a changed input have no acceptance.
    rejected("only", "report.json", lambda text: text.replace('"LICENSED"', '"PROVED"'), "mismatch")
    rejected("only", "report.json", lambda text: text.replace('"flags":["contract"]', '"flags":["arcp"]'), "mismatch")
    rejected("only", "claim-0.lean", lambda text: text.replace("usesLicence certificates = true", "usesLicence certificates = false"),
             "missing witness")
    rejected("only", "right.mir", lambda text: text.replace("G_FMA %x, %y, %z", "G_FMA %x, %z, %y"), "mismatch")
