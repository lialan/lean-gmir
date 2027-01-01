"""Check the rewrite files that only the function path decides.

gmir verify, prove and export-lean use two paths. The rewrite path decides first, and its PROVED or REFUTED is the
result. For UNSUPPORTED or UNKNOWN the driver writes the rewrite as two functions with a virtual interface (see
interface.py) and tries the path of gmir diff --interface. These fields tell which path gave an answer:

    path             "function" in a row, a direction or a certificate of the function path. The rewrite path adds
                     no field, so its reports did not change.
    functionReason   the reason of the function path, next to the status and the reason of the rewrite path. It is
                     there only if the rewrite path rejects the file and the function path has no verdict.

The rewrite path calls some operations without a scalar meaning INVALID_INPUT, for example G_FSQRT. The function path
also tries these files.

A file has no second path if the functions cannot state it: a target line, a scalable type, G_VSCALE, G_FCONSTANT, a
numeric JSON statement, a policy, an interleave or a banks form, or an instruction that LLVM rejects for the
functions. gmir check and gmir eval describe the statement of the rewrite path only.

For a measurement, GMIR_FUNCTION_FIRST=1 makes verify run each path alone and report both answers in "paths". See
rewrite-paths.py."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gmir = Path(".lake/build/bin/gmir").resolve()
examples = Path(__file__).resolve().parents[2] / "examples"
P, R, U, N, I = "PROVED", "REFUTED", "UNSUPPORTED", "UNKNOWN", "INVALID_INPUT"
FLOATS = "inputs %x:_(f32), %y:_(f32)\n"
BYTES = "inputs %x:_(i8), %y:_(i8)\n"
SUBTRACT = "%r:_(f32) = nnan ninf nsz G_FSUB %x, %y\nret %r\n=>\n"
QUOTIENT = "%r:_(i8) = G_UDIV %x, %y\nret %r\n"
# The new division traps if the divisor is zero. The multiplication keeps it live.
TRAP = "ret i8 0\n=>\n%q:_(i8) = G_UDIV %x, %y\n%r:_(i8) = G_MUL %q, i8 0\nret %r\n"

# Name: text, status, and the witness of a refuted rewrite if it is unique.
CASES = {
    "float": (FLOATS + SUBTRACT + "%n:_(f32) = G_FNEG %y\n%r:_(f32) = nnan ninf nsz G_FADD %x, %n\nret %r\n", P),
    "float-sign": (FLOATS + SUBTRACT + "%r:_(f32) = nnan ninf nsz G_FADD %x, %y\nret %r\n", R),
    # The new side of a program with choices traps, or the witness needs more than 64 bits. No text of a counterexample
    # can stop the other files of the batch.
    "choice-trap": ("inputs %x:_(f32), %a:_(i8), %b:_(i8)\n%s:_(f32) = G_FSQRT %x\nret %s, %a\n=>\n"
                    "%s:_(f32) = G_FSQRT %x\n%q:_(i8) = G_UDIV %a, %b\n%z:_(i8) = G_AND %q, i8 0\n"
                    "%r:_(i8) = G_OR %a, %z\nret %s, %r\n", R),
    "choice-wide": ("inputs %x:_(f32), %w:_(i128)\n%s:_(f32) = G_FSQRT %x\nret %s, %w\n=>\n%s:_(f32) = G_FSQRT %x\n"
                    f"%r:_(i128) = G_AND %w, i128 {2**127 - 1}\nret %s, %r\n", R),
    # The reverse direction has no claim, because the order of the steps on its new side is free.
    "minimum": ("%r:_(f32) = G_VECREDUCE_FMINIMUM %x(<2 x f32>)\nret %r\n=>\n"
                "%a:_(f32), %b:_(f32) = G_UNMERGE_VALUES %x\n%r:_(f32) = G_FMINIMUM %a, %b\nret %r\n", P),
    "divisor": (BYTES + "%q:_(i8) = G_UDIV %x, %y\n%r:_(i8) = G_ADD %q, i8 0\nret %r\n=>\n" + QUOTIENT, P),
    "divisor-signed": (BYTES + QUOTIENT + "=>\n%r:_(i8) = G_SDIV %x, %y\nret %r\n", R),
    "trap": (BYTES + "pre defined(%x) && defined(%y)\n" + TRAP, R),
    "trap-nonzero": (BYTES + "pre defined(%x) && defined(%y)\npre nonzero(%y)\n" + TRAP, P),
    "freeze": ("%r:_(i8) = G_ADD %x(i8), %y(i8)\nret %r\n=>\n%s:_(i8) = G_ADD %x, %y\n%r:_(i8) = G_FREEZE %s\nret %r\n", P),
    "freeze-sub": ("%r:_(i8) = G_ADD %x(i8), %y(i8)\nret %r\n=>\n%s:_(i8) = G_SUB %x, %y\n%r:_(i8) = G_FREEZE %s\nret %r\n", R),
    # Only a poison %x is a counterexample. The report names it, see the check of "freeze-removed" below.
    "freeze-removed": (BYTES + "%r:_(i8) = G_FREEZE %x\nret %r\n=>\nret %x\n", R),
    # An annotation on an operand becomes a fact of the interface.
    "known": (BYTES + "%z:_(i8) = G_AND %x KnownBits:00000001, i8 1\n%r:_(i8) = G_UDIV %y, %z\nret %r\n=>\n"
              "%r:_(i8) = G_UDIV %y, i8 1\nret %r\n", P),
    "known-two": ("%r:_(i8) = G_UDIV %x(i8), %y(i8) KnownBits:00000010\nret %r\n=>\nret %x\n", R),
}
# Name: text, reason of the rewrite path, reason of the function path or None.
OPEN = {
    "power": ("%r:_(f32) = G_FPOW %x(f32), %y(f32)\nret %r\n=>\n%r:_(f32) = G_FPOW %x, %y\nret %r\n",
              "no scalar semantics: G_FPOW with operand types f32, f32 and result type f32 at line 1", "unsupported G_FPOW"),
    # One order of the steps is selected on the old side. A difference from it is no counterexample.
    "order": ("%r:_(f32) = G_VECREDUCE_FMINIMUM %x(<2 x f32>)\nret %r\n=>\n"
              "%r:_(f32), %b:_(f32) = G_UNMERGE_VALUES %x\nret %r\n",
              "unsupported vector reduction: G_VECREDUCE_FMINIMUM with operand type <2 x f32> and result type f32 "
              "at line 1", "no proof for one order of the steps, and no counterexample because the order is free: "
              "G_VECREDUCE_FMINIMUM"),
    # The exponent of a NaN is not specified. The rewrite path has one representative, and the function path has no
    # G_FFREXP without a target.
    "exponent": ("%m:_(f16), %e:_(i16) = G_FFREXP %x(f16) KnownBits:0111110000000001\nret %e\n=>\nret i16 1\n",
                 "neither proof nor counterexample checked", None),
    # No register can replace the immediate of this opcode, and the functions do not state it.
    "vscale": ("%r:_(i64) = G_VSCALE i64 1\nret %r\n=>\n%r:_(i64) = G_VSCALE i64 1\nret %r\n",
               "unsupported rewrite operation G_VSCALE with result type i64 at line 1", None),
}
# Forward and reverse status of a run with --equiv.
EQUIV = {"float": (P, P), "divisor": (P, P), "divisor-signed": (R, R), "trap-nonzero": (P, P), "known": (P, R),
         "freeze": (P, R), "freeze-removed": (R, P), "minimum": (P, N)}


def chain(ty, count, other="%y"):
    """A sum with one step for each register. The sides differ in the operands of the first step."""
    steps = "".join(f"%a{k}:_({ty}) = G_ADD %a{k - 1}, {other or f'%a{k - 1}'}\n" for k in range(1, count))
    sides = (f"%a0:_({ty}) = G_ADD {first}\n{steps}ret %a{count - 1}\n" for first in ("%x, %y", "%y, %x"))
    return f"inputs %x:_({ty}), %y:_({ty})\n" + "=>\n".join(sides)


def rule(what, count, limit):
    return f"too many {what} in the rule of the two functions: {count}, the maximum is {limit}"


SIZE = "too many instructions: the maximum is 64 scalar operations on both sides"
BYTES16 = "unsupported vector type <16 x i8> at line 1: inputs %x:_(<16 x i8>)"
NAMES = ", ".join(f"%x{k}" for k in range(17))
# Files over a limit: text, reason of the rewrite path, reason of the function path or None. The decoder of the library
# has limits that the function path does not have. Such a file must not stop the other files of a batch.
LIMITS = {
    "terms": (chain("i8", 9, None), "expression budget: more than 256 terms in one value, or more than 4096 terms in all results",
              "the decoder of the library rejects the rule of the two functions: expression budget"),
    "lanes": (chain("<16 x i8>", 3), BYTES16 + ", %y:_(<16 x i8>)", rule("input lanes", 32, 16)),
    "steps": (chain("<4 x i8>", 17), SIZE, rule("scalar operations", 136, 64)),
    "steps-wrong": (chain("<4 x i8>", 17).replace("G_ADD %y, %x", "G_SUB %x, %y"), SIZE, rule("scalar operations", 136, 64)),
    "operations": (chain("i8", 65), SIZE, "large DAG without closed cuts"),
    "inputs": (f"inputs {NAMES.replace(',', ':_(i8),')}:_(i8)\nret {NAMES}\n=>\nret {NAMES}\n",
               "too many inputs or results: the maximum is 16 inputs and 64 results",
               "interface size: the maximum is 16 inputs and 64 results"),
    "results": ("inputs %x:_(<16 x i8>)\n" + "=>\n".join(["ret %x, %x, %x, %x, %x\n"] * 2), BYTES16, "rule interface limit"),
    "width": (chain("i300", 1), "scalar width 300, the maximum is 256 at line 1: inputs %x:_(i300), %y:_(i300)",
              "unsupported interface type i300"),
    "facts": ("inputs %x:_(i16)\n" + "".join(f"pre urange(%x, 1, {k + 2})\n" for k in range(257)) + "ret %x\n=>\nret %x\n",
              "too many guards: the maximum is 256 at line 258: pre urange(%x, 1, 258)", None),
    "text": ("ret %x(s32)\n=>\nret %x\n;" + " " * 262144, "rewrite too large: the maximum is 262144 bytes", None),
}
# The rewrite path decides these examples. Without the fields "witnessSearch" and "premises", which are newer, the report is
# equal to the report of the driver before it had a second path.
SAME = ("add-zero", "weak", "drop-nuw")
REPORT = "001e6e2611576ce9e6c3de1ebe94ce7cdc8bd0aafbb9bd51e91ed8775a76b13a"


def run(*args, code):
    p = subprocess.run([gmir, *args], capture_output=True, text=True)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    return json.loads(p.stdout) if p.stdout else p.stderr


def path(name):
    return Path(f"functions-{name}.mir")


def decided(row, status, name):
    names = {"choice-trap": ["%x", "%a", "%b"], "choice-wide": ["%x", "%w"], "minimum": ["%x"]}.get(name, ["%x", "%y"])
    assert (row["status"], row["path"], row["scope"]) == (status, "function", "Rewrite"), (name, row)
    assert row["assumptions"]["inputs"] == names and row["replay"] == "ACCEPTED", (name, row)
    assert ("witness" in row, "counterexample" in row) == (status == R,) * 2, (name, row)


if __name__ == "__main__" and sys.argv[1] == "prove":
    for name, (text, *_) in (CASES | OPEN).items():
        path(name).write_text(text)
    report = run("verify", *map(path, [*CASES, *OPEN]), "--output", "functions", code=2)
    rows = dict(zip([*CASES, *OPEN], report["results"], strict=True))
    for name, (_, status) in CASES.items():
        decided(rows[name], status, name)
    # The facts permit only the divisor two, and only the divisor zero makes the defined inputs of "trap" fail.
    assert rows["known-two"]["witness"][0][1] == 2, rows["known-two"]
    counterexample(rows["known-two"], [8] * 2, 1)
    assert rows["trap"]["witness"][0][1] == 0 and rows["trap"]["ends"] == {"old": "returns", "new": "undefined"}
    # An input without a value is "poison" with its known bits, as in the rewrite path, and not a number.
    (x, _), ((old, new),) = rows["freeze-removed"]["witness"]
    assert x == ["poison", "00", "00"] and old is not None and new is None, rows["freeze-removed"]
    assert rows["freeze-removed"]["counterexample"]["witness"]["%x"] == x, rows["freeze-removed"]
    # A poison divisor also has no result.
    assert len(rows["choice-trap"]["witness"][0]) == 3 and rows["choice-trap"]["ends"] == rows["trap"]["ends"]
    # The new side clears only the highest bit, so each witness has this bit.
    assert int(rows["choice-wide"]["witness"][0][1]) >> 127 == 1, rows["choice-wide"]
    for name, (_, reason, other) in OPEN.items():
        row = rows[name]
        status = {"order": I, "exponent": N}.get(name, U)
        assert (row["status"], row["reason"], row.get("functionReason")) == (status, reason, other), (name, row)
        assert "path" not in row, (name, row)
    report = run("verify", *map(path, EQUIV), "--equiv", "--explain", "--output", "functions-equiv", code=0)
    rows_equiv = dict(zip(EQUIV, report["results"], strict=True))
    for (name, sides), row in zip(EQUIV.items(), report["results"], strict=True):
        assert row["status"] == (R if R in sides else N if N in sides else P), (name, row)
        for side, status in zip(("forward", "reverse"), sides, strict=True):
            if status == N:
                assert (row[side]["status"], row[side]["path"]) == (N, "function"), (name, row)
                # The binding has no claim, so the trace is empty. Replay writes the same field.
                assert row[side]["explain"] == [], (name, row)
            else:
                decided(row[side], status, name)
    # The sum is poison if one input is poison, and a frozen sum has a value.
    assert ["poison", "00", "00"] in rows_equiv["freeze"]["reverse"]["witness"][0], rows_equiv["freeze"]
    # The first file runs before the library check and the others after it, in processes of their own.
    for name, (text, *_) in LIMITS.items():
        path(name).write_text(text)
    names = ["terms", "float-sign", *list(LIMITS)[1:], "freeze"]
    report = run("verify", *map(path, names), "--output", "functions-limits", code=0)
    assert report["summary"]["discovered"] == len(names) == len(report["results"]), report["summary"]
    for name, row in zip(names, report["results"], strict=True):
        if name in CASES:
            decided(row, CASES[name][1], name)
        else:
            assert (row["status"], row["reason"], row.get("functionReason")) == (U, *LIMITS[name][1:]), (name, row)
    files = [Path(f"same-{name}.mir") for name in SAME]
    for name, file in zip(SAME, files, strict=True):
        file.write_text((examples / f"{name}.mir").read_text())
    run("verify", *files, "--equiv", "--output", "functions-same", code=0)
    text = Path("functions-same/report.json").read_bytes()
    assert hashlib.sha256(text).hexdigest() == REPORT, text
else:
    for directory in ("functions", "functions-equiv", "functions-limits"):
        answer = run("replay", "--strict", "--evidence", directory, code=0)
        assert answer["status"] == "ACCEPTED" and answer["libraryChecks"] == 1, answer
    # A certificate is valid for the text of its rewrite only.
    rows = dict(zip([*CASES, *OPEN], json.loads(Path("functions/report.json").read_text())["results"], strict=True))
    for name, old, new in (("known", "KnownBits:00000001", "KnownBits:00000011"), ("float-sign", "G_FADD", "G_FSUB")):
        saved = Path("functions", rows[name]["certificate"])
        if name == "known":
            assert run("replay", "--strict", saved, code=0)["status"] == P
        evidence = json.loads(saved.read_text())
        assert evidence["path"] == "function" and old in evidence["rewrite"], evidence
        evidence["rewrite"] = evidence["rewrite"].replace(old, new)
        forged = Path("functions-forged.gmir")
        forged.write_text(json.dumps(evidence, sort_keys=True, separators=(",", ":")) + "\n")
        assert "REPLAY_REJECTED" in run("replay", "--strict", forged, code=2), name
    # The witness belongs to the evidence: a poison input cannot become a number, and no input can be missing.
    saved = json.loads(Path("functions", rows["freeze-removed"]["certificate"]).read_text())
    for inputs in ([0, saved["result"]["witness"][0][1]], saved["result"]["witness"][0][1:]):
        forged = Path("functions-forged.gmir")
        changed = json.loads(json.dumps(saved))
        changed["result"]["witness"][0] = inputs
        forged.write_text(json.dumps(changed, sort_keys=True, separators=(",", ":")) + "\n")
        assert "REPLAY_REJECTED" in run("replay", "--strict", forged, code=2), inputs
