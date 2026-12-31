"""Check the field "premises": can the facts of a claim be true together?

A proof with facts that contradict each other says nothing. The verdict does not change, but the field shows it, and
--strict-ci gives the exit code CODE. The check
is for inputs with defined values, because a fact usually permits poison. A value that satisfies the facts is a fixed
expectation only if no other value satisfies them."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

gm = ".lake/build/bin/gmir"
root = Path(__file__).resolve().parents[2]
os.environ["GMIR_LLC"] = str(root / ".build/llvm/out/bin/llc")
SAME, OTHER, FREE = "satisfiable", "contradictory", "undecided"
CODE = 10
ADD, SWAPPED, SUB = "G_ADD %x, %y", "G_ADD %y, %x", "G_SUB %x, %y"


def rewrite(kind, *facts, old=ADD, new=SWAPPED):
    """Two sides that are equal for all inputs, so the facts do not decide the verdict."""
    cast = []
    if kind == "f32":
        old, new = (text.replace("%x", "%b") for text in (old, new))
        cast = ["%b:_(i32) = G_BITCAST %x(f32)"]
    width = "i8" if kind == "i8" else "i32"
    side = lambda text: [*cast, f"%r:_({width}) = {text}", "ret %r"]
    return "\n".join([f"inputs %x:_({kind}), %y:_({width})", *("pre " + fact for fact in facts), *side(old), "=>", *side(new)]) + "\n"


# The file, the status and the lines that contradict each other.
FILES = {
    "ranges": (rewrite("i32", "urange(%x, 1, 5)", "nonzero(%y)", "urange(%x, 9, 12)"), OTHER, [2, 4]),
    # A poison input satisfies both facts.
    "bits": (rewrite("i8", "%x KnownBits:1???????", "urange(%x, 1, 5)"), OTHER, [2, 3]),
    "class": (rewrite("f32", "%x FPClasses:(snan qnan)", "urange(%x, 0, 5)"), OTHER, [2, 3]),
    # One line contradicts itself.
    "line": (rewrite("i32", "defined(%x) && zero(%x) && nonzero(%x)"), OTHER, [2]),
    # Only 9 satisfies the facts of %x.
    "one": (rewrite("i32", "urange(%x, 5, 9)", "srange(%x, 9, 16)"), SAME, "9"),
    "many": (rewrite("i32", "urange(%x, 5, 9)"), SAME, None),
    "none": (rewrite("i32"), None, None),
    # No power of two is in the range. Lean has no proof of this.
    "open": (rewrite("i32", "powerof2(%x)", "urange(%x, 5, 7)"), FREE, [2, 3]),
}
COUNTS = {SAME: 2, OTHER: 4, FREE: 1}
# Each of these legal facts belongs to one lowering, and the tool has no check for it. The verdict does not depend on the check.
CLOSED = [root / "examples" / name for name in ("readanylane.mir", "bf16-add.mir")]
# These claims have no proof and no counterexample, or their facts are the facts of another file on other lines.
CONTRADICTION = ("defined(%x)", "urange(%x, 1, 5)", "nonzero(%y)", "urange(%x, 9, 12)")
ROWS = {
    "unknown": (rewrite("i32", *CONTRADICTION, new=SUB), "UNKNOWN", [3, 5]),
    "first": (FILES["ranges"][0], "PROVED", [2, 4]),
    "later": (FILES["ranges"][0].replace("\npre ", "\n\npre ", 1), "PROVED", [3, 5]),
}
# What a change of the evidence can write instead of a contradiction.
HIDDEN = {"status": FREE, "reason": "the check did not finish in its limit of 15 seconds, or Lean stopped"}
# The facts agree. The counterexample satisfies them.
WRONG = rewrite("i32", "urange(%y, 5, 9)", new=SUB)


def run(*args, code=0, noted=False):
    result = subprocess.run([gm, *args], capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    assert ("[CONTRADICTORY_PREMISES]" in result.stderr) == (noted or code == CODE), (args, result.stderr)
    return json.loads(result.stdout) if result.stdout else result.stderr


def check(row, status, detail):
    premises = row.get("premises")
    if status is None:
        assert premises is None, row
        return
    assert premises["status"] == status and "claim" not in premises, row
    if status == SAME:
        assert detail is None or premises["values"][0] == detail, row
    else:
        assert [int(fact.split(":")[0].removeprefix("line ")) for fact in premises["facts"]] == detail, row
        assert ("says nothing" if status == OTHER else "Lean has no proof") in premises["reason"], row


def function(name, text):
    return (f"---\nname: {name}\nbody: |\n  bb.0:\n    %x:_(i32) = G_IMPLICIT_DEF\n    %y:_(i32) = G_IMPLICIT_DEF\n"
            f"    %r:_(i32) = {text}\n    FAKE_USE %r\n...\n")


def text_of(fields):
    """The canonical form of the evidence."""
    return json.dumps(fields, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"


def functions(directory, code, status, *facts, new=SWAPPED):
    """Two functions with one interface file."""
    for name, text in (("old", ADD), ("new", new)):
        Path(f"{directory}-{name}.mir").write_text(function("f", text) + function("g", text))
    Path(f"{directory}.txt").write_text("inputs %x:_(i32), %y:_(i32)\n" + "".join(f"pre {fact}\n" for fact in facts) + "ret i32\n")
    report = run("diff", f"{directory}-old.mir", f"{directory}-new.mir", "--interface", f"{directory}.txt", "--strict-ci",
                 "--output", directory, code=code)
    rows = report["runs"][0]["functions"]
    assert report["summary"].get("premises") == (status and {status: 2}), report["summary"]
    return rows


def rejected(source, change, *evidence):
    text = Path(source).read_text()
    assert change(text) != text
    Path(source).write_text(change(text))
    error = run("replay", "--strict", *evidence, code=2)
    # The text of the changed evidence has the correct form, so the reason is its content.
    assert "noncanonical" not in error, error
    Path(source).write_text(text)


if __name__ == "__main__" and sys.argv[1] == "prove":
    for name, (text, _, _) in FILES.items():
        Path(f"premise-{name}.mir").write_text(text)
    report = run("verify", *(f"premise-{name}.mir" for name in FILES), "--strict-ci", "--output", "premise-files", code=CODE)
    for row, (_, status, detail) in zip(report["results"], FILES.values(), strict=True):
        assert (row["status"], row["replay"]) == ("PROVED", "ACCEPTED"), row
        check(row, status, detail)
    assert report["summary"]["premises"] == COUNTS, report["summary"]
    report = run("verify", *CLOSED, "--strict-ci", "--output", "premise-closed")
    for row in report["results"]:
        assert (row["status"], row["replay"]) == ("PROVED", "ACCEPTED"), row
        assert row["premises"] == {"status": FREE, "reason": "the tool has no check for these facts"}, row
    Path("premise-wrong.mir").write_text(WRONG)
    # Without the option the exit code does not change. A counterexample keeps its code.
    row = run("prove", "premise-line.mir")
    assert row["summary"]["premises"] == {OTHER: 1}, row
    run("verify", "premise-line.mir", "premise-wrong.mir", "--strict-ci", "--output", "premise-both", code=4, noted=True)
    # Both directions have the same facts.
    row = run("prove", "premise-ranges.mir", "--equiv", "--strict-ci", "--certificate", "premise-ranges.gmir", code=CODE)
    check(row, *FILES["ranges"][1:])
    assert row["summary"]["premises"] == {OTHER: 1}, row
    run("prove", "premise-one.mir", "--strict-ci", "--certificate", "premise-one.gmir")
    row = run("prove", "premise-wrong.mir", "--strict-ci", code=4)
    assert row["premises"] == {"status": SAME, "basis": "counterexample"}, row

    for row in functions("premise-pair", CODE, OTHER, "%x KnownBits:" + "1" + 31 * "?", "urange(%x, 1, 5)").values():
        assert row["status"] == "PROVED", row
        check(row, OTHER, [2, 3])
    # A claim without a proof shows the contradiction too.
    for row in functions("premise-unproved", CODE, OTHER, *CONTRADICTION, new=SUB).values():
        assert row["status"] == "UNKNOWN", row
        check(row, OTHER, [3, 5])
    for name, (text, _, _) in ROWS.items():
        Path(f"premise-row-{name}.mir").write_text(text)
    report = run("verify", *(f"premise-row-{name}.mir" for name in ROWS), "--strict-ci", "--output", "premise-rows", code=CODE)
    for row, (_, status, lines) in zip(report["results"], ROWS.values(), strict=True):
        assert (row["status"], row.get("replay")) == (status, "ACCEPTED" if status == "PROVED" else None), row
        check(row, OTHER, lines)
    run("prove", "premise-open.mir", "--strict-ci", "--certificate", "premise-open.gmir")
    for row in functions("premise-free", 0, None).values():
        check(row, None, None)

if __name__ == "__main__" and sys.argv[1] == "replay":
    for directory, premises in (("premise-files", COUNTS), ("premise-closed", {FREE: 2}), ("premise-pair", {OTHER: 2}),
                                ("premise-unproved", {OTHER: 2}), ("premise-rows", {OTHER: 3}), ("premise-free", None)):
        report = run("replay", "--strict", "--evidence", directory)
        assert (report["status"], report["summary"].get("premises")) == ("ACCEPTED", premises), report
    for name in ("ranges", "one", "open"):
        row = run("replay", "--strict", f"premise-{name}.gmir")
        check(row, *FILES[name][1:])
        assert row["replay"] == "ACCEPTED", row

    # A changed status, another set of facts, another value and a lost field have no acceptance.
    rejected("premise-pair/report.json", lambda text: text.replace(OTHER, SAME), "--evidence", "premise-pair")
    rejected("premise-pair/premises.lean", lambda text: text.replace("[0,1]", "[0]"), "--evidence", "premise-pair")
    ranges, one = "premise-ranges.gmir", "premise-one.gmir"
    rejected(ranges, lambda text: text.replace(f'"{OTHER}"', f'"{SAME}"'), ranges)
    # Lean refuses this claim: the other two facts agree.
    rejected(ranges, lambda text: text.replace('"core":[0,2]', '"core":[0,1]').replace("[0,2]", "[0,1]"), ranges)
    rejected(one, lambda text: text.replace('"values":["9"', '"values":["8"').replace("possible_of_values [9", "possible_of_values [8"), one)

    def lose(text):
        fields = json.loads(text)
        del fields["premises"]
        return text_of(fields)
    rejected(ranges, lose, ranges)

    # An undecided check has no proof, so replay makes the check again. The evidence cannot hide a contradiction.
    def hide(text):
        return text_of(json.loads(text) | {"premises": HIDDEN})
    rejected(ranges, hide, ranges)

    def forget(text):
        fields = json.loads(text)
        del fields["premises"]["core"], fields["premises"]["facts"]
        return text_of(fields)
    rejected("premise-open.gmir", forget, "premise-open.gmir")
    hidden = Path(shutil.copytree("premise-rows", "premise-hidden"))
    report = json.loads((hidden / "report.json").read_text())
    report["results"][0]["premises"] = HIDDEN
    report["summary"]["premises"] = {OTHER: 2, FREE: 1}
    (hidden / "report.json").write_text(text_of(report))
    request = json.loads((hidden / "request.json").read_text())
    request["reportHash"] = hashlib.sha256((hidden / "report.json").read_bytes()).hexdigest()
    (hidden / "request.json").write_text(text_of(request))
    error = run("replay", "--strict", "--evidence", hidden, code=2)
    assert "the facts contradict each other, but the evidence says undecided" in error, error
    lost = Path(shutil.copytree("premise-pair", "premise-lost"))
    (lost / "premises.lean").unlink()
    run("replay", "--strict", "--evidence", lost, code=2)
