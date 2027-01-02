"""Exercise two-compiler review and strict replay without analysis Python."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

ROOT = Path(__file__).resolve().parents[2]
LLVM = ROOT / ".build/llvm"
LLC = LLVM / "out/bin/llc"
BASE = Path("base-llc")
MUTANT = Path("mutant-llc")
SOURCE = Path("renamed.mir")
TRANSLATION = Path("offset.ll")
WRONG = Path("wrong-offset-llc")
AGAIN = Path("again.mir")


def run(*args, code=0, error=None):
    result = subprocess.run([".lake/build/bin/gmir", *args], capture_output=True, timeout=2400)
    if error:
        assert result.returncode and error in result.stderr, (args, result)
        return
    assert result.returncode == code, (args, result.returncode, result.stderr[-2000:])
    return json.loads(result.stdout)


def write(path, value):
    text = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    path.write_text(text + "\n")
    return hashlib.sha256(text.encode()).hexdigest()


def hide_test(source, output):
    """A copy of the evidence in which the first test has the name of an IR file. Its run becomes a skipped test, with the
    reason that the tool gives for such a `RUN` line in an IR file. All counts and digests agree with this."""
    shutil.copytree(source, output)
    request = json.loads((output / "request.json").read_text())
    report = json.loads((output / "report.json").read_text())
    test = request["tests"][0]
    (output / test["file"]).rename(output / "test-0.ll")
    test |= dict(file="test-0.ll", path="renamed.ll")
    request["skipped"].append(test | dict(run=request["inputs"].pop(0)["run"], reason="pass mismatch"))
    request["unsupportedTests"] += 1
    shutil.rmtree(output / "run-0")
    (output / "run-1").rename(output / "run-0")
    report["runs"] = [report["runs"][1] | dict(directory="run-0")]
    report["digests"].pop(0)
    report["counts"] = dict(REFUTED=1, UNSUPPORTED=1)
    report["summary"] |= dict(attempted=1, refuted=1, unsupported=1)
    report["review"] = request
    write(output / "request.json", request)
    write(output / "report.json", report)


def exchange_names(source, output):
    """A copy of the evidence in which the two tests have each other's name."""
    shutil.copytree(source, output)
    request = json.loads((output / "request.json").read_text())
    report = json.loads((output / "report.json").read_text())
    names = [test["path"] for test in request["tests"]]
    for entries in (request["tests"], request["inputs"]):
        for entry, name in zip(entries, reversed(names)):
            entry["path"] = name
    for run_row, entry in zip(report["runs"], request["inputs"]):
        run_row["test"] = entry
    report["review"] = request
    write(output / "request.json", request)
    write(output / "report.json", report)


def compilers(head):
    return ["--base-llc", BASE, "--head-llc", head]


def prove():
    # Compare the real AArch64 combiner against its input and a mutated output.
    path = LLVM / "src/llvm/test/CodeGen/AArch64/GlobalISel/combine-or-and-xor.mir"
    source = path.read_text().split("...", 1)[0].replace("or_and_xor_to_or", "renamed") + "...\n"
    SOURCE.write_text(source)
    BASE.write_text(f'''#!/bin/sh
exec "{LLC}" -x mir -mtriple=aarch64-unknown-unknown -run-pass=none -o - -
''')
    MUTANT.write_text(f'''#!/bin/sh
set -eu
"{LLC}" "$@" >review.out
sed '/ = G_OR /s/G_OR/G_XOR/' review.out
''')
    for tool in (BASE, MUTANT):
        tool.chmod(0o755)
    for head, name, code, status in [(LLC, "equiv", 0, "PROVED"), (MUTANT, "mutant", 4, "REFUTED")]:
        report = run("review", SOURCE, *compilers(head), "--output", name, "--strict-ci", code=code)
        assert report["format"] == "NativeReview/v1" and report["counts"] == {status: 1}
        row = report["runs"][0]["functions"]["renamed"]
        assert row["scope"] == "Function" and row["direction"] == "both"
        assert row["captureSource"] == "llvm-pipeline"
        assert row["forwardStatus"] == row["reverse"]["status"] == status
        if code:
            for direction in (row, row["reverse"]):
                counterexample(direction, [32] * 2, 1)
        else:
            assert row["basis"] == "two-function-theorems"
    AGAIN.write_text(source.replace("renamed", "again"))
    assert run("review", SOURCE, AGAIN, *compilers(MUTANT), "--output", "two", "--strict-ci", code=4)["counts"] == {"REFUTED": 2}
    AGAIN.unlink()
    SOURCE.write_text("# RUN: llc -unsupported-option %s\n" + source)
    report = run("review", SOURCE, ROOT / "tests/gmir/legalize-i8.ll",
                 "--base-llc", LLC, "--head-llc", ".build/mir/mir-llc", "--output", "mixed")
    assert report["counts"] == {"NO_GMIR_CHANGE": 5, "UNSUPPORTED": 1}, report["counts"]
    assert "unsupported RUN option -unsupported-option" == report["review"]["skipped"][0]["reason"]
    assert [r["stop"] for r in report["runs"]] == [
        "-run-pass=aarch64-prelegalizer-combiner", "-stop-before=legalizer",
        "-stop-before=reg-bank-select"]
    error = run("review", SOURCE, "--base-llc", "/bin/false", "--head-llc", LLC,
                "--strict-ci", "--output", "failure", code=1)
    assert error["counts"] == {"COMPILATION_FAILURE": 1, "UNSUPPORTED": 1}
    assert error["summary"]["verdict"] == "TOOL_ERROR"
    assert error["summary"]["errors"] == 1 and error["summary"]["discovered"] == 2
    SOURCE.unlink()

    TRANSLATION.write_text("""; RUN: llc -O0 -global-isel -stop-after=ir-translator -pass-remarks-missed='gisel*' %s -o -
target triple = "aarch64-unknown-linux-gnu"
define i32 @offset(i32 %x) {
  %r = add i32 %x, 13
  ret i32 %r
}
""")
    args = ["--base-llc", "/bin/false", "--head-llc", LLC]
    report = run("review", TRANSLATION, *args, "--output", "head-only", "--strict-ci", code=1)
    assert report["counts"] == {"COMPILATION_FAILURE": 1}
    assert report["validationCounts"] == {"PROVED": 1}
    assert report["summary"]["verdict"] == "TOOL_ERROR"
    row = report["runs"][0]
    assert row["status"] == "COMPILATION_FAILURE" and row["functions"] == {}
    assert row["test"]["new"]["completed"] == ["offset"]
    for direction in ("forward", "reverse"):
        assert row["validation"]["offset"][direction]["replay"] == "ACCEPTED"
    report = run("review", TRANSLATION, *args, "--output", "structural", "--diff-only")
    assert "validationCounts" not in report and not report["libraryChecks"]

    # Both compilers return the same wrong code. The endpoint diff cannot
    # discover this, but the check against the original IR must refute it.
    WRONG.write_text(f'''#!/bin/sh
set -eu
"{LLC}" "$@" >review.out
sed 's/G_CONSTANT i32 13/G_CONSTANT i32 14/' review.out
''')
    WRONG.chmod(0o755)
    args = ["--base-llc", WRONG, "--head-llc", WRONG]
    report = run("review", TRANSLATION, *args, "--output", "shared-error", "--strict-ci", code=4)
    assert report["counts"] == {"NO_GMIR_CHANGE": 1}
    assert report["validationCounts"] == {"REFUTED": 1}
    assert report["summary"]["verdict"] == "REFUTED" and report["summary"]["skipped"] == 1
    for direction in ("forward", "reverse"):
        row = report["runs"][0]["validation"]["offset"][direction]
        assert row["status"] == "REFUTED" and row["witness"] and row["replay"] == "ACCEPTED"
    TRANSLATION.unlink()


def replay():
    assert not Path(".build/mir/mir").exists()
    for name, args, audits in [("equiv", compilers(LLC), 1), ("mutant", compilers(MUTANT), 1),
                               ("failure", ["--base-llc", "/bin/false", "--head-llc", LLC], 0),
                               ("mixed", ["--base-llc", LLC, "--head-llc", ".build/mir/mir-llc"], 0)]:
        report = run("replay", "--strict", "--evidence", name, *args)
        assert report["status"] == "ACCEPTED" and report["libraryChecks"] == audits
    args = ["replay", "--strict", "--evidence", "shared-error",
            "--base-llc", WRONG, "--head-llc", WRONG]
    assert run(*args)["status"] == "ACCEPTED"
    args = ["replay", "--strict", "--evidence", "head-only",
            "--base-llc", "/bin/false", "--head-llc", LLC]
    assert run(*args)["status"] == "ACCEPTED"
    path = Path("head-only/run-0/right.mir")
    path.write_text(path.read_text().replace("G_CONSTANT i32 13", "G_CONSTANT i32 14"))
    run(*args, error=b"mismatched right.mir")
    # The kind of a saved test comes from its content, so another name does not hide its run.
    hide_test(Path("two"), Path("hidden"))
    run("replay", "--strict", "--evidence", "hidden", *compilers(MUTANT), error=b"review test digest mismatch")
    # A name alone is only a label. The digest in the same entry identifies the file.
    exchange_names(Path("two"), Path("exchanged"))
    output = run("replay", "--strict", "--evidence", "exchanged", *compilers(MUTANT))
    assert output["status"] == "ACCEPTED" and output["counts"] == {"REFUTED": 2}, output
    args = ["replay", "--strict", "--evidence", "equiv"]
    run(*args, error=b"supply both trusted compilers")
    run(*args, *compilers(MUTANT), error=b"review compiler digest mismatch")
    Path("equiv/test-0.mir").write_text("changed")
    run(*args, *compilers(LLC), error=b"review test digest mismatch")


if sys.argv[1] == "prove":
    prove()
else:
    replay()
