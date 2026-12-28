"""Exercise two-compiler review and strict replay without analysis Python."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
LLVM = ROOT / ".build/llvm"
LLC = LLVM / "out/bin/llc"
BASE = Path("base-llc")
MUTANT = Path("mutant-llc")
SOURCE = Path("renamed.mir")


def run(*args, code=0, error=None):
    result = subprocess.run([".lake/build/bin/gmir", *args], capture_output=True, timeout=2400)
    if error:
        assert result.returncode and error in result.stderr, (args, result)
        return
    assert result.returncode == code, (args, result.returncode, result.stderr[-2000:])
    return json.loads(result.stdout)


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
            assert row["witness"] == [[1, 1], [[1, 0]]]
            assert row["reverse"]["witness"] == [[1, 1], [[0, 1]]]
        else:
            assert row["basis"] == "two-function-theorems"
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


def replay():
    assert not Path(".build/mir/mir").exists()
    for name, args, audits in [("equiv", compilers(LLC), 1), ("mutant", compilers(MUTANT), 1),
                               ("failure", ["--base-llc", "/bin/false", "--head-llc", LLC], 0),
                               ("mixed", ["--base-llc", LLC, "--head-llc", ".build/mir/mir-llc"], 0)]:
        report = run("replay", "--strict", "--evidence", name, *args)
        assert report["status"] == "ACCEPTED" and report["libraryChecks"] == audits
    args = ["replay", "--strict", "--evidence", "equiv"]
    run(*args, error=b"supply both trusted compilers")
    run(*args, *compilers(MUTANT), error=b"review compiler digest mismatch")
    Path("equiv/test-0.mir").write_text("changed")
    run(*args, *compilers(LLC), error=b"review test digest mismatch")


if sys.argv[1] == "prove":
    prove()
else:
    replay()
