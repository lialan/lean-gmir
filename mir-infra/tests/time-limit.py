"""Check the verdict TIMEOUT: a time limit ended before the tool had a proof or a counterexample. Check also that the
slow step of a proof comes after the search for a counterexample.

Each hard claim is false only for the two prime factors of a number. The solver needs a time that is much larger than the small
limit here. A quick claim needs much less than that limit. So the answers do not depend on the speed of the machine."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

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
REASON = "time limit of a Lean process: increase it with --lean-seconds"
MISSING = "object file 'Core.olean' of module GMIR.Core does not exist"
ONE = ["%r:_(i32) = G_CONSTANT i32 1"]


def product(number, bits=32):
    """%q is false only if the product of two inputs is the number."""
    out = []
    for value, wide in ("xa", "yb"):
        if bits < 32:
            out.append(f"%t{value}:_(i{bits}) = G_TRUNC %{value}(i32)")
            value = "t" + value
        out.append(f"%{wide}:_(i64) = G_ZEXT %{value}(i{bits})")
    return [*out, "%m:_(i64) = G_MUL %a, %b", f"%c:_(i64) = G_CONSTANT i64 {number}",
            "%q:_(i1) = G_ICMP intpred(ne), %m(i64), %c", "%z:_(i32) = G_ZEXT %q(i1)"]


# The solver decides the first claim in the default limit. It cannot decide the second one in the small limit.
SHORT = [*product(807403 * 954209, 20), "%r:_(i32) = COPY %z(i32)"]
HARD = [*product(3307124837 * 3908420267), "%r:_(i32) = COPY %z(i32)"]
# Only the old side can be poison, so the reverse direction has a simple counterexample.
MIXED = [*HARD[:-1], "%k:_(i32) = G_CONSTANT i32 1", "%s:_(i32) = nuw G_ADD %x, %k", "%d:_(i32) = G_SUB %s, %x",
         "%r:_(i32) = G_MUL %z, %d"]
# The IR translator gives these operations. The test then exchanges the operands, so the claims of the two directions differ.
IR = """target triple = "aarch64-unknown-linux-gnu"
define i32 @right(i32 %x, i32 %y) {
  %r = add i32 %x, %y
  ret i32 %r
}
define i32 @wrong(i32 %x, i32 %y) {
  %r = sub i32 %x, %y
  ret i32 %r
}
"""
ADD, SUB, SWAPPED = [["%r:_(i32) = " + text] for text in ("G_ADD %x, %y", "G_SUB %x, %y", "G_ADD %y, %x")]

# The sum of the two words in the high halves can wrap. So a flag that only the new side has is wrong.
WIDE = ["%a:_(i64) = G_ZEXT %x(i32)", "%b:_(i64) = G_ZEXT %y(i32)", "%k:_(i64) = G_CONSTANT i64 32", "%s:_(i64) = G_SHL %a, %k",
        "%t:_(i64) = G_SHL %b, %k", "%u:_(i64) = G_ADD %s, %t", "%v:_(i64) = G_LSHR %u, %k", "%r:_(i32) = G_TRUNC %v(i64)"]
WRAPS = [line.replace("= G_ADD", "= nuw G_ADD") for line in WIDE]
# The slow last step of a proof, the line that defers it in the first attempt, and the mark that Lean prints if it can be necessary.
LONG, DEFER, MARK = "(within 400 rfl)", "local elab_rules : tactic | `(tactic| within 400 rfl) => do\n", "LONG_STEP"


def module(cases, side):
    names = "".join(f"  define void @{name}() #0 {{\n    unreachable\n  }}\n" for name in cases)
    return HEAD + names + TAIL + "".join(
        f"---\nname: {name}\ntracksRegLiveness: true\nbody: |\n  bb.0:\n    liveins: $vgpr0, $vgpr1\n    %x:_(i32) = COPY $vgpr0\n"
        "    %y:_(i32) = COPY $vgpr1\n" + "".join(f"    {line}\n" for line in case[side]) +
        "    $vgpr2 = COPY %r(i32)\n    S_ENDPGM 0, implicit $vgpr2\n...\n" for name, case in cases.items())


def rewrite(old, new):
    return "inputs %x:_(i32), %y:_(i32)\n" + "\n".join([*old, "ret %r", "=>", *new, "ret %r"]) + "\n"


def run(*args, code, env=None):
    result = subprocess.run([gm, *args], capture_output=True, text=True, env=env)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return json.loads(result.stdout) if result.stdout else result.stderr


def compare(directory, cases, code, *options, env=None):
    paths = []
    for side in range(2):
        path = Path(f"{directory}-{side}.mir")
        path.write_text(module(cases, side))
        paths.append(path)
    report = run("diff", *paths, *options, "--strict-ci", "--no-cache", "--output", directory, code=code, env=env)
    return report["runs"][0]["functions"], report["summary"]


def stopped(row):
    assert row["status"] == "TIMEOUT" and row["reason"] == REASON, row
    assert not {"witness", "claim", "certificate", "replay"} & row.keys(), row


def bridge(name, script):
    """An environment in which this script starts instead of the process that starts Lean."""
    directory = Path(name).resolve()
    directory.mkdir()
    program = directory / "python3"
    program.write_text(f"#!/bin/sh\n{script}\n")
    program.chmod(0o700)
    return dict(os.environ, PATH=f"{directory}:{os.environ['PATH']}")


def programs(name, lake=None, mode=0o700):
    """An environment that has Python and this `lake`, and no other program."""
    directory = Path(name).resolve()
    directory.mkdir()
    (directory / "python3").symlink_to(sys.executable)
    if lake:
        (directory / "lake").write_text(f"#!/bin/sh\n{lake}\n")
        (directory / "lake").chmod(mode)
    return dict(os.environ, PATH=str(directory))


def toolchain(name, solver=None, mode=0o700, checker=None):
    """An environment with the Lean toolchain of the project, but with this script as the solver, or with no solver.

    If there is a script for `leanchecker`, the solver of the project stays."""
    root = Path(__file__).resolve().parents[2]
    prefix = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=root, text=True).strip())
    copy = Path(name).resolve()
    (copy / "bin").mkdir(parents=True)
    for path in [*prefix.iterdir(), *(prefix / "bin").iterdir()]:
        target = copy / path.relative_to(prefix)
        # Each of these two looks for the other files next to its own file.
        if path.name in ("lean", "lake") and path.parent.name == "bin":
            shutil.copy(path, target)
        elif path.name == "leanchecker" and checker:
            target.write_text(f"#!/bin/sh\n{checker}\n")
            target.chmod(0o700)
        elif path.name not in ("bin", "cadical") or checker and path.name == "cadical":
            target.symlink_to(path)
    if solver:
        (copy / "bin/cadical").write_text(f"#!/bin/sh\n{solver}\n")
        (copy / "bin/cadical").chmod(mode)
    return dict(os.environ, PATH=f"{copy}/bin:{os.environ['PATH']}")


def repeated(name, answer):
    """The bridge for a run whose first replay gets this answer. With --no-cache, a replay sends a claim that Lean checked before."""
    env = bridge(name, f"""directory=$(dirname "$0")
case "$*" in *" kernel "*)
  cat >"$directory/claim"
  key=$directory/$(sha256sum <"$directory/claim" | cut -c 1-64)
  if [ -e "$key" ] && ! [ -e "$directory/done" ]; then : >"$directory/done"; {answer}; fi
  : >"$key"
  exec {sys.executable} "$@" <"$directory/claim" ;;
esac
exec {sys.executable} "$@\"""")
    # Inject the failure into the first input. Concurrent workers can replay
    # in either order and would also overwrite the shared claim file.
    return dict(env, GMIR_JOBS="1")


def observed(name, answer=""):
    """The bridge for a run that saves each claim in the directory. This answer replaces the check of a first attempt."""
    return bridge(name, f"""directory=$(dirname "$0")
case "$*" in *" kernel "*)
  number=$(ls "$directory" | grep -c lean)
  claim=$directory/$number.lean
  cat >"$claim"
  if grep -q '^local elab_rules' "$claim"; then :; {answer or ':'}; fi
  exec {sys.executable} "$@" <"$claim" ;;
esac
exec {sys.executable} "$@\"""")


def attempts(name):
    """The kind of each saved claim, in the order of the run."""
    texts = [path.read_text() for path in sorted(Path(name).glob("*.lean"), key=lambda path: int(path.stem))]
    return ["first" if DEFER in text else "complete" if LONG in text else "search" for text in texts]


def translated(row, status, replay):
    """A row of `gmir validate`. A replay that did not finish accepts no direction."""
    assert (row["status"], row.get("replay")) == (status, replay), row
    for side in ("forward", "reverse"):
        assert row[side]["status"] == status and row[side].get("replay") == ("ACCEPTED" if replay == "ACCEPTED" else None), row
    assert ("replayReason" in row) == (replay != "ACCEPTED"), row


def rejected(directory, change, message):
    """A changed report has no acceptance."""
    path = Path(directory) / "report.json"
    saved = path.read_text()
    changed = change(saved)
    assert changed != saved
    path.write_text(changed)
    error = run("replay", "--strict", "--evidence", directory, code=2)
    path.write_text(saved)
    assert message in error, error


def library_store():
    """The product remembers a library check that succeeded. A stand-in for `leanchecker` counts the real checks."""
    calls, cache = Path("checker-calls").resolve(), Path("checker-cache").resolve()
    store = cache / "lean-gmir/library-checks"
    count = f'echo call >>"{calls}"'
    env = dict(toolchain("counted", checker=count), XDG_CACHE_HOME=str(cache), GMIR_LIBRARY_STORE="1")
    Path("stored.mir").write_text(rewrite(ADD, SWAPPED))

    def check(*args, real, env=env):
        """Run a command. The number of checks in its output is the number of calls."""
        before = len(calls.read_text().splitlines()) if calls.exists() else 0
        report = run(*args, code=0, env=env)
        after = len(calls.read_text().splitlines()) if calls.exists() else 0
        assert report["libraryChecks"] == after - before == real, (args, before, after, report)
        return report.get("storedChecks")

    verify = ["verify", "stored.mir", "--output"]
    replay = ["replay", "--strict", "--evidence"]
    assert check(*verify, "checked-first", real=1) is None
    entries = {path.name: path.read_text() for path in store.iterdir() if path.name != "lock"}
    assert len(entries) == 2 and store.stat().st_mode & 0o7777 == 0o700, entries
    stored = check(*verify, "checked-again", real=0)
    assert stored.keys() == {"library", "trust"} and set(stored.values()) == entries.keys(), (stored, entries)
    assert json.loads(Path("checked-again/report.json").read_text())["storedChecks"] == stored
    # A replay has its own answer. The evidence keeps the answer of the first run.
    for directory in ("checked-first", "checked-again"):
        assert check(*replay, directory, real=0) == stored
    for jobs in ("1", "4"):
        assert check(*replay, "checked-again", "--check-library", real=1, env=dict(env, GMIR_JOBS=jobs)) is None
    # Without the store, each command makes the check.
    assert check(*replay, "checked-first", "--no-cache", real=1) is None
    assert check(*replay, "checked-first", real=1, env=dict(env, GMIR_LIBRARY_STORE="0")) is None
    # An entry with the text of the other check is no success. The next success repairs it.
    library, trust = store / stored["library"], store / stored["trust"]
    library.write_text(entries[trust.name])
    assert check(*replay, "checked-first", real=1) == {"trust": trust.name}
    assert library.read_text() == entries[library.name]
    # Other users must not be able to write in the store.
    store.chmod(0o770)
    assert check(*replay, "checked-first", real=1) is None
    # The setgid bit of a parent directory gives nobody a permission.
    store.chmod(0o2700)
    assert check(*replay, "checked-first", real=0) == stored
    store.chmod(0o700)
    # The evidence must not contain the store.
    inside = dict(env, XDG_CACHE_HOME=str(Path("checked-inside/cache").resolve()))
    assert check(*verify, "checked-inside", real=1, env=inside) is None and not Path("checked-inside/cache").exists()
    # The output of export-lean is a Lean file, so standard error names the stored successes.
    lean = subprocess.run([gm, "export-lean", "stored.mir"], capture_output=True, text=True, env=env, check=True)
    assert all(key in lean.stderr and key not in lean.stdout for key in stored.values()), lean.stderr
    # Another module below the library is another content, also if no module imports it.
    extra = Path("extra-modules").resolve()
    extra.mkdir()
    module = extra / "Unused.olean"
    more = dict(env, LEAN_PATH=str(extra))
    module.write_bytes(b"")
    assert check(*replay, "checked-first", real=1, env=more) is None
    # A short final read must include its last byte and ignore the rest of the buffer.
    prefix = bytes(128 * 1024)
    module.write_bytes(prefix + b"a")
    assert check(*replay, "checked-first", real=1, env=more) is None
    module.write_bytes(prefix + b"b")
    assert check(*replay, "checked-first", real=1, env=more) is None
    module.write_bytes(prefix + b"a")
    assert check(*replay, "checked-first", real=0, env=more)
    # Even a link with an unrelated extension disables the store for this search directory.
    link = extra / "alias"
    link.symlink_to(module)
    assert check(*replay, "checked-first", real=1, env=more) is None
    link.unlink()
    assert check(*replay, "checked-first", real=0, env=more)
    # Another program is another content. A failure is not stored, and it uses no success of the first program.
    names = {path.name for path in store.iterdir()}
    failed = dict(env, PATH=toolchain("failed-checker", checker=f"{count}\nexit 1")["PATH"])
    for jobs in ("1", "4"):
        before = len(calls.read_text().splitlines())
        error = run(*replay, "checked-first", code=2, env=dict(failed, GMIR_JOBS=jobs))
        assert "library check failed" in error and len(calls.read_text().splitlines()) == before + 1, error
    assert {path.name for path in store.iterdir()} == names
    # The entry of the report has a fixed form.
    path = Path("checked-again/report.json")
    text, index = path.read_text(), Path("checked-again/request.json")
    request = index.read_text()
    changed = text.replace(stored["library"], "none")
    path.write_text(changed)
    index.write_text(request.replace(hashlib.sha256(text.encode()).hexdigest(), hashlib.sha256(changed.encode()).hexdigest()))
    error = run(*replay, "checked-again", code=2, env=env)
    assert "invalid stored library check" in error, error
    path.write_text(text)
    index.write_text(request)


if __name__ == "__main__" and sys.argv[1] == "prove":
    # A `leanchecker` in the build directory is not the program of the toolchain, so the product does not use its store.
    installed, aside = Path(".lake/build/bin/leanchecker"), Path("installed-leanchecker")
    if installed.exists():
        installed.rename(aside)
    try:
        library_store()
    finally:
        if aside.exists():
            aside.rename(installed)
    # The same claim with a small limit and with the default limit.
    rows, summary = compare("stopped", {"short": (SHORT, ONE)}, 9, "--forward", "--lean-seconds", "1")
    stopped(rows["short"])
    assert (summary["verdict"], summary["timeout"], summary["unknown"], summary["proven"]) == ("TIMEOUT", 1, 0, 0), summary
    rows, summary = compare("decided", {"short": (SHORT, ONE)}, 4, "--forward", "--witness-queries", "0")
    counterexample(rows["short"], [32, 32], 1)
    assert "timeout" not in summary, summary

    # A counterexample of one direction decides the function.
    rows, summary = compare("mixed", {"both": (MIXED, ONE), "right": (ADD, SWAPPED)}, 4, "--lean-seconds", "10")
    row = rows["both"]
    assert (row["status"], row["forwardStatus"], row["reverse"]["status"]) == ("REFUTED", "TIMEOUT", "REFUTED"), row
    assert row["reason"] == REASON and rows["right"]["status"] == "PROVED", rows
    assert (summary["refuted"], summary["proven"]) == (1, 1), summary

    # The slow last step of a proof runs only if there is no counterexample. So a wrong wide sum does not wait for it.
    rows, summary = compare("wide", {"wide": (WIDE, WRAPS)}, 4, "--forward", env=observed("wide-claims"))
    counterexample(rows["wide"], [32, 32], 1)
    kinds = attempts("wide-claims")
    assert kinds[0] == "first" and "search" in kinds and "complete" not in kinds, kinds
    # The lines that change the last step come after this beginning of a claim.
    assert Path("wide-claims/0.lean").read_text().startswith("import GMIR\nimport GMIR.Simulation\nopen GMIR"), kinds
    # If the first attempt stops at that step and the search finds nothing, the complete proof still gives the verdict.
    refusal = f"echo 'Claim.lean:9:0: error: unsolved goals'; echo {MARK}; exit 1"
    rows, summary = compare("late", {"right": (ADD, SWAPPED)}, 0, "--forward", env=observed("late-claims", refusal))
    # The complete proof comes before the claim that assumes the entry contract.
    assert rows["right"]["status"] == "PROVED" and "entryPolicy" not in rows["right"], rows
    assert attempts("late-claims") == ["first", "search", "complete"], attempts("late-claims")
    assert DEFER not in Path("late/claim-0.lean").read_text()
    # A rewrite file has the same order.
    Path("late.mir").write_text(rewrite(ADD, SWAPPED))
    row = run("prove", "late.mir", "--certificate", "late.gmir", code=0, env=observed("late-rewrite", refusal))
    assert (row["status"], row["replay"]) == ("PROVED", "ACCEPTED"), row
    kinds = attempts("late-rewrite")
    assert kinds[0] == "first" and "search" in kinds and kinds[-1] == "complete", kinds

    # A first attempt that does not end also gets a complete proof.
    rows, summary = compare("ended", {"right": (ADD, SWAPPED)}, 0, "--forward", env=observed("ended-claims", "exit 124"))
    assert rows["right"]["status"] == "PROVED" and "complete" in attempts("ended-claims"), rows
    # Without the mark, the complete proof has the same answer as the first attempt. So it does not run.
    row = run("prove", "late.mir", "--strict-ci", code=5, env=observed("same-claims", refusal.replace(MARK, "")))
    kinds = attempts("same-claims")
    assert row["status"] == "UNKNOWN" and kinds[:2] == ["first", "search"] and "complete" not in kinds, (kinds, row)

    # Rewrite files. The verdict of the report has a fixed order.
    files = {"hard": (HARD, ONE), "wrong": (ADD, SUB), "right": (ADD, SWAPPED), "mixed": (MIXED, ONE)}
    for name, case in files.items():
        Path(f"limit-{name}.mir").write_text(rewrite(*case))
    for directory, names, code, verdict in (("files", ("hard", "wrong", "right"), 4, "REFUTED"), ("partial", ("hard", "right"), 6, "PARTIAL")):
        report = run("verify", *(f"limit-{name}.mir" for name in names), "--lean-seconds", "10", "--strict-ci", "--output", directory, code=code)
        stopped(report["results"][0])
        assert [row["status"] for row in report["results"][1:]] == [{"wrong": "REFUTED", "right": "PROVED"}[name] for name in names[1:]], report
        assert (report["summary"]["verdict"], report["summary"]["timeout"]) == (verdict, 1), report["summary"]
    # Without --strict-ci the exit code does not show the verdict.
    stopped(run("prove", "limit-hard.mir", "--lean-seconds", "1", code=0))
    stopped(run("prove", "limit-hard.mir", "--lean-seconds", "1", "--strict-ci", code=9))
    # The facts of an open claim also get a check.
    Path("limit-facts.mir").write_text(rewrite(HARD, ONE).replace("\n", "\npre urange(%x, 1, 4294967290)\n", 1))
    row = run("prove", "limit-facts.mir", "--lean-seconds", "1", code=0)
    stopped(row)
    assert row["premises"]["status"] == "satisfiable" and row["summary"]["premises"] == {"satisfiable": 1}, row
    # The certificate of the refuted direction names the limit of the other direction.
    row = run("prove", "limit-mixed.mir", "--equiv", "--lean-seconds", "10", "--strict-ci", "--certificate", "mixed.gmir", code=4)
    stopped(row["forward"])
    assert row["status"] == row["reverse"]["status"] == "REFUTED" and row["replay"] == "ACCEPTED", row
    assert json.loads(Path("mixed.gmir").read_text())["open"] == {"forward": REASON}
    # The replay of a new certificate uses the answer of Lean for the same text. It starts Lean again only with --no-cache.
    for name, file, options, again in (("once-right", "right", [], 0), ("once-wrong", "wrong", [], 0), ("once-both", "right", ["--equiv"], 0),
                                       ("twice-right", "right", ["--no-cache"], 1), ("twice-both", "right", ["--no-cache", "--equiv"], 2)):
        row = run("prove", f"limit-{file}.mir", *options, "--certificate", name + ".gmir", code=0, env=observed(name))
        assert (row["status"], row["replay"]) == ("REFUTED" if file == "wrong" else "PROVED", "ACCEPTED"), row
        texts = [path.read_text() for path in Path(name).glob("*.lean")]
        certificate = json.loads(Path(name + ".gmir").read_text())
        claims = [certificate[side]["claim"] for side in ("forward", "reverse")] if "--equiv" in options else [certificate["claim"]]
        assert len(texts) - len(set(texts)) == again and set(claims) <= set(texts), (name, len(texts), len(set(texts)))
    # A command replays its certificates. If a replay does not finish, each file keeps its verdict and the exit code is not zero.
    # A counterexample keeps its exit code.
    wrong, right = "limit-wrong.mir", "limit-right.mir"
    for name, options, code in (("later-refuted", ["--strict-ci"], 4), ("later-default", [], 9)):
        row = run("prove", wrong, "--no-cache", *options, code=code, env=repeated(name, "exit 124"))
        assert (row["status"], row["replay"], row["summary"]["replay"]) == ("REFUTED", "NOT_FINISHED", {"NOT_FINISHED": 1}), row
        assert "witness" in row and row["replayReason"].startswith("time limit of 90 seconds of a Lean process: "), row
    for name, options in (("later", []), ("later-equiv", ["--equiv", "--explain"])):
        report = run("verify", right, wrong, "--no-cache", *options, "--output", name + "-files", code=9, env=repeated(name, "exit 124"))
        first, second = report["results"]
        assert (first["status"], first["replay"], second["status"], second["replay"]) == ("PROVED", "NOT_FINISHED", "REFUTED", "ACCEPTED"), report
        assert (report["summary"]["verdict"], report["summary"]["replay"]) == ("REFUTED", {"NOT_FINISHED": 1}), report["summary"]
    # A rejection has priority over each other exit code.
    report = run("verify", right, wrong, "--no-cache", "--strict-ci", code=2, env=repeated("refused", "echo 'Claim.lean:9:0: error: unsolved goals'; exit 1"))
    first, second = report["results"]
    assert (first["status"], first["replay"], first["replayReason"]) == ("PROVED", "REJECTED", "rewrite claim rejected"), report
    assert (second["status"], second["replay"]) == ("REFUTED", "ACCEPTED"), report
    # The translation check also replays its certificates. Each function keeps its verdict.
    Path("translated.ll").write_text(IR)
    subprocess.run([os.environ["GMIR_LLC"], "-O0", "-global-isel", "-stop-after=ir-translator", "translated.ll", "-o", "translated.mir"], check=True)
    text = Path("translated.mir").read_text()
    for name in ("ADD", "SUB"):
        assert text.count(f"G_{name} %0, %1") == 1, text
        text = text.replace(f"G_{name} %0, %1", f"G_{name} %1, %0")
    Path("translated.mir").write_text(text)
    for name, options, answer, code, state in (
            ("later-ir", [], "exit 124", 9, "NOT_FINISHED"), ("later-ir-strict", ["--strict-ci"], "exit 124", 4, "NOT_FINISHED"),
            ("refused-ir", ["--strict-ci"], "echo 'Claim.lean:9:0: error: unsolved goals'; exit 1", 2, "REJECTED")):
        report = run("validate", "translated.ll", "translated.mir", "--no-cache", *options, "--output", name + "-files", code=code, env=repeated(name, answer))
        translated(report["functions"]["right"], "PROVED", state)
        translated(report["functions"]["wrong"], "REFUTED", "ACCEPTED")
        assert (report["counts"], report["summary"]["replay"]) == ({"PROVED": 1, "REFUTED": 1}, {state: 1}), report
    # `gmir review` makes the same check for the output of the head compiler. Both compilers here exchange the operands.
    exchange = Path("exchange").resolve()
    exchange.write_text(f"""#!/bin/sh
set -eu
"{os.environ['GMIR_LLC']}" "$@" >exchange.out
sed 's/G_ADD %0, %1/G_ADD %1, %0/' exchange.out
""")
    exchange.chmod(0o700)
    Path("review.ll").write_text("; RUN: llc -O0 -global-isel -stop-after=ir-translator %s -o -\n" + IR.split("define i32 @wrong")[0])
    report = run("review", "review.ll", "--base-llc", exchange, "--head-llc", exchange, "--no-cache", "--output", "later-review-files", code=9,
                 env=repeated("later-review", "exit 124"))
    translated(report["runs"][0]["validation"]["right"], "PROVED", "NOT_FINISHED")
    assert (report["validationCounts"], report["summary"]["replay"]) == ({"PROVED": 1}, {"NOT_FINISHED": 1}), report
    # A library that Lean cannot load is an error of the installation. It gives no verdict for a new claim.
    lost = bridge("no-library", f"""case "$*" in *" kernel "*) echo "Claim.lean:1:0: error: {MISSING}"; exit 1 ;; esac
exec {sys.executable} "$@\"""")
    for command in (["prove", right], ["verify", right, wrong], ["diff", "stopped-0.mir", "stopped-1.mir", "--output", "no-verdict"]):
        error = run(*command, code=2, env=lost)
        assert "[LEAN_LIBRARY]" in error and "Lean cannot load the library" in error and MISSING in error, error
    # The same is true if Lean does not start. Without a toolchain, `lake` gives the status of a rejected claim.
    for name, env, cause in (
            ("missing", programs("no-lake"), "lake: No such file or directory"),
            ("mode", programs("fixed-lake", "exit 0", 0o600), "lake: Permission denied"),
            ("toolchain", programs("no-toolchain", 'echo "error: no such release" >&2; exit 1'),
             "exit status 1 of lake env lean --version, and standard error has the cause"),
            ("shell", programs("no-lean", "exit 127"), "lake: exit status 127")):
        for k, command in enumerate((["prove", right], ["verify", right, wrong], ["diff", "stopped-0.mir", "stopped-1.mir"])):
            output = [] if k < 2 else ["--output", f"no-start-{name}"]
            error = run(*command, *output, code=2, env=env)
            assert "[LEAN_START]" in error and "Lean did not start: " + cause in error, error
    # The same is true if the solver does not start, also for a claim that needs no solver.
    for name, env, cause in (("no-solver", toolchain("no-solver"), "No such file or directory"),
                             ("fixed-solver", toolchain("fixed-solver", "exit 0", 0o600), "Permission denied")):
        for k, command in enumerate((["prove", right], ["verify", right, wrong], ["diff", "stopped-0.mir", "stopped-1.mir"])):
            output = [] if k < 2 else ["--output", f"no-start-{name}"]
            error = run(*command, *output, code=2, env=env)
            assert "[SOLVER_START]" in error and f"solver cadical did not start: {Path(name).resolve()}/bin/cadical: {cause}" in error, error
    # A solver that starts and then fails, or that a signal ends, gives no answer for the claim.
    for name, end in (("failed-solver", "exit 3"), ("killed-solver", "kill -9 $$")):
        env = toolchain(name, f'[ "$1" = --version ] && exit 0\n{end}')
        row = run("prove", wrong, code=0, env=env)
        assert (row["status"], row["reason"]) == ("UNKNOWN", "neither proof nor counterexample checked"), row
    # Lean has no proof that these facts contradict each other, so a replay makes the query again.
    Path("undecided.mir").write_text(rewrite(ADD, SWAPPED).replace("\n", "\npre powerof2(%x)\npre urange(%x, 5, 7)\n", 1))
    for name, file, status in (("undecided", "undecided.mir", "PROVED"), ("refuted", wrong, "REFUTED")):
        row = run("prove", file, "--certificate", f"{name}.gmir", code=0)
        assert (row["status"], row.get("premises", {}).get("status")) == (status, "undecided" if name == "undecided" else None), row

if __name__ == "__main__" and sys.argv[1] == "replay":
    # Replay makes no search. It accepts the evidence, and the verdict stays TIMEOUT.
    for directory, verdict in (("stopped", "TIMEOUT"), ("decided", "REFUTED"), ("wide", "REFUTED"), ("late", "PROVED"), ("mixed", "REFUTED"), ("files", "REFUTED"), ("partial", "PARTIAL")):
        report = run("replay", "--strict", "--evidence", directory, code=0)
        assert (report["status"], report["summary"]["verdict"]) == ("ACCEPTED", verdict), report
    # The state of a replay belongs to the run that made the evidence. This replay checks each certificate.
    for name in ("later", "later-equiv", "later-ir", "later-ir-strict"):
        report = run("replay", "--strict", "--evidence", name + "-files", code=0)
        assert (report["status"], report["summary"]["replay"]) == ("ACCEPTED", {"NOT_FINISHED": 1}), report
    # `gmir replay` gives each claim to Lean, also if the command that made the certificate did not.
    for name, number in (("once-right", 1), ("once-wrong", 1), ("once-both", 2)):
        row = run("replay", "--strict", name + ".gmir", code=0, env=observed(name + "-replay"))
        assert row["replay"] == "ACCEPTED" and len(list(Path(name + "-replay").glob("*.lean"))) == number, row
    # Replay of a review needs the same compilers.
    report = run("replay", "--strict", "--evidence", "later-review-files", "--base-llc", Path("exchange").resolve(),
                 "--head-llc", Path("exchange").resolve(), code=0)
    assert (report["status"], report["summary"]["replay"]) == ("ACCEPTED", {"NOT_FINISHED": 1}), report
    error = run("replay", "--strict", "--evidence", "refused-ir-files", code=2)
    assert "the run that made this evidence rejected a certificate" in error, error
    # The report has the state, so the evidence cannot lose its file.
    lost = Path(shutil.copytree("later-ir-files", "lost-state"))
    state, = lost.glob("*.replay.json")
    state.unlink()
    error = run("replay", "--strict", "--evidence", lost, code=2)
    assert "mismatched report.json" in error, error
    for status, message in (("PROVED", "missing recorded claim"), ("UNKNOWN", "invalid unresolved proof diagnostic")):
        rejected("stopped", lambda text: text.replace('"status":"TIMEOUT"', f'"status":"{status}"'), message)
        rejected("files", lambda text: text.replace('"status":"TIMEOUT"', f'"status":"{status}"'), "rewrite report digest mismatch")
    rejected("stopped", lambda text: text.replace(REASON, "kernel did not discharge the complete claim"), "invalid unresolved proof diagnostic")
    # One replay checks the claim that Lean accepted, with or without the slow step.
    row = run("replay", "--strict", "late.gmir", code=0)
    assert (row["status"], row["replay"]) == ("PROVED", "ACCEPTED"), row
    row = run("replay", "--strict", "mixed.gmir", code=0)
    assert (row["status"], row["forward"]["status"], row["replay"]) == ("REFUTED", "TIMEOUT", "ACCEPTED"), row
    Path("changed.gmir").write_text(Path("mixed.gmir").read_text().replace(REASON, "no proof"))
    run("replay", "--strict", "changed.gmir", code=2)
    # A claim that disappears does not become a time limit.
    lost = Path(shutil.copytree("decided", "lost"))
    (lost / "claim-0.lean").unlink()
    run("replay", "--strict", "--evidence", lost, code=2)
    # A replay needs the solver only for facts without an answer.
    env = toolchain("replay-solver")
    error = run("replay", "--strict", "undecided.gmir", code=9, env=env)
    assert "[REPLAY_INCOMPLETE]" in error and f"solver cadical did not start: {Path('replay-solver').resolve()}/bin/cadical: " in error, error
    run("replay", "--strict", "refuted.gmir", code=0, env=env)
    # Evidence of an earlier version can say that the solver was missing. This is no answer for the claim.
    old = Path(shutil.copytree("stopped", "old-solver")) / "report.json"
    text = old.read_text()
    assert REASON in text
    old.write_text(text.replace(REASON, "solver cadical not found at /missing/cadical"))
    error = run("replay", "--strict", "--evidence", old.parent, code=9)
    assert "[REPLAY_INCOMPLETE]" in error and "did not find the solver cadical" in error, error
    # Only an answer of Lean rejects the evidence. A process that stops, or a library that another process builds, does not.
    for name, script, cause in (
            ("limit", "exit 124", "time limit of 7 seconds of a Lean process: increase it with --lean-seconds"),
            ("build", f'echo "Claim.lean:1:0: error: {MISSING}"; exit 1', MISSING),
            ("crash", "exit 139", "Lean stopped with exit status 139"),
            ("start", 'echo "lean-gmir: cannot start lake: no such file"; exit 125', "Lean did not start: lake: no such file"),
            ("malformed", 'echo "unexpected response"; exit 0', None),
            ("refusal", 'echo "Claim.lean:9:0: error: unsolved goals"; exit 1', None)):
        env = bridge(name, script)
        for evidence in (["--evidence", "decided"], ["--evidence", "files"], ["mixed.gmir"]):
            error = run("replay", "--strict", *evidence, "--lean-seconds", "7", code=9 if cause else 2, env=env)
            assert ("[REPLAY_INCOMPLETE]" in error, "claim rejected" in error) == (bool(cause), not cause), error
            assert not cause or "replay did not finish: " in error and cause in error, error
        error = json.loads(run("replay", "mixed.gmir", "--lean-seconds", "7", code=9 if cause else 1, env=env))
        assert error["diagnostic"] == ("REPLAY_INCOMPLETE" if cause else "REPLAY_REJECTED"), error
