"""An error of the tool in one function gives the status TOOL_ERROR for this function. The other functions keep their rows.

A program with the name python3 is first on PATH. It starts the real bridge, but it stops a process for the claims of some functions.
Each of these functions has its own constant, and the program looks for this number in the claim. It does not read the claim in
another way."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests"))
import legal_pairs

gm = ".lake/build/bin/gmir"
honest, failed, stopped = Path("tool-error-honest"), Path("tool-error-failed"), Path("tool-error-stopped")
OLD, NEW = Path("tool-error-old.mir"), Path("tool-error-new.mir")
FORWARD, BACKWARD = "new_refines_old", "old_refines_new"

# name -> (constant, operation of the new side, the process that stops, the number of accepted claims before it stops)
BROKEN = {"bridge": (0x12341, "G_ADD", "bridge", 0), "worker": (0x12342, "G_ADD", "worker", 0), "lean": (0x12343, "G_ADD", "lean", 0),
          "later": (0x12344, "G_ADD", "bridge", 1), "later_wrong": (0x12345, "G_SUB", "worker", 1)}
NORMAL = {"first": (0x22341, "G_ADD"), "wrong": (0x22342, "G_SUB"), "last": (0x22343, "G_ADD")}
# The normal functions are before, between and after the others.
ORDER = ["first", "bridge", "worker", "wrong", "lean", "later", "later_wrong", "last"]

BRIDGE = r'''#!%s -IS
import json, os, signal, subprocess, sys
root, table = os.environ["TOOL_ERROR_ROOT"], json.loads(os.environ["TOOL_ERROR_TABLE"])
command, data, library = [sys.executable, *sys.argv[1:]], None, table.pop("library", False)
if library and "library" in sys.argv[1:]:
    sys.exit(1)
if "kernel" in sys.argv[1:]:
    data = sys.stdin.buffer.read()
    for name, (constant, _, process, count) in table.items():
        if b"%%08x" %% constant not in data:
            continue
        seen = os.path.join(root, name)
        accepted = os.path.getsize(seen) if os.path.exists(seen) else 0
        if accepted >= count:
            if process == "lean":
                # The real bridge starts this lake.
                os.environ["PATH"] = os.path.join(root, "lake") + ":" + os.environ["PATH"]
                break
            victim = os.getpid() if process == "bridge" else os.getppid()
            if process == "worker" and sys.platform == "linux":
                # There, the parent only watches this command. The worker is its parent.
                victim = int(open(f"/proc/{victim}/stat").read().rsplit(")", 1)[1].split()[1])
            os.kill(victim, signal.SIGKILL)
            sys.exit(1)
        result = subprocess.run(command, input=data, stdout=subprocess.PIPE)
        if result.returncode == 0 and b"KERNEL_CHECKED" in result.stdout:
            open(seen, "ab").write(b"1")
        sys.stdout.buffer.write(result.stdout)
        sys.exit(result.returncode)
sys.exit(subprocess.run(command, input=data).returncode)
'''


def left(mark):
    """The processes of the run `mark` that did not end."""
    found = []
    for path in Path("/proc").glob("[0-9]*"):
        try:
            if f"TOOL_ERROR_ROOT={mark}".encode() in (path / "environ").read_bytes().split(b"\0"):
                found.append((path / "cmdline").read_bytes())
        except OSError:
            pass
    return found


def run(code, *args, jobs=4, table=None, switch=None):
    env = dict(os.environ, GMIR_JOBS=str(jobs))
    if switch:
        env["GMIR_TEST_BIND_ERROR"] = switch
    root = Path(f"tool-error-bin-{jobs}-{len(table or {})}").resolve()
    if table is not None:
        (root / "lake").mkdir(parents=True)
        for path, text in ((root / "python3", BRIDGE % sys.executable), (root / "lake/lake", "#!/bin/sh\nkill -9 $$\n")):
            path.write_text(text)
            path.chmod(0o700)
        env |= dict(PATH=f"{root}:{env['PATH']}", TOOL_ERROR_ROOT=str(root), TOOL_ERROR_TABLE=json.dumps(table))
    result = subprocess.run([gm, *map(str, args)], env=env, capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[-3000:], result.stderr[-3000:])
    # A bridge whose worker stopped can need a moment to end.
    limit = time.monotonic() + 30
    while left(root) and time.monotonic() < limit:
        time.sleep(0.1)
    assert not left(root), left(root)
    return result


def files(rows, directory):
    """The evidence files of the functions in `rows`, and the files of all functions."""
    def of(index):
        return {p.name for p in directory.iterdir() if p.name.split(".")[0].split("-")[1:2] == [str(index)]}
    return {name: of(row["index"]) for name, row in rows.items()}


def check_failed(report, directory, reference):
    assert report["summary"]["verdict"] == "TOOL_ERROR" and report["summary"]["errors"] == 4, report["summary"]
    assert report["counts"] == {"PROVED": 2, "REFUTED": 1, "UNKNOWN": 1, "TOOL_ERROR": 4}, report["counts"]
    rows, want = report["runs"][0]["functions"], reference["runs"][0]["functions"]
    for name in NORMAL:
        assert rows[name] == want[name], name
        for path in files(want, honest)[name]:
            assert (directory / path).read_bytes() == (honest / path).read_bytes(), path
    # Lean gave no answer, but the tool did not fail. The reason names the signal: 128 + 9.
    assert (rows["lean"]["status"], rows["lean"]["reason"]) == ("UNKNOWN", "Lean stopped with exit status 137"), rows["lean"]
    assert not rows["lean"].get("witness"), rows["lean"]
    begin = {name: f"error of the tool in the direction {way}: " for name, way in
             dict(bridge=FORWARD, worker=FORWARD, later=BACKWARD, later_wrong=BACKWARD).items()}
    end = dict(later=f"; the direction {FORWARD} ended with PROVED", later_wrong=f"; the direction {FORWARD} ended with REFUTED")
    for name, text in begin.items():
        row = rows[name]
        assert set(row) == {"status", "reason", "comparison", "index"} and row["status"] == "TOOL_ERROR", row
        assert row["reason"].startswith(text) and row["reason"].endswith(end.get(name, "")), row
        assert ("ended with" in row["reason"]) == (name in end), row
        assert ("the worker process of the function stopped with signal 9" in row["reason"]) == (BROKEN[name][2] == "worker"), row
        # No binding, claim or other file of this function stays.
        assert not files(rows, directory)[name], files(rows, directory)[name]


def check_binding(name, jobs, reference):
    """An error in the model of one function. The test switch makes it, because no input is known that does."""
    directory = Path(f"tool-error-binding-{name}-{jobs}")
    result = run(1, "diff", OLD, NEW, "--output", directory, jobs=jobs, switch=name)
    assert result.stderr.startswith("gmir: test switch GMIR_TEST_BIND_ERROR: "), result.stderr
    assert result.stderr.count("[TOOL_ERROR]") == 1, result.stderr
    report = json.loads(result.stdout)
    assert report["summary"]["verdict"] == "TOOL_ERROR" and report["summary"]["errors"] == 1, report["summary"]
    rows, want = report["runs"][0]["functions"], reference["runs"][0]["functions"]
    assert rows.keys() == want.keys(), rows.keys()
    row = rows[name]
    assert row == dict(status="TOOL_ERROR", comparison=row["comparison"], index=want[name]["index"], reason=
                       "error of the tool in the model of the function: GMIR_TEST_BIND_ERROR has the name of this function"), row
    assert not files(rows, directory)[name], files(rows, directory)[name]
    for other in want.keys() - {name}:
        assert rows[other] == want[other], other
        for path in files(want, honest)[other]:
            assert (directory / path).read_bytes() == (honest / path).read_bytes(), path
    return directory


def forged(source, change):
    """Replay a changed copy of the evidence. Each copy must be rejected."""
    copy = Path("tool-error-forged")
    shutil.rmtree(copy, ignore_errors=True)
    shutil.copytree(source, copy)
    change(copy)
    result = run(2, "replay", "--strict", "--evidence", copy)
    assert "ACCEPTED" not in result.stdout, result.stdout
    return result.stderr


def edit_row(copy, name, edit):
    path = copy / "report.json"
    report = json.loads(path.read_text())
    edit(report["runs"][0]["functions"][name])
    path.write_text(json.dumps(report, separators=(",", ":"), sort_keys=True) + "\n")


if sys.argv[1] == "prove":
    for side, path in enumerate((OLD, NEW)):
        functions = {}
        for name in ORDER:
            constant, operation = (BROKEN | NORMAL)[name][:2]
            operands = "%0, %1" if operation == "G_SUB" or not side else "%1, %0"
            functions[name] = f"""%0:_(i32) = COPY $vgpr0
                %1:_(i32) = G_CONSTANT i32 {constant}
                %2:_(i32) = {operation if side else 'G_ADD'} {operands}
                $vgpr0 = COPY %2(i32)"""
        path.write_text(legal_pairs.text(functions))
    good = json.loads(run(4, "diff", OLD, NEW, "--output", honest).stdout)
    assert good["counts"] == {"PROVED": 6, "REFUTED": 2} and good["libraryChecks"] == 1, good["counts"]
    assert "errors" not in good["summary"], good["summary"]
    # The exit code is 1 with and without --strict-ci, also if a function is REFUTED.
    result = run(1, "diff", OLD, NEW, "--output", failed, table=BROKEN)
    assert result.stderr.count("[TOOL_ERROR]") == 4, result.stderr
    assert "[LEAN_STOPPED]: Lean stopped with exit status 137" in result.stderr, result.stderr
    check_failed(json.loads(result.stdout), failed, good)
    serial = Path("tool-error-serial")
    check_failed(json.loads(run(1, "diff", OLD, NEW, "--strict-ci", "--output", serial, jobs=1, table=BROKEN).stdout), serial, good)
    # A run in which only Lean stops has an answer for each function.
    rows = json.loads(run(4, "diff", OLD, NEW, "--output", stopped, jobs=2, table=dict(lean=BROKEN["lean"])).stdout)["runs"][0]["functions"]
    assert rows["lean"]["status"] == "UNKNOWN", rows["lean"]
    # The first and the last function, and a function that is REFUTED without the error.
    for name, jobs in (("first", 4), ("wrong", 1), ("last", 4)):
        check_binding(name, jobs, good)
    # An error that is not about one function ends the run.
    result = run(2, "diff", OLD, NEW, "--output", "tool-error-library", "--no-cache", table=dict(library=True))
    assert not result.stdout and "library check" in result.stderr and not Path("tool-error-library/report.json").exists(), result.stderr
else:
    assert json.loads(run(0, "replay", "--strict", "--evidence", honest).stdout)["status"] == "ACCEPTED"
    text = "the evidence has no answer for the function bridge, which has the status TOOL_ERROR: make the evidence again"
    assert text in forged(failed, lambda copy: None)
    row = json.loads((honest / "report.json").read_text())["runs"][0]["functions"]["bridge"]
    index = row["index"]

    def append(name):
        def change(copy):
            path = copy / name
            path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        return change

    def hide(copy):
        """A function with an answer gets an error, and its files go."""
        for name in files(dict(bridge=row), honest)["bridge"]:
            (copy / name).unlink()
        edit_row(copy, "bridge", lambda r: (r.clear(), r.update(status="TOOL_ERROR", reason="changed", comparison="", index=index)))

    def invent(copy):
        """Each function with an error gets the row of the honest run."""
        for name in BROKEN:
            if name != "lean":
                edit_row(copy, name, lambda r: (r.clear(), r.update(row)))

    assert "claim rejected" in forged(honest, append(f"claim-{index}.lean"))
    assert f"mismatched binding-{index}.json" in forged(honest, append(f"binding-{index}.json"))
    assert text in forged(honest, hide)
    forged(failed, invent)
    # A replay makes no search again, so it keeps the exit status of Lean. Another text is not a reason of the tool.
    assert json.loads(run(0, "replay", "--strict", "--evidence", stopped).stdout)["status"] == "ACCEPTED"
    assert "invalid unresolved proof diagnostic" in forged(stopped, lambda copy: edit_row(copy, "lean", lambda r: r.update(reason="Lean stopped")))
    # An error in the model of a function is no answer, and the switch is not for a replay.
    assert text.replace("bridge", "wrong") in forged(Path("tool-error-binding-wrong-1"), lambda copy: None)
    result = run(2, "replay", "--strict", "--evidence", honest, switch="first")
    assert "GMIR_TEST_BIND_ERROR is only for tests of new runs" in result.stderr and not result.stdout, result.stderr
    print("An error of the tool in one function keeps the rows of the other functions")
