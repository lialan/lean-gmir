"""A replay shows the question that the evidence answers, and the rows that it does not check.

Evidence has no signature, and it has its own request. So a person who can change it can replace a verdict or an error by a row
without a verdict, and can remove one direction. The replay accepts such evidence, because each statement in it is still true. The
rows here state this present behavior, and that the output shows the change.

The evidence of `gmir pass` has the RUN lines of its input files. So replay makes the list of runs again, and a deleted, copied or
moved run is an error. So is a run with another pass. With `--run`, the request has the command, and the output has the RUN lines that
the evidence does not cover."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests"))
import legal_pairs

gm = ".lake/build/bin/gmir"
OLD, NEW = Path("question-old.mir"), Path("question-new.mir")
both, forward, failed = Path("question-both"), Path("question-forward"), Path("question-failed")
RUNS, listed, selected = Path("question-runs.mir"), Path("question-listed"), Path("question-selected")
PAIR, mixed = [Path("question-first.mir"), Path("question-second.mir")], Path("question-mixed")
failed_runs = Path("question-failed-runs")
FORMS, forms, SUBSTITUTION = Path("question-forms.ll"), Path("question-forms"), Path("question-substitution.ll")
LINES = [f"llc -mtriple=amdgcn-amd-amdhsa -mcpu={cpu} -run-pass=legalizer -o - %s" for cpu in ("gfx900", "gfx1250", "gfx900")]
IR_LINE = "llc -mtriple=aarch64 -global-isel"
# The two runs of a file with other texts before `RUN:`. The second line is joined as lit joins it.
FORM_RUNS = [IR_LINE + " -O0 %s -o -", IR_LINE + " -O1    %s -o -"]
# These RUN lines have no pass, so it comes from --pass. The legalizer packs two values into a scalar for the second target. If one value
# is poison, both are then poison.
PASSES, passes, EARLIER = Path("question-passes.mir"), Path("question-passes"), "amdgpu-prelegalizer-combiner"
PASS_LINES = ["llc -mtriple=amdgpu9.00-amd-amdhsa -O0 %s -o -", "llc -mtriple=amdgpu6.00-mesa-mesa3d -O0 %s -o -"]
earlier = [Path(f"question-earlier-{index}") for index in range(2)]
PACK = """---
name: pack
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $vgpr0, $vgpr1
    %0:_(s32) = COPY $vgpr0
    %1:_(s32) = COPY $vgpr1
    %2:_(s32) = nuw G_ADD %0, %1
    %3:_(s16) = G_TRUNC %2(s32)
    %4:_(s16) = G_TRUNC %1(s32)
    %5:_(<2 x s16>) = G_BUILD_VECTOR %3(s16), %4(s16)
    $vgpr0 = COPY %5(<2 x s16>)
    S_ENDPGM 0, implicit $vgpr0
...
"""
# The old and the new operation. The words are for the directions from old to new and from new to old.
CASES = {
    "exchanged": ("G_ADD %0, %1", "G_ADD %1, %0", "PROVED", "PROVED"),
    "flag_removed": ("nsw G_ADD %0, %1", "G_ADD %0, %1", "PROVED", "REFUTED"),
    "wrong": ("G_ADD %0, %1", "G_SUB %0, %1", "REFUTED", "REFUTED"),
    "no_model": ("G_ADD %0, %1", "nuw G_SMIN %0, %1", "UNSUPPORTED", None),
}
OPEN = "kernel did not discharge the complete claim"
TIME = "time limit of a Lean process: increase it with --lean-seconds"
VERDICT = {"basis", "claim", "conclusion", "digest", "ends", "entryPolicy", "scope", "theorem", "witness", "witnessSearch", "inputPremises"}


def run(code, *args, **env):
    result = subprocess.run([gm, *map(str, args)], env=os.environ | env, capture_output=True, text=True)
    assert result.returncode == code, (args, result.returncode, result.stdout[-3000:], result.stderr[-3000:])
    return json.loads(result.stdout) if result.stdout else result.stderr


def answer(evidence, code=0):
    """The output of `gmir replay`."""
    return run(code, "replay", "--strict", "--evidence", evidence)


def write(path, value):
    text = json.dumps(value, sort_keys=True, separators=(",", ":"))
    path.write_text(text + "\n")
    return hashlib.sha256(text.encode()).hexdigest()


def recount(report, counts):
    """Put the counts of the rows into the report."""
    report["counts"] = counts
    summary = report["summary"]
    words = dict(proven="PROVED", refuted="REFUTED", unknown="UNKNOWN", unsupported="UNSUPPORTED")
    summary |= {key: counts.get(word, 0) for key, word in words.items()}
    summary.pop("errors", None)
    if "TIMEOUT" in counts:
        summary["timeout"] = counts["TIMEOUT"]
    summary["skipped"] = counts.get("NO_GMIR_CHANGE", 0)
    summary["discovered"] = sum(counts.values())
    summary["attempted"] = summary["discovered"] - summary["skipped"] - counts.get("UNSUPPORTED", 0)
    summary["verdict"] = "REFUTED" if "REFUTED" in counts else "PARTIAL" if len(counts) > 1 else next(iter(counts))


def changed(source, name, change):
    """A copy of the evidence in which `change` edits the report, and the counts agree with the rows."""
    copy = Path("question-changed-" + name)
    shutil.copytree(source, copy)
    report = json.loads((copy / "report.json").read_text())
    rows = report["runs"][0]["functions"]
    change(copy, report, rows)
    counts = {}
    for row in rows.values():
        counts[row["status"]] = counts.get(row["status"], 0) + 1
    recount(report, counts)
    write(copy / "report.json", report)
    return copy


def without_verdict(row, status, reason):
    """The row and its regions after a search without a result."""
    regions = [without_verdict(region, status, reason) | dict(scope=region["scope"]) for region in row.get("regions", [])]
    return {key: value for key, value in row.items() if key not in VERDICT} | dict(
        status=status, reason=reason) | (dict(regions=regions) if "regions" in row else {})


def hide(status, reason):
    """Replace the verdict of `wrong` by a row without a verdict."""
    def change(copy, report, rows):
        row = rows["wrong"]
        (copy / row["claim"]).unlink()
        rows["wrong"] = without_verdict(row, status, reason)
    return change


def hide_error(copy, report, rows):
    """Replace an error of the tool by a row without a verdict. The model of the function comes from another run."""
    other = json.loads((forward / "report.json").read_text())["runs"][0]["functions"]["wrong"]
    rows["wrong"] = without_verdict(other, "UNKNOWN", OPEN)
    shutil.copy(forward / f"binding-{other['index']}.json", copy)


def remove_direction(copy, report, rows):
    """Change the request to one direction, and remove the other direction from each row."""
    request = json.loads((copy / "request.json").read_text())
    report["request"] = write(copy / "request.json", request | dict(forward=True))
    one = json.loads((forward / "report.json").read_text())["runs"][0]["functions"]
    for name, row in rows.items():
        if "reverse" in row:
            if "claim" in row["reverse"]:
                (copy / row["reverse"]["claim"]).unlink()
            rows[name] = one[name]


def run_list(source, name, kept, request={}, child={}, edit=None):
    """A copy of the evidence of `gmir pass` with the runs of `kept`. The report, the counts and the digests agree with them.
    `edit` changes the directory and the report of each run."""
    copy = Path("question-runs-" + name)
    copy.mkdir()
    report = json.loads((source / "report.json").read_text())
    runs, digests, counts = [], [], {}
    for index, old in enumerate(kept):
        part = copy / f"run-{index}"
        shutil.copytree(source / f"run-{old}", part)
        row = json.loads((part / "report.json").read_text())
        if child and not index:
            row["request"] = write(part / "request.json", json.loads((part / "request.json").read_text()) | child)
        if edit:
            edit(part, row)
        digests.append(write(part / "report.json", row))
        runs.append(report["runs"][old] | row["runs"][0] | dict(directory=part.name))
        for word, number in row["counts"].items():
            counts[word] = counts.get(word, 0) + number
    write(copy / "request.json", json.loads((source / "request.json").read_text()) | dict(count=len(kept)) | request)
    report |= dict(runs=runs, digests=digests)
    recount(report, counts)
    write(copy / "report.json", report)
    return copy


def hide_run_error(part, report):
    """`hide_error` for a run in a list. A run with only errors has no library model, so this also comes from the other
    run."""
    source = listed / "run-0"
    other = json.loads((source / "report.json").read_text())
    row = other["runs"][0]["functions"]["narrow"]
    report["runs"][0]["functions"]["narrow"] = without_verdict(row, "UNKNOWN", OPEN)
    report["model"] = other["model"]
    for name in (f"binding-{row['index']}.json", "model.json"):
        shutil.copy(source / name, part)
    recount(report, dict(UNKNOWN=1))


def other_pass(index, source):
    """Replace this run of a list by the evidence of one run with another pass."""
    def edit(part, report):
        if part.name != f"run-{index}":
            return
        # A run that comes after the first proof has the library check of the list.
        checks = {key: report[key] for key in ("libraryChecks", "storedChecks") if key in report} if index else dict(libraryChecks=0)
        shutil.rmtree(part)
        shutil.copytree(source, part)
        report.clear()
        report.update(json.loads((part / "report.json").read_text()) | checks)
    return edit


def add_run_line(part, report):
    """Add a RUN line to the saved input file."""
    source = part / "input.mir"
    source.write_text(f"# RUN: {LINES[1]}\n" + source.read_text())


def remove_run_line(part, report):
    """Remove the first RUN line, which starts with `;;`, from the saved input file."""
    source = part / "input.ll"
    line, text = source.read_text().split("\n", 1)
    assert line == ";; RUN: " + FORM_RUNS[0], line
    source.write_text(text)


def saved_inputs(output):
    return {entry["inputs"]["input.mir"] for entry in output["question"]["runs"]}


def missing_runs(output):
    """The RUN lines of the input that no run of the evidence has."""
    digest = hashlib.sha256(RUNS.read_bytes()).hexdigest()
    entries = output["question"].get("runsNotInEvidence", [])
    assert all(entry["input"] == digest for entry in entries), entries
    return [entry["run"] for entry in entries]


def question(direction):
    inputs = {"input.mir": OLD, "right.mir": NEW}
    return dict(command="diff", runs=[dict(
        direction=direction, diffOnly=False, file=True, format="CaptureRequest/v1", mode="diff", run="llc %s",
        targets=[dict(cpu="gfx1250", triple="amdgcn-amd-amdhsa")],
        inputs={name: hashlib.sha256(path.read_bytes()).hexdigest() for name, path in inputs.items()},
        **{"pass": "@import"})])


def check(output, direction, counts, checked, names):
    assert list(output)[-4:] == ["counts", "checked", "notChecked", "question"] and output["status"] == "ACCEPTED", output
    assert output["question"] == question(direction), output["question"]
    assert output["counts"] == counts and output["checked"] == checked, output
    assert output["notChecked"] == {"total": len(names), "names": names}, output["notChecked"]


if __name__ == "__main__" and sys.argv[1] == "prove":
    for side, path in enumerate((OLD, NEW)):
        path.write_text(legal_pairs.text({name: f"""%0:_(i32) = COPY $vgpr0
            %1:_(i32) = COPY $vgpr1
            %2:_(i32) = {case[side]}
            $vgpr0 = COPY %2(i32)""" for name, case in CASES.items()}))
    rows = run(4, "diff", OLD, NEW, "--strict-ci", "--output", both)["runs"][0]["functions"]
    assert {name: (row.get("forwardStatus", row["status"]), row.get("reverse", {}).get("status")) for name, row in rows.items()} == {
        name: case[2:] for name, case in CASES.items()}, rows
    rows = run(4, "diff", OLD, NEW, "--strict-ci", "--forward", "--output", forward)["runs"][0]["functions"]
    assert {name: row["status"] for name, row in rows.items()} == {name: case[2] for name, case in CASES.items()}, rows
    report = run(1, "diff", OLD, NEW, "--forward", "--output", failed, GMIR_TEST_BIND_ERROR="wrong")
    assert report["counts"] == dict(PROVED=2, TOOL_ERROR=1, UNSUPPORTED=1), report["counts"]
    RUNS.write_text("".join(f"# RUN: {line}\n" for line in LINES) + legal_pairs.text(dict(narrow="""%0:_(s32) = COPY $vgpr0
        %1:_(s8) = G_TRUNC %0
        %2:_(s8) = G_CONSTANT i8 3
        %3:_(s8) = G_ASHR %1, %2
        %4:_(s32) = G_SEXT %3
        $vgpr0 = COPY %4(s32)""")).replace("legalized: true", "legalized: false"))
    assert run(0, "pass", RUNS, "--output", listed)["counts"] == dict(PROVED=3)
    shutil.copy(RUNS, "question-again.mir")
    # Two files with different contents. The second RUN line of the first file does not start with llc.
    for path, lines in zip(PAIR, ([LINES[0], "not " + LINES[1]], LINES[:2])):
        path.write_text("".join(f"# RUN: {line}\n" for line in lines) + RUNS.read_text().split("\n", len(LINES))[-1])
    assert run(0, "pass", *PAIR, "--output", mixed)["counts"] == dict(PROVED=3)
    report = run(1, "pass", RUNS, "--output", failed_runs, GMIR_TEST_BIND_ERROR="narrow")
    assert report["counts"] == dict(TOOL_ERROR=3), report["counts"]
    assert run(0, "pass", RUNS, "question-again.mir", "--run", LINES[0], "--output", selected)["counts"] == dict(PROVED=2)
    # lit finds RUN: after each text, so each of these lines is a run or a skipped line.
    body = """define i32 @narrow(i32 %x) {
      %lo = trunc i32 %x to i8
      %sum = add i8 %lo, 3
      %r = zext i8 %sum to i32
      ret i32 %r
    }
    """
    FORMS.write_text(f";; RUN: {FORM_RUNS[0]}\n; // RUN: {IR_LINE} -O1 \\\n; text\n; text RUN:   %s -o -\n"
                     f";; RUN: not {IR_LINE} %s\n; RUN: %{{run}} %s\n" + body)
    assert run(0, "pass", FORMS, "--pass", "legalizer", "--output", forms)["counts"] == dict(PROVED=2)
    PASSES.write_text("".join(f"# RUN: {line}\n" for line in PASS_LINES) + PACK)
    assert run(4, "pass", PASSES, "--pass", "legalizer", "--output", passes)["counts"] == dict(PROVED=1, REFUTED=1)
    for line, directory in zip(PASS_LINES, earlier):
        report = run(0, "pass", PASSES, "--pass", EARLIER, "--run", line, "--output", directory)
        assert report["counts"] == dict(NO_GMIR_CHANGE=1), report["counts"]
    # The tool does not expand a substitution. It names the line, and it gives no result for the other one.
    SUBSTITUTION.write_text(f"; RUN: {FORM_RUNS[0]}\n; DEFINE: %{{opts}} = -O1\n;; RUN: {IR_LINE} %{{opts}} %s -o -\n" + body)
    error = run(2, "pass", SUBSTITUTION, "--pass", "legalizer", "--output", "question-substitution")
    assert "illegal token" in error and "%{opts}" in error, error

if __name__ == "__main__" and sys.argv[1] == "replay":
    check(answer(both), "both", dict(PROVED=1, REFUTED=2, UNSUPPORTED=1), {"total": 3, "new_refines_old": 3, "old_refines_new": 3}, ["no_model"])
    honest = dict(PROVED=2, REFUTED=1, UNSUPPORTED=1), {"total": 3, "new_refines_old": 3}, ["no_model"]
    check(answer(forward), "new_refines_old", *honest)
    # The output of this copy is the output of an honest run in one direction. Only `direction` shows that the other one is absent.
    check(answer(changed(both, "direction", remove_direction)), "new_refines_old", *honest)
    for name, source, change, status in (("unknown", forward, hide("UNKNOWN", OPEN), "UNKNOWN"),
                                         ("timeout", forward, hide("TIMEOUT", TIME), "TIMEOUT"),
                                         ("error", failed, hide_error, "UNKNOWN")):
        check(answer(changed(source, name, change)), "new_refines_old", {"PROVED": 2, "UNSUPPORTED": 1, status: 1},
              {"total": 2, "new_refines_old": 2}, ["no_model", "wrong"])
    # The replay makes the model again, so a function with a model cannot be UNSUPPORTED.
    assert "missing recorded claim" in answer(changed(forward, "unsupported", hide("UNSUPPORTED", "mixed effects")), code=2)
    answer(failed, code=2)
    output = answer(listed)
    assert output["question"]["request"] == dict(count=3, format="RequestList/v1") and not missing_runs(output), output["question"]
    # A copy with equal contents is correct, so each rejection below has its own cause.
    assert answer(run_list(listed, "equal", [0, 1, 2]))["status"] == "ACCEPTED"
    line, again = "RUN line replay mismatch", "with --run, make the evidence again"
    for name, kept, request, child, reason in (("deleted", [0, 2], {}, {}, again), ("copied", [0, 0, 2], {}, {}, again),
                                               ("order", [1, 0, 2], {}, {}, again), ("last", [0, 1], {}, {}, again),
                                               ("other-line", [0, 1, 2], {}, dict(run=LINES[1]), again),
                                               ("selected", [0, 1, 2], dict(run=LINES[0]), {}, line),
                                               ("mode", [0, 1, 2], {}, dict(mode="offline"), "mixed commands in a list"),
                                               ("limit", [0, 1, 2], {}, dict(format="CaptureRequest/v3", leanSeconds=50),
                                                "mixed proof modes in a list")):
        error = answer(run_list(listed, name, kept, request, child), code=2)
        assert reason in error, (name, error)
    output = answer(selected)
    assert output["question"]["request"] == dict(count=2, format="RequestList/v1", run=LINES[0]), output["question"]
    assert missing_runs(output) == [LINES[1]], output["question"]
    request = json.loads((selected / "request.json").read_text())
    copy = run_list(selected, "without-command", [0, 1])
    write(copy / "request.json", {key: value for key, value in request.items() if key != "run"})
    assert again in answer(copy, code=2)
    # These copies are the evidence of `gmir pass` with --run. Only the RUN lines in the output show that runs are absent.
    for copy in (run_list(listed, "as-selected", [0, 2], dict(run=LINES[0])), listed / "run-0"):
        assert missing_runs(answer(copy)) == [LINES[1]]
    # The output has the number of the RUN lines that the tool skips.
    output, digests = answer(mixed), [hashlib.sha256(path.read_bytes()).hexdigest() for path in PAIR]
    assert (output["question"]["skippedRunLines"], "runsNotInEvidence" in output["question"]) == (1, False), output["question"]
    assert saved_inputs(output) == set(digests), output["question"]
    # An input file that is removed with its results. Only the absent digest shows it.
    output = answer(run_list(mixed, "without-file", [1, 2]))
    assert saved_inputs(output) == {digests[1]} and not {"skippedRunLines", "runsNotInEvidence"} & output["question"].keys(), output
    # A RUN line that is added to the saved input file is an error: the list has no run for it.
    assert again in answer(run_list(listed, "added-line", [0, 1, 2], edit=add_run_line), code=2)
    output = answer(forms)
    assert [entry["run"] for entry in output["question"]["runs"]] == FORM_RUNS, output["question"]
    assert (output["question"]["skippedRunLines"], "runsNotInEvidence" in output["question"]) == (2, False), output["question"]
    # Without its line in the saved file, the first run has no place in the list. Without the run, the output names the line.
    assert again in answer(run_list(forms, "removed-line", [0, 1], edit=remove_run_line), code=2)
    missing = answer(forms / "run-1")["question"]["runsNotInEvidence"]
    assert [entry["run"] for entry in missing] == FORM_RUNS[:1], missing
    assert [entry["pass"] for entry in answer(passes)["question"]["runs"]] == ["legalizer"] * 2
    # The pass is a part of the question. Each of these copies has the evidence of another pass for one RUN line.
    for name, kept, index, request in (("other-pass", [0, 1], 1, {}), ("passes-exchanged", [0, 1], 0, {}),
                                       ("selected-pass", [1, 1], 1, dict(run=PASS_LINES[1]))):
        error = answer(run_list(passes, name, kept, request, edit=other_pass(index, earlier[kept[index]])), code=2)
        assert "mixed passes in a list" in error, (name, error)
    error = answer(run_list(listed, "line-pass", [0, 1, 2], child={"pass": EARLIER}), code=2)
    assert "the RUN line of a run has another pass" in error, error
    answer(failed_runs, code=2)
    output = answer(run_list(failed_runs, "error", [0, 1, 2], edit=hide_run_error))
    assert (output["counts"], output["checked"]["total"], output["notChecked"]["total"]) == (dict(UNKNOWN=3), 0, 3), output
