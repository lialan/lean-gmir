"""A replay shows the question that the evidence answers, and the rows that it does not check.

Evidence has no signature, and it has its own request. So a person who can change it can replace a verdict or an error by a row
without a verdict, and can remove one direction. The replay accepts such evidence, because each statement in it is still true. The
rows here state this present behavior, and that the output shows the change."""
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
    report["counts"] = counts
    summary = report["summary"]
    words = dict(proven="PROVED", refuted="REFUTED", unknown="UNKNOWN", unsupported="UNSUPPORTED")
    summary |= {key: counts.get(word, 0) for key, word in words.items()}
    summary.pop("errors", None)
    if "TIMEOUT" in counts:
        summary["timeout"] = counts["TIMEOUT"]
    summary["attempted"] = len(rows) - counts.get("UNSUPPORTED", 0)
    summary["verdict"] = "REFUTED" if "REFUTED" in counts else "PARTIAL"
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
