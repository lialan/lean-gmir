#!/usr/bin/env python3
"""Compare two runs of measure.py and print the tables of the regression report as Markdown.

    report.py corpus OLD NEW [--csv FILE] [--check] [--inputs CORPUS]
    report.py perf OLD NEW

OLD and NEW are output directories of `measure.py corpus` or `measure.py perf`. `--csv` writes one row for each function
with another verdict or reason. With `--check` the exit code is 1 if a function claim of OLD is lost or contradicted in
NEW, if NEW has a claim without function evidence, if a command of OLD or NEW failed, or if a strict replay in NEW failed.
A replay of OLD has no effect, because the comparison does not use it. The two runs must have the same
inputs, the same functions and the same direction. Each run must have a record and a report for each fixture, and with
`--check` NEW must also have one replay record for each fixture. A missing or an additional record stops the comparison.

A function that changes from UNSUPPORTED to NO_GMIR_CHANGE is a verdict to investigate, because the comparison could hide a change. With
`--inputs` the tool reads the two MIR files of the corpus, which must have the recorded SHA-256. If the text of the function is
equal on both sides, the new answer is right, and the class says so.

Strict replay refuses an output without region evidence, because it has nothing to check. That is not a failure if the
output also claims nothing. `nothing_to_replay` decides this from the files of the run, and the table counts these outputs.
"""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
import statistics
import sys

BASES = dict(PROVED="function-theorem", REFUTED="function-refutation")
NO_CLAIM = {"UNSUPPORTED", "UNKNOWN", "NO_GMIR_CHANGE"}
# Reasons of a gap in the capture or the text of a snapshot. Each other reason is about the semantic model.
CAPTURE = ("untrusted-capture", "missing", "incompatible targets", "invalid", "unknown-token")


def load(root):
    runs = json.loads((root / "runs.json").read_text())
    reports = {p.parent.name: json.loads(p.read_text()) for p in sorted(root.glob("*/report.json"))}
    return runs, reports


def functions(old, new):
    """Yield (fixture, function, old row, new row). The question must be the same."""
    if old.keys() != new.keys():
        sys.exit(f"the fixtures differ: {sorted(old.keys() ^ new.keys())}")
    for name in old:
        a, b = old[name], new[name]
        for side in ("base", "head"):
            for field in ("sha256", "triple", "layout"):
                if a[side][field] != b[side][field]:
                    sys.exit(f"{name}: {side} {field} differs")
        if a["functions"].keys() != b["functions"].keys() or a["forwardOnly"] != b["forwardOnly"]:
            sys.exit(f"{name}: the functions or the directions differ")
        for f, row in a["functions"].items():
            other = b["functions"][f]
            if (row["comparison"], row["direction"]) != (other["comparison"], other["direction"]):
                sys.exit(f"{name}/{f}: the comparison differs")
            yield name, f, row, other


def reason(row):
    """The reason of the function result: the gap of the model, or the gap of the composition."""
    found = row.get("reason") or (row.get("function") or {}).get("reason") or ""
    return found.partition(":")[0].strip()


def metrics(rows):
    status = Counter(r["status"] for r in rows)
    open_rows = [r for r in rows if r["status"] == "UNSUPPORTED"]
    capture = sum(reason(r).startswith(CAPTURE) for r in open_rows)
    local = ("REGIONS_PROVED", "REGIONS_REFUTED", "SLICE_PROVED", "SLICE_REFUTED")
    known = {"PROVED", "REFUTED", "UNKNOWN", "UNSUPPORTED", "NO_GMIR_CHANGE", *local}
    return {
        "Total functions discovered": len(rows),
        "Functions with GMIR changes": sum(r["status"] != "NO_GMIR_CHANGE" for r in rows),
        "Function-level PROVED": status["PROVED"],
        "Function-level REFUTED": status["REFUTED"],
        "Local-only results (REGIONS_*, SLICE_*)": sum(status[k] for k in local),
        "UNKNOWN": status["UNKNOWN"],
        "UNSUPPORTED": status["UNSUPPORTED"],
        "UNSUPPORTED: capture failures": capture,
        "UNSUPPORTED: semantic modeling failures": len(open_rows) - capture,
        "Proof search failures (UNKNOWN and REGIONS_PROVED)": status["UNKNOWN"] + status["REGIONS_PROVED"],
        "Other status": sum(n for k, n in status.items() if k not in known)}


def documents(path, sha):
    """Read the original MIR and its function documents only at the recorded digest."""
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != sha:
        sys.exit(f"{path}: not the input of the run")
    text = data.decode()
    found = {}
    for part in re.split(r"(?m)^---.*$", text):
        if m := re.search(r"(?m)^name: +['\"]?([^\s'\"]+)", part):
            if m[1] in found:
                sys.exit(f"{path}: two functions {m[1]}")
            found[m[1]] = part
    return text, found


def lines(part):
    return [x for x in (re.sub(r"\s*;.*", "", y).rstrip() for y in part.splitlines()) if x]


def bodies(path, sha):
    """{function: its document in the MIR file without comments}."""
    return {f: lines(part) for f, part in documents(path, sha)[1].items()}


def input_facts(inputs, reports):
    """Equal MIR and the subset with a checked instruction on an unprofiled legacy target."""
    equal, legacy = set(), set()
    for name, report in reports.items():
        sides = (report["base"], report["head"])
        (before, old), (after, new) = (documents(inputs / name / path, side["sha256"])
                                      for path, side in zip(("before.mir", "after.mir"), sides))
        # The historical triple fails the amdgcn check before the missing CPU and wave checks.
        triple = sides[0].get("triple")
        instruction = {
            "amdgpu8.03-amd-amdhsa": r"(?m)^\s*%[^=\n]+ = G_AMDGPU_CVT_F32_UBYTE[0-3] %",
            "amdgpu9.00-amd-amdhsa": (r"(?m)^ +%\w+:_\(s32\) = (?:G_INTRINSIC intrinsic\(@llvm\.amdgcn\.groupstaticsize\)"
                                      r"|G_AMDGPU_SMED3 %\w+, %\w+, %\w+) *$"),
            "amdgpu10.10-amd-mesa3d": r"(?m)^ +%\w+:vgpr\(s32\) = G_AMDGPU_FMED3 %\w+, %\w+, %\w+ *$",
        }.get(triple)
        unprofiled = all(side.get("triple") == triple and f'target triple = "{triple}"' in text
                         and not re.search(r"target-cpu|target-features|wavefrontsize", text)
                         for text, side in zip((before, after), sides))
        for f in old.keys() & new.keys():
            if lines(old[f]) == lines(new[f]):
                equal.add((name, f))
            if (instruction and unprofiled and old[f] == new[f] and all(s.get("subtargets", {}).get(f) == {} for s in sides)
                    and re.search(instruction, old[f])):
                legacy.add((name, f))
    return equal, legacy


def unchanged(inputs, reports):
    """The functions (fixture, function) with equal text on both sides."""
    return input_facts(inputs, reports)[0]


def opaque_afn(root, function):
    """An AFN choice with a distinct identity on each side cannot be equated by text."""
    rows = json.loads((root / "run.json").read_text())["manifests"]
    row, = [x for x in rows if x["function"] == function]
    path, diagnostic = root / row["path"], row.get("reason") or ""
    return "no precision contract" in diagnostic and all(any(i["opKey"] in diagnostic and re.match(rf"FP_REWRITE:f[0-9]+:afn:\?{side}/", i["opKey"])
                   for i in json.loads((path / f"graph.{side}.json").read_text())["instrs"])
               for side in ("old", "new"))


def classify(a, b, same=False, opaque=False, *, legacy_target=False):
    """The class of a changed verdict from the recorded fields only. A lost claim needs a manual investigation.
    `same` says that the text of the function is equal on both sides."""
    before, after = a["status"], b["status"]
    if before in BASES:
        return "contradicted claim: investigate" if after in BASES else "lost claim: investigate"
    if after in BASES:
        return f"new function-level {after}"
    if before == "UNSUPPORTED" and after == "NO_GMIR_CHANGE" and same:
        return "equal text on both sides, no claim in either run"
    if (same and opaque and before == "NO_GMIR_CHANGE" and after == "UNSUPPORTED"
            and b.get("basis") == "regions" and reason(b) == "nondeterministic-value"
            and (b.get("function") or {}).get("status") == "UNKNOWN"):
        return "equal text with distinct opaque AFN choices, no claim in either run"
    if (same and legacy_target and before == "NO_GMIR_CHANGE" and after == "UNSUPPORTED"
            and b.get("reason") == "amdgpu-gmir-v1: architecture mismatch"
            and b.get("gaps") == [{"name": b["reason"]}] and b.get("regions") == []
            and all(row.get(k) is None for row in (a, b) for k in ("basis", "scope", "function"))
            and not a.get("regions") and b.get("contractHash") is None and b.get("semanticKey") is None):
        return "equal MIR with a checked operation on an unprofiled legacy target, no claim in either run"
    if before == "NO_GMIR_CHANGE" or after == "NO_GMIR_CHANGE":
        return "change detection: investigate"
    return "no function claim in either run"


def nothing_to_replay(root, name):
    """True if the output NAME has no claim and no region evidence, and strict replay refused it for that reason only."""
    lines = (root / (name + ".replay.log")).read_text(errors="replace").splitlines()
    answers = [json.loads(x) for x in lines if x.startswith("{")]
    if len(answers) != 1 or answers[0].get("diagnostic") != "REPLAY_REJECTED" or \
            not answers[0].get("reason", "").startswith("no region evidence below "):
        return False
    rows = json.loads((root / name / "report.json").read_text())["functions"].values()
    manifests = [json.loads(p.read_text()) for p in (root / name).rglob("manifest.json")]
    return bool(rows and manifests) and all(r["status"] in NO_CLAIM for r in rows) and \
        all(m["schema"] != "RegionStatement/v1" and m.get("contractHash") is None for m in manifests)


def table(head, rows):
    print("| " + " | ".join(head) + " |\n|" + "---|" * len(head))
    for row in rows:
        print("| " + " | ".join(str(x) for x in row) + " |")
    print()


def corpus(args):
    (old_runs, old), (new_runs, new) = load(args.old), load(args.new)
    for runs, reports, root in ((old_runs, old, args.old), (new_runs, new, args.new)):
        names = {n for n in runs["runs"] if not n.endswith(".replay")}
        again = {n.removesuffix(".replay") for n in runs["runs"].keys() - names}
        if len(names) != runs["pairs"] or names != reports.keys():
            sys.exit(f"{root}: {runs['pairs']} pairs, but the records and reports differ: {sorted(names ^ reports.keys())}")
        complete = again == names if args.check and runs is new_runs else again <= names
        if not complete:
            sys.exit(f"{root}: the replay records differ: {sorted(names ^ again)}")
    rows = list(functions(old, new))
    same, legacy = input_facts(args.inputs, new) if args.inputs else (set(), set())
    kinds = {(n, f): classify(x, y, (n, f) in same,
                              (n, f) in same and x["status"] == "NO_GMIR_CHANGE" and y["status"] == "UNSUPPORTED"
                              and reason(y) == "nondeterministic-value" and opaque_afn(args.new / n, f),
                              legacy_target=(n, f) in legacy)
             for n, f, x, y in rows if x["status"] != y["status"] or reason(x) != reason(y)}
    print(f"Old: `{old_runs['checkout']}`, {old_runs['jobs']} jobs. New: `{new_runs['checkout']}`, {new_runs['jobs']} jobs. "
          f"{len(old)} pairs.\n")
    a, b = metrics([r[2] for r in rows]), metrics([r[3] for r in rows])
    replays = {n: r for n, r in new_runs["runs"].items() if n.endswith(".replay")}
    failed = sorted(n for n, r in replays.items() if r["code"] or r.get("replay") != "ACCEPTED")
    empty = [n for n in failed if replays[n]["code"] == 1 and nothing_to_replay(args.new, n.removesuffix(".replay"))]
    failed = [n for n in failed if n not in empty]
    commands = [f"{side} {n}" for side, runs in (("old", old_runs), ("new", new_runs))
                for n, r in sorted(runs["runs"].items()) if r["code"] and not n.endswith(".replay")]
    a["Replay failures"], b["Replay failures"] = "not run", f"{len(failed)} of {len(replays)}" if replays else "not run"
    a["Outputs without a claim and without evidence to replay"] = "not run"
    b["Outputs without a claim and without evidence to replay"] = len(empty) if replays else "not run"
    for label, field, function in (("Sum of the wall times, s", "seconds", sum), ("Sum of the CPU times, s", "cpu", sum),
                                   ("Peak memory of one process, MB", "peakKB", lambda x: max(x) / 1000)):
        for out, runs in ((a, old_runs), (b, new_runs)):
            out[label] = round(function([r[field] for n, r in runs["runs"].items() if not n.endswith(".replay")]))
    table(("Metric", "Old", "New"), [(k, a[k], b[k]) for k in a])

    table(("Old", "New", "Functions", "Class"), [(k[0], k[1], n, k[2]) for k, n in sorted(Counter(
        (x["status"], y["status"], kinds[n, f]) for n, f, x, y in rows if x["status"] != y["status"]).items())])
    table(("Reason of UNSUPPORTED", "Old", "New"), [(f"`{k}`", *(sum(
        r[i]["status"] == "UNSUPPORTED" and reason(r[i]) == k for r in rows) for i in (2, 3))) for k in sorted(
            {reason(r[i]) for r in rows for i in (2, 3) if r[i]["status"] == "UNSUPPORTED"})])
    lost = [r for r in rows if r[2]["status"] != r[3]["status"] and "investigate" in kinds[r[:2]]]
    unfounded = [r for r in rows if r[3]["status"] in BASES and (r[3]["basis"], r[3]["scope"]) != (BASES[r[3]["status"]], "Function")]
    for name, f, x, y in lost:
        print(f"- `{name}/{f}`: {x['status']} -> {y['status']} ({reason(y) or 'no reason'})")
    print(f"Verdicts to investigate: {len(lost)}. Claims without function evidence: {len(unfounded)}. "
          f"Failed commands: {', '.join(commands) or 'none'}. Failed replays: {', '.join(failed) or 'none'}.")
    if args.csv:
        with args.csv.open("w", newline="") as out:
            writer = csv.writer(out, lineterminator="\n")
            writer.writerow(("fixture", "function", "old", "old reason", "new", "new reason", "class", "new theorem", "semantic key"))
            for name, f, x, y in rows:
                if (x["status"], reason(x)) != (y["status"], reason(y)):
                    writer.writerow((name, f, x["status"], reason(x), y["status"], reason(y), kinds[name, f],
                                     (y.get("function") or {}).get("theorem"), y.get("semanticKey")))
    return bool(args.check and (lost or unfounded or commands or failed or len(replays) == len(empty)))


def perf(args):
    old, new = ({}, {})
    for runs, root in ((old, args.old), (new, args.new)):
        for path in sorted(root.rglob("runs.json")):    # One run of measure.py, or one below ROOT for each workload.
            runs.update(json.loads(path.read_text())["runs"])
    names = sorted({n.rpartition("-")[0] if n.rpartition("-")[2].isdigit() else n for n in new})
    rows = []
    for name in names:
        cells = []
        for runs in (old, new):
            found = [r for n, r in runs.items() if n == name or n.rpartition("-")[0] == name and n.rpartition("-")[2].isdigit()]
            result = {json.dumps(r.get("counts") or r.get("replay") or f"exit {r['code']}") for r in found}
            cells.append(((min(r["seconds"] for r in found), max(r["seconds"] for r in found)), statistics.median(r["cpu"] for r in found),
                          max(r["peakKB"] for r in found) / 1000, len(found), ", ".join(sorted(result)).replace('"', ""))
                         if found else None)
        if None in cells:
            sys.exit(f"{name} is not in both runs")
        (w0, c0, m0, n0, r0), (w1, c1, m1, n1, r1) = cells
        (w0, _), (w1, last) = w0, w1
        rows.append((name, min(n0, n1), w0, w1, f"{w1 / w0:.2f}", last, c0, c1, f"{c1 / c0:.2f}", round(m0), round(m1), r0, r1))
    table(("Workload", "Runs", "Wall old, s", "Wall new, s", "Ratio", "Slowest new, s", "CPU old, s", "CPU new, s", "Ratio", "Peak old, MB",
           "Peak new, MB", "Result old", "Result new"), rows)
    return False


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(required=True)
    for name, function in dict(corpus=corpus, perf=perf).items():
        p = sub.add_parser(name)
        p.set_defaults(run=function)
        p.add_argument("old", type=Path)
        p.add_argument("new", type=Path)
        if name == "corpus":
            p.add_argument("--csv", type=Path)
            p.add_argument("--check", action="store_true")
            p.add_argument("--inputs", type=Path)
    args = ap.parse_args()
    return args.run(args)


if __name__ == "__main__":
    sys.exit(main())
