#!/usr/bin/env python3
"""Compare two lean-gmir corpus runs and print the migration matrix as CSV.

Usage: compare.py OLD_DIR UNIFIED_DIR > migration.csv

Each directory holds <fixture>/report.json files and one timings.json file.
Stdout has one row for each function of each fixture. Stderr has the totals.
The exit status is 1, with no CSV, if the two runs are not comparable.
"""
import argparse
import collections
import csv
import json
import sys
from pathlib import Path

FUNCTION_BASES = {"PROVED": "function-theorem", "REFUTED": "function-refutation"}
CLAIMS = {
    "PROVED": "FUNCTION_PROOF",
    "REFUTED": "COUNTEREXAMPLE",
    "SLICE_PROVED": "SLICE_PROOF",
}


def load(root):
    """Read one run. Check that its counts agree with its rows."""
    reports = {}
    for path in sorted(root.glob("*/report.json")):
        reports[path.parent.name] = json.loads(path.read_text(encoding="utf-8"))
    if not reports:
        raise ValueError(f"{root}: no <fixture>/report.json files")
    timings = json.loads((root / "timings.json").read_text(encoding="utf-8"))
    dirs = {path.name for path in root.iterdir() if path.is_dir()}
    if not set(reports) == set(timings) == dirs:
        raise ValueError(f"{root}: fixtures, reports and timings.json differ")
    for name, report in reports.items():
        counts = collections.Counter(row["status"] for row in report["functions"].values())
        if not counts == report["counts"] == timings[name]["counts"]:
            raise ValueError(f"{root}: {name}: counts do not match the function rows")
    return reports


def check_pair(name, old, new):
    """Require the same inputs, the same functions and the same question."""
    for side in ("base", "head"):
        for field in ("sha256", "triple", "layout", "subtargets"):
            if old[side][field] != new[side][field]:
                raise ValueError(f"{name}: {side} {field} differs")
    if old["forwardOnly"] != new["forwardOnly"]:
        raise ValueError(f"{name}: forwardOnly differs")
    if set(old["functions"]) != set(new["functions"]):
        raise ValueError(f"{name}: function sets differ")
    for function, row in old["functions"].items():
        for field in ("comparison", "direction", "conclusion"):
            if row[field] != new["functions"][function][field]:
                raise ValueError(f"{name}/{function}: {field} differs")


def describe(row):
    regions = ",".join(f"{k}:{v}" for k, v in sorted(row["regionCounts"].items()))
    return "{} basis={} scope={} regions={}".format(
        row["status"], row["basis"] or "none", row["scope"] or "none", regions or "none")


def region_results(row):
    return [(r["id"], r["status"], r["reason"], r.get("counterexample")) for r in row["regions"]]


def region_note(old, new):
    if not old["regions"] and not new["regions"]:
        return "no region in either run"
    if region_results(old) == region_results(new):
        return "region results are identical in both runs"
    return "region results differ"


def moves(old, new):
    """Name the changed basis and scope. Return an empty string if neither changed."""
    return "".join(f"; {field} {old[field] or 'none'} -> {new[field] or 'none'}"
                   for field in ("basis", "scope") if old[field] != new[field])


def gap(row):
    return row.get("reason") or "no reason recorded"


def supported(row):
    """Tell whether the basis and scope of a unified row can carry its status."""
    status = row["status"]
    if status in FUNCTION_BASES:
        return row["basis"] == FUNCTION_BASES[status] and row["scope"] == "Function"
    if status == "SLICE_PROVED":
        return row["basis"] == "region-certificate" and row["scope"] == "ValueSlice"
    return row["basis"] != "legacy-rewrite"


def explain_kept(old, new):
    """Explain a claim that has the same status in both runs."""
    moved = moves(old, new)
    if new["status"] == "SLICE_PROVED":
        return f"slice proof in both runs{moved}", "RETAINED_NEW_BASIS: compare the slice boundaries"
    theorem = new["function"]["theorem"]
    if moved:
        return f"same status with new evidence: {theorem}{moved}", "RETAINED_NEW_BASIS"
    fields = ("status", "theorem", "axioms", "inputs")
    if any(old["function"].get(f) != new["function"].get(f) for f in fields):
        return "function evidence differs", "INVESTIGATE"
    return f"same function-level claim: {theorem}", "RETAINED"


def explain_lost(old, new):
    """Explain a claim that the unified run does not make."""
    reason = region_note(old, new) + moves(old, new)
    if old["basis"] == "legacy-rewrite":
        reason = f"old status came only from the retired legacy rewrite; {reason}"
    lost = f"LOST_{CLAIMS[old['status']]}"
    if new["status"] == "REGIONS_REFUTED":
        return (f"{reason}; the local region counterexample does not refute the function",
                f"{lost}: model the slice input facts or defer")
    if new["regionCounts"].get("REGION_PROVED"):
        reason += "; a local region proof remains"
    return f"{reason}; unified gap: {gap(new)}", f"{lost}: close the gap or defer"


def explain(old, new):
    """Return (reason, action) from the recorded fields only.

    The claims of both rows decide the action. The old basis alone never means a loss.
    """
    before, after = old["status"], new["status"]
    moved = moves(old, new)
    if not supported(new):
        return f"unified basis or scope cannot support {after}{moved}", "INVESTIGATE"
    if before in CLAIMS:
        if after == before:
            return explain_kept(old, new)
        if (before, after) == ("SLICE_PROVED", "PROVED"):
            return f"function proof replaces a slice proof{moved}", "GAINED_FUNCTION_PROOF"
        if after in FUNCTION_BASES:
            return f"the runs decide different claims{moved}", "INVESTIGATE: conflicting results"
        return explain_lost(old, new)
    if after in CLAIMS:
        return f"new claim; {region_note(old, new)}{moved}", f"GAINED_{CLAIMS[after]}"
    if describe(old) == describe(new):
        if after == "NO_GMIR_CHANGE":
            return "no GMIR change in either run", "UNCHANGED: no proof claim"
        return f"no status change: {gap(new)}", "UNCHANGED: existing gap stays open"
    if before == "NO_GMIR_CHANGE":
        return (f"old no-change label replaced; {region_note(old, new)}{moved}; "
                f"unified reason: {gap(new)}", "RECLASSIFIED: no proof claim lost")
    proved = [row["regionCounts"].get("REGION_PROVED", 0) for row in (old, new)]
    if before == "UNKNOWN" and proved[1] > proved[0]:
        return (f"open region is now proved locally{moved}; function gap: {gap(new)}",
                "LOCAL_GAIN: function claim stays open")
    return f"{region_note(old, new)}{moved}; unified reason: {gap(new)}", "INVESTIGATE"


def compare(old_root, new_root):
    old, new = load(old_root), load(new_root)
    if set(old) != set(new):
        raise ValueError(f"fixture sets differ: {sorted(set(old) ^ set(new))}")
    rows = []
    for name in sorted(old):
        check_pair(name, old[name], new[name])
        for function in sorted(old[name]["functions"]):
            a, b = old[name]["functions"][function], new[name]["functions"][function]
            rows.append((a, b, (f"{name}/{function}", describe(a), describe(b), *explain(a, b))))
    return len(old), rows


def print_totals(pairs, rows):
    def show(line):
        print(line, file=sys.stderr)

    show(f"{pairs} pairs, {len(rows)} functions, input hashes match")
    totals = collections.Counter(
        (a["status"], b["status"], row[4].split(":")[0]) for a, b, row in rows)
    for (a, b, action), count in sorted(totals.items()):
        show(f"{count:5} {a} -> {b} [{action}]")
    for field in ("basis", "scope"):
        totals = collections.Counter((a[field] or "none", b[field] or "none") for a, b, _ in rows)
        for (a, b), count in sorted(totals.items()):
            show(f"{count:5} {field} {a} -> {b}")
    show(f"{sum(bool(b.get('semanticKey')) for _, b, _ in rows):5} unified rows have a semantic key")


def main():
    parser = argparse.ArgumentParser(description="Print the migration matrix of two corpus runs.")
    parser.add_argument("old", type=Path)
    parser.add_argument("unified", type=Path)
    args = parser.parse_args()
    try:
        pairs, rows = compare(args.old, args.unified)
    except (OSError, ValueError, KeyError) as error:
        print(f"compare.py: error: {error!r}", file=sys.stderr)
        return 1
    sys.stdout.reconfigure(encoding="utf-8", newline="")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("case", "old", "unified", "reason", "action"))
    writer.writerows(row for _, _, row in rows)
    print_totals(pairs, rows)
    return 0


if __name__ == "__main__":
    sys.exit(main())
