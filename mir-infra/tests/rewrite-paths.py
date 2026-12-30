"""Compare the two paths of gmir verify on rewrite files. This is a measurement and no test suite.

    python3 -B mir-infra/tests/rewrite-paths.py [--equiv] [FILE...]
    sh mir-infra/tests/isolated.sh DIRECTORY rewrite-paths

The default is each examples/*.mir. The first columns are the file, the status of the rewrite path and the status of
the function path. The last column is "equal", "gain" (only the function path has a verdict), "loss" (only the
rewrite path has a verdict), "open" (no path has a verdict), "outside" (the functions cannot state the file),
"ERROR" (the driver has a defect) or "CONFLICT". The exit status is 1 for the last two. One of two opposite verdicts is
wrong, and the driver gives such a row the status TOOL_ERROR."""
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
VERDICTS = ("PROVED", "REFUTED")


def compare(old, new):
    if "TOOL_ERROR" in (old["status"], new["status"]):
        return "ERROR"
    if new.get("declined"):
        return "outside"
    before, after = old["status"], new["status"]
    if before in VERDICTS and after in VERDICTS:
        return "equal" if before == after else "CONFLICT"
    return "loss" if before in VERDICTS else "gain" if after in VERDICTS else "open"


def main(arguments):
    equiv = ["--equiv"] if "--equiv" in arguments else []
    files = [x for x in arguments if x != "--equiv"] or sorted(map(str, (ROOT / "examples").glob("*.mir")))
    with tempfile.TemporaryDirectory() as work:
        p = subprocess.run([Path(".lake/build/bin/gmir").resolve(), "verify", *files, *equiv, "--output", Path(work, "paths")],
                           stdout=subprocess.PIPE, text=True, env=os.environ | {"GMIR_FUNCTION_FIRST": "1"})
    if not p.stdout:
        sys.exit(f"gmir verify gave no report, exit status {p.returncode}")
    counts = Counter()
    for row in json.loads(p.stdout)["results"]:
        name = Path(row["file"]).name
        if "paths" not in row:
            # The reader rejected the file before a path was selected.
            counts["invalid"] += 1
            print(name, row["status"], "-", "invalid", row["reason"], sep="\t")
            continue
        old, new = row["paths"]["rewrite"], row["paths"]["function"]
        for side in ("forward.", "reverse.") if equiv and "forward.status" in old else ("",):
            # A file that the rewrite path rejects has one status for both directions.
            left = {"status": old.get(side + "status", old["status"])}
            right = {"status": new.get(side + "status", new["status"]),
                     "declined": new.get(side + "declined", new.get("declined"))}
            result = compare(left, right)
            counts[result] += 1
            why = new.get(side + "reason", "") if result in ("loss", "open", "outside", "ERROR") else ""
            print(name + (f" {side[:-1]}" if side else ""), left["status"], right["status"], result, why, sep="\t")
    print(*(f"{name}: {count}" for name, count in sorted(counts.items())), sep=", ")
    return int(counts["CONFLICT"] + counts["ERROR"] > 0)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
