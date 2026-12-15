"""Read-only replay for the pinned consumer's --lean CLI paths."""
import argparse
from pathlib import Path

from candidates import report as candidates
from catalog import TOOL, pinned
from joint_check import reconstruct
from coverage_report import report as inventory
from worker import require


def recheck(command, path):
    path = path.resolve()
    if command == "recheck":
        paths = [TOOL / "rules.json"]
    else:
        paths = [TOOL / "joint/rules.json", TOOL / "joint/candidates.json"]
    require(path in paths, "unsupported catalog for Lean replay")
    if command == "joint-recheck":
        for rule in pinned(path)["rules"]:
            reconstruct(rule)
    # Inventory replay re-reads the pinned bytes and checks all ordinary
    # and joint registry statements, including every selected DNF branch.
    inventory(check=True)
    if path == TOOL / "joint/candidates.json":
        candidates(recheck=True)
    print("Lean replay passed for", path.name, "under pure-stable-scalar-v1")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("recheck", "joint-recheck"))
    parser.add_argument("path", type=Path)
    args = parser.parse_args()
    recheck(args.command, args.path)
