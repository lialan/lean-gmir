"""Reproduce both historical target selections after exact scalar replay."""
import argparse
import subprocess
import sys

from catalog import CONSUMER, PIN, TOOL, pinned
from coverage_report import OUT, publish, report
from recipe_emit import check_catalog
from worker import require

sys.path.insert(0, str(TOOL))
from girs import emit, known, targets


def render(db, profiles):
    require(set(profiles) == set(targets.TARGETS), "missing target profile")
    for name, profile in profiles.items():
        require(name == profile["target"], "wrong target")
        order = known.validate_profile(db, profile, targets.get(name))
        require(len(order) == profile["summary"]["emitted"], "wrong selection count")
    td, inc, info = emit.emit(db, profiles)
    require(info["rules"] == 34 and info["records"] == 99, "ordinary emission count")
    for name, p in profiles.items():
        require(info["targets"][name] == dict(rules=len(p["baseline"]["order"]),
                records=p["emitted_records"]), "missing matcher variant")
    return td, inc


def check(refresh=False):
    OUT.mkdir(exist_ok=True)
    inventory = report(check=not refresh)
    db = pinned(TOOL / "rules.json")
    profiles = {t: pinned(TOOL / "targets" / (t + ".json")) for t in targets.TARGETS}
    td, inc = render(db, profiles)
    for name, data in [("td/GISynthCombines.td", td),
                       ("include/GISelEGraphSynth/GISynthGeneratedPredicates.inc", inc)]:
        expected = subprocess.check_output(["git", "-C", CONSUMER, "show", PIN + ":" + name])
        require(expected == data.encode() == (CONSUMER/name).read_bytes(), "ordinary emission " + name)
    check_catalog(db)
    if refresh:
        publish(inventory)
    print("34 historical ordinary rules and 99 matcher records match after scalar replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--refresh", action="store_true")
    check(parser.parse_args().refresh)
