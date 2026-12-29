"""Check the entire packed return after narrowing a logical right shift."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel"
name = "s16_trunc_s64_lshr_16"


def check(report, status):
    run, = report["runs"]
    row = run["functions"][name]
    assert row["status"] == status and row["scope"] == "Function", row
    assert row["theorem"] == "programVerified" and row["direction"] == "new_refines_old"
    return row


if sys.argv[1] == "prove":
    out = Path("trunc-shift")
    report = json.loads(subprocess.check_output(
        [gm, "pass", source / "combine-trunc-shift.mir", "--forward", "--strict-ci", "--output", out]))
    assert report["counts"] == {"PROVED": 4}
    row = check(report, "PROVED")
    assert row["regions"][0]["status"] == "REGION_PROVED"
    # Keep the narrowed shift intact and change only the upper half of the result.
    paths = [Path("shift-old.mir"), Path("shift-new.mir")]
    for path, side in zip(paths, ("old.mir", "new.mir")):
        header, *parts = (out / side).read_text().split("\n---\n")
        body, = [part for part in parts if part.splitlines()[0].split() == ["name:", name]]
        if side == "new.mir":
            assert body.count("G_CONSTANT i16 55") == 1
            body = body.replace("G_CONSTANT i16 55", "G_CONSTANT i16 54")
        path.write_text(header + "\n---\n" + body)
    trial = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", "shift-negative"],
                           stdout=subprocess.PIPE)
    assert trial.returncode == 4, trial.stdout
    row = check(json.loads(trial.stdout), "REFUTED")
    (old, new), = row["witness"][1]
    assert old ^ new == 1 << 16
else:
    for path in ("trunc-shift", "shift-negative"):
        replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", path]))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
