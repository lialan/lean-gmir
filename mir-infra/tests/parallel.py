"""Function workers share local claims and produce evidence that replays serially."""
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests"))
import flag_cases
import legal_pairs

gm = ".lake/build/bin/gmir"
output = Path("parallel")


def run(jobs, code, *args):
    result = subprocess.run([gm, *args], env=dict(os.environ, GMIR_JOBS=str(jobs)), capture_output=True)
    assert result.returncode == code, (result.returncode, result.stdout, result.stderr)
    return result


if sys.argv[1] == "prove":
    cases = flag_cases.build()
    names = ["add_nuw_drop", "sub_nsw_drop", "add_nuw_add"]
    paths = [Path("parallel-old.mir"), Path("parallel-new.mir")]
    for side, path in enumerate(paths):
        functions = {name: cases[name][side] for name in names}
        functions["repeat"] = functions["sub_nsw_drop"]
        path.write_text(legal_pairs.text(functions))
    result = run(4, 4, "diff", *paths, "--forward", "--output", output)
    report = json.loads(result.stdout)
    assert report["counts"] == {"PROVED": 3, "REFUTED": 1} and report["libraryChecks"] == 1
    rows = report["runs"][0]["functions"]
    assert rows["repeat"]["regions"][0]["claim"] == rows["sub_nsw_drop"]["regions"][0]["claim"] == "local-1-0.lean"
    assert not (output / "local-3-0.lean").exists()
else:
    replay = ["replay", "--strict", "--evidence", output]
    report = json.loads(run(1, 0, *replay, "--no-cache").stdout)
    assert report["status"] == "ACCEPTED" and report["libraryChecks"] == 1
    claim = output / "claim-2.lean"
    original = claim.read_bytes()
    try:
        claim.write_bytes(original + b"\n#check missingTheorem\n")
        assert b"claim rejected" in run(4, 2, *replay).stderr
    finally:
        claim.write_bytes(original)
