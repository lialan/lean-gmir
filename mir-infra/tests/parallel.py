"""Function workers share local claims and produce evidence that replays serially."""
import hashlib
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
    # Fill both slots with a refutation and a proof before queuing more work.
    names = ["add_nuw_drop", "add_nuw_add", "sub_nsw_drop", "mul_nuw_drop"]
    paths = [Path("parallel-old.mir"), Path("parallel-new.mir")]
    for side, path in enumerate(paths):
        functions = {name: cases[name][side] for name in names}
        functions["repeat"] = functions["sub_nsw_drop"]
        path.write_text(legal_pairs.text(functions))
    result = run(2, 4, "diff", *paths, "--forward", "--output", output)
    report = json.loads(result.stdout)
    assert report["counts"] == {"PROVED": 4, "REFUTED": 1} and report["libraryChecks"] == 1
    rows = report["runs"][0]["functions"]
    assert rows["repeat"]["regions"][0]["claim"] == rows["sub_nsw_drop"]["regions"][0]["claim"] == "local-2-0.lean"
    assert not (output / "local-4-0.lean").exists()

    # The first failing endpoint determines the diagnostic even if both fail.
    bad = Path("parallel-bad.mir")
    bad.write_text("---\ninvalidField: 1\n...\n")
    for left, side in ((paths[0], "new"), (bad, "old")):
        args = ["diff", left, bad, "--diff-only", "--output"]
        serial = run(1, 2, *args, f"serial-{side}")
        parallel = run(4, 2, *args, f"parallel-{side}")
        assert serial.stderr == parallel.stderr
        assert f"[LLVM_YAML_INPUT] {side}".encode() in serial.stderr
else:
    replay = ["replay", "--strict", "--evidence", output]
    report = json.loads(run(1, 0, *replay, "--no-cache").stdout)
    assert report["status"] == "ACCEPTED" and report["libraryChecks"] == 1
    # A changed model.json does not agree with the report. If both agree, the evidence is from another revision.
    model, saved = output / "model.json", output / "report.json"
    texts = model.read_bytes(), saved.read_bytes()
    changed = texts[0].replace(b'"mir-infra/lean_bridge.py":"', b'"mir-infra/lean_bridge.py":"0', 1)
    digests = [hashlib.sha256(text.rstrip(b"\n")).hexdigest().encode() for text in (texts[0], changed)]
    assert changed != texts[0] and texts[1].count(digests[0]) == 1
    try:
        model.write_bytes(changed)
        assert b"mismatched model.json" in run(1, 2, *replay).stderr
        saved.write_bytes(texts[1].replace(*digests))
        assert b"another revision of lean-gmir: make the evidence again" in run(1, 2, *replay).stderr
    finally:
        model.write_bytes(texts[0])
        saved.write_bytes(texts[1])
    # The capture names the build of mir-llc.
    capture = output / "input.run"
    data = capture.read_bytes()
    start = data.index(b'"compiler":"') + len(b'"compiler":"')
    try:
        changed = data[:start] + (b"1" if data[start:start + 1] == b"0" else b"0") + data[start + 1:]
        capture.write_bytes(changed)
        assert b"trailer mismatch" in run(1, 2, *replay).stderr
        # Recompute the trailer so replay reaches the compiler identity check.
        trailer = data.rindex(b'{"digest":"') - 4
        digest = hashlib.sha256(data[:trailer]).hexdigest().encode()
        updated = hashlib.sha256(changed[:trailer]).hexdigest().encode()
        capture.write_bytes(changed[:trailer] + data[trailer:].replace(digest, updated))
        stderr = run(1, 2, *replay).stderr
        assert b"CAPTURE_MISMATCH" in stderr and b"another build of mir-llc: make the evidence again" in stderr, stderr
    finally:
        capture.write_bytes(data)
    claim = output / "claim-1.lean"
    original = claim.read_bytes()
    try:
        claim.write_bytes(original + b"\n#check missingTheorem\n")
        assert b"claim rejected" in run(4, 2, *replay).stderr
    finally:
        claim.write_bytes(original)
