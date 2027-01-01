"""Check native equivalence, batch accounting and search-free replay."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

examples = Path(__file__).resolve().parents[2] / "examples"
gmir = Path(".lake/build/bin/gmir").resolve()
env = os.environ.copy()
env.pop("GMIR_MIR_ENGINE", None)
directory = Path("batch")
drop = examples / "drop-nuw.mir"


def run(*args, code=0, jobs=2):
    p = subprocess.run([gmir, *args], capture_output=True, text=True, env=dict(env, GMIR_JOBS=str(jobs)))
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    return p


if sys.argv[1] == "prove":
    Path("invalid.mir").write_text("missing\n")
    result = run("verify", "invalid.mir", examples / "add-zero.mir", drop, drop,
                 examples / "nan.mir", "--equiv", "--explain", "--strict-ci",
                 "--output", directory, code=2)
    report = json.loads(result.stdout)
    assert Path(report.pop("output")) == directory.resolve()
    assert report == json.loads((directory / "report.json").read_bytes())
    assert report["libraryChecks"] == 1
    counts = report["summary"]
    assert counts["verdict"] == "INVALID_INPUT" and counts["invalid"] == 1
    assert counts["discovered"] == 5 and counts["attempted"] == 4 and counts["coverage"] == 0.8
    assert counts["refuted"] == 3 and counts["proven"] == 1
    bad, same, less, again, nan = report["results"]
    assert bad["explain"][0]["stage"] == "decode" and "certificate" not in bad
    assert same["forward"]["status"] == same["reverse"]["status"] == same["status"] == "PROVED"
    assert less == again and len(list(directory.glob("*.gmir"))) == 3
    assert less["forward"]["status"] == "PROVED" and less["reverse"]["status"] == "REFUTED"
    # Only the largest input overflows.
    assert less["reverse"]["witness"] == [[255], [[0, None]]]
    assert less["status"] == "REFUTED" and less["replay"] == "ACCEPTED"
    assert nan["forward"]["status"] == "UNKNOWN" and nan["reverse"]["status"] == "REFUTED"
    assert "replay" not in nan["forward"] and nan["reverse"]["replay"] == "ACCEPTED"
else:
    report = directory / "report.json"
    request = directory / "request.json"
    original = report.read_bytes()
    index = request.read_bytes()
    rows = json.loads(original)["results"]
    Path("invalid.mir").unlink()
    args = ("replay", "--strict", "--evidence", directory)
    result = json.loads(run(*args, jobs=1).stdout)
    assert json.loads(run(*args).stdout) == result
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"] == json.loads(original)["summary"]

    source = directory / rows[0]["rewrite"]
    text = source.read_bytes()
    try:
        source.write_bytes(text + b" ")
        assert "rewrite digest mismatch" in run(*args, code=2).stderr
    finally:
        source.write_bytes(text)
    # A valid digest cannot turn an unchecked direction into a proof.
    forged = original.replace(b'"status":"UNKNOWN"', b'"status":"PROVED"', 1)
    assert forged != original
    try:
        report.write_bytes(forged)
        assert "report digest mismatch" in run(*args, code=2).stderr
        false_trace = original.replace(b'"outcome":"PROVED"', b'"outcome":"REFUTED"', 1)
        assert false_trace != original
        for changed in (forged, false_trace):
            report.write_bytes(changed)
            request.write_bytes(index.replace(hashlib.sha256(original).hexdigest().encode(),
                                              hashlib.sha256(changed).hexdigest().encode()))
            rejected = run(*args, code=2)
            assert "mismatched report.json" in rejected.stderr, rejected.stderr
    finally:
        report.write_bytes(original)
        request.write_bytes(index)

    def check_rejection(reason):
        serial = run(*args, code=2, jobs=1)
        parallel = run(*args, code=2, jobs=2)
        assert reason in serial.stderr, serial.stderr
        assert reason in parallel.stderr, parallel.stderr

    # The first successful forward check can hand its reverse check to
    # a worker. A failure there must still reject the entire batch.
    first = directory / rows[1]["certificate"]
    original_cert = first.read_bytes()
    mismatch = "rewrite binding, source or model mismatch"
    try:
        for key, value, reason in (("rewriteHash", "0" * 64, mismatch),
                                   ("binding", {}, mismatch),
                                   ("claim", "theorem bogus : False := by trivial", "rewrite claim rejected")):
            altered = json.loads(original_cert)
            altered["reverse"][key] = value
            first.write_text(json.dumps(altered, ensure_ascii=False, separators=(",", ":")) + "\n")
            check_rejection(reason)
    finally:
        first.write_bytes(original_cert)
    cert = directory / rows[2]["certificate"]
    # A worker validates this certificate after the first successful proof.
    data = cert.read_bytes()
    try:
        cert.write_bytes(b"[]")
        check_rejection("missing rewrite proof")
    finally:
        cert.write_bytes(data)
    result = json.loads(run("replay", "--strict", "--rewrite", drop, cert).stdout)
    assert result["replay"] == "ACCEPTED" and result["status"] == "REFUTED"
    assert result["reverse"]["direction"] == "old_refines_new"
    assert result["forward"]["direction"] == "new_refines_old"
    saved = json.loads(cert.read_bytes())
    saved["forward"] = saved["reverse"]
    forged = Path("wrong-direction.gmir")
    forged.write_text(json.dumps(saved, sort_keys=True, separators=(",", ":")) + "\n")
    assert "REPLAY_REJECTED" in run("replay", "--strict", forged, code=2).stderr
