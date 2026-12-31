"""Check NaN folding and the counterexamples of real AArch64 passes."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"

for name, count, status in (
        ("combine-fminimum-fmaximum", 12, "PROVED"),
        ("combine-fminnum-fmaxnum", 12, "PROVED"),
        ("prelegalizer-combiner-select-to-fminmax", 8, "REFUTED")):
    if sys.argv[1] == "replay":
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(name, "report.json").read_bytes())["summary"]
        continue

    path = source / (name + ".mir")
    run, = [line[7:] for line in path.read_text().splitlines() if line.startswith("# RUN: ")]
    result = subprocess.run([gm, "pass", path, "--run", run, "--strict-ci", "--no-cache",
                             "--output", name], capture_output=True)
    assert result.returncode == (0 if status == "PROVED" else 4), (result.stdout, result.stderr)
    report = json.loads(result.stdout)
    assert report["counts"] == {status: count}
    rows = report["runs"][0]["functions"]
    assert len(rows) == count
    for row in rows.values():
        assert row["status"] == status and row["pairCheck"] == "pass", row
        assert row["direction"] == "new_refines_old" and row["scope"] == "Function"
        assert row["profile"] == "aarch64-fp-choice/v1" and row["environment"] == "ieee-preserve"
        assert row["theorem"] == "programVerified"
    if status == "REFUTED":
        counterexample(rows["test_v8s16"], [16] * 8, 8)
        # The four lanes are in two registers of 64 bits.
        counterexample(rows["test_v4s32"], [64] * 2, 4)
