"""Exercise lane choices and poison through the pinned LLVM legalizer."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
evidence = Path("shuffle-pass")
if sys.argv[1] == "prove":
    test = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen"
    source = test / "AMDGPU/GlobalISel/legalize-shuffle-vector.mir"
    run = subprocess.run([gm, "pass", source, "--pass", "legalizer", "--strict-ci",
                          "--output", evidence], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    report = json.loads(run.stdout)
    assert report["counts"] == {"PROVED": 10, "REFUTED": 3}
    rows = report["runs"][0]["functions"]
    assert len(rows) == 13
    assert all(row["scope"] == "Function" and row["direction"] == "new_refines_old"
               for row in rows.values())
    holes = rows["shufflevector_v2s32_undef_undef"]
    assert holes["status"] == "PROVED" and holes["composition"] == "choice-value"
    assert (evidence / holes["claim"]).read_text().count(".pick 32 ") == 2
    for name, slot in (("v2s16_0_1", 1), ("v2s16_1_0", 0), ("v3s16_2_0", 0)):
        row = rows["shufflevector_" + name]
        assert row["status"] == "REFUTED"
        inputs, outputs = row["witness"]
        assert inputs[0] is None and inputs[1:] == [0] * (len(inputs) - 1)
        assert outputs[slot] == [0, None]
else:
    cmd = [gm, "replay", "--strict", "--evidence", evidence]
    replay = json.loads(subprocess.check_output(cmd))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    path = evidence / "report.json"
    report = json.loads(path.read_text())
    row = report["runs"][0]["functions"]["shufflevector_v2s16_0_1"]
    row["witness"][0][0] = 0
    path.write_text(json.dumps(report))
    bad = subprocess.run(cmd, capture_output=True)
    assert bad.returncode and b"mismatch" in bad.stderr, bad
