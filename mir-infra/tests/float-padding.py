"""Check every physical lane when legalization pads three half additions."""
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
gm = ".lake/build/bin/gmir"
directory = Path("fp-padding")
source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/legalize-fadd.mir"

if sys.argv[1] == "prove":
    result = subprocess.run([gm, "pass", source, "--forward", "--strict-ci", "--no-cache",
                             "--output", directory], capture_output=True)
    assert result.returncode == 6, (result.stdout, result.stderr)
    report = json.loads(result.stdout)
    assert len(report["runs"]) == 6 and report["summary"]["discovered"] == 78
    outputs = [[16, 1048576 + i] for i in range(6)]
    for run in report["runs"][1:]:
        folder = directory / run["directory"]
        for shape in ("v3f16", "v4f16"):
            row = run["functions"]["test_fadd_" + shape]
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            assert row["status"] == "PROVED" and row["scope"] == "Function", row
        row = run["functions"]["test_fadd_v3f16"]
        binding = json.loads((folder / f"binding-{row['index']}.json").read_bytes())
        old, new = binding["effects"]
        assert old["observations"] == new["observations"] == outputs
        assert binding["widths"] == [16] * 12
        claim = (folder / row["claim"]).read_text()
        if run == report["runs"][-1]:
            assert "entryPolicy" not in row
            assert "FPConvert.pick_output 16 1048579" in claim
        else:
            assert row["entryPolicy"] == "gmir-entry-v2"
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"] == json.loads((directory / "report.json").read_bytes())["summary"]
