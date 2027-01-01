"""Check the signed and unsigned conversion legalizers on both pinned GPU runs."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel"


def check(op, report, proven, unsupported):
    assert report["summary"]["proven"] == proven, report["summary"]
    assert report["summary"]["unsupported"] == unsupported
    assert report["summary"]["discovered"] == proven + unsupported
    assert len(report["runs"]) == 2
    for run in report["runs"]:
        rows = run["functions"]
        assert len(rows) * 2 == report["summary"]["discovered"]
        for name, row in rows.items():
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            if row["status"] == "UNSUPPORTED":
                assert row["reason"]
                continue
            assert row["scope"] == "Function" and row["theorem"] == "programVerified"
            assert row["status"] == "PROVED", row
            if name == f"test_{op}_v2s16_to_v2s64":
                # Packing makes the result depend on both physical input lanes.
                assert row["entryPolicy"] == "gmir-entry-v2" and row["widths"] == [16, 16]
                assert row["entry"] == [["VGPR0[0:2xi16]", 0], ["VGPR0[1:2xi16]", 1]]
        shapes = (("s16_to_s1", "s16_to_s64", "v2s16_to_v2s64") if op.startswith("fp")
                  else ("s1_to_s16", "s1_to_s32", "s1_to_s64"))
        for shape in shapes:
            assert rows[f"test_{op}_{shape}"]["status"] == "PROVED"
        assert rows[f"test_{op}_v2s32_to_v2s32"]["status"] == "PROVED"


for op, proven, unsupported in (("sitofp", 36, 0), ("uitofp", 34, 0), ("fptosi", 42, 4), ("fptoui", 42, 4)):
    if sys.argv[1] == "prove":
        result = subprocess.run([gm, "pass", source / f"legalize-{op}.mir", "--forward",
                                 "--strict-ci", "--no-cache", "--output", op], capture_output=True)
        assert result.returncode == (6 if unsupported else 0), (result.stdout, result.stderr)
        check(op, json.loads(result.stdout), proven, unsupported)
    else:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", op]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(op, "report.json").read_bytes())["summary"]
