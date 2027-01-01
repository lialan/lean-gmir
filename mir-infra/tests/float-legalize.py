"""Check the signed and unsigned conversion legalizers on both pinned GPU runs."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel"


def check(op, report, proven, unknown, unsupported):
    assert report["summary"]["proven"] == proven
    # A proof that ends at the time limit is TIMEOUT, not UNKNOWN. The speed of the computer decides between the two.
    assert report["summary"]["unknown"] + report["summary"].get("timeout", 0) == unknown, report["summary"]
    assert report["summary"]["unsupported"] == unsupported
    assert report["summary"]["discovered"] == proven + unknown + unsupported
    assert len(report["runs"]) == 2
    for run in report["runs"]:
        rows = run["functions"]
        assert len(rows) * 2 == report["summary"]["discovered"]
        for name, row in rows.items():
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            if row["status"] == "UNSUPPORTED":
                assert row["reason"]
                continue
            if row["status"] in ("UNKNOWN", "TIMEOUT"):
                # The new function makes the two words of a 64-bit integer with FMA and joins them, or it converts
                # the words or the normalized value of such an integer.
                reason = "did not discharge" if row["status"] == "UNKNOWN" else "time limit of a Lean process"
                wide = name.endswith(("s64", "s33")) if op.startswith("fp") else "s64_to_" in name or "s33_to_" in name
                assert wide and reason in row["reason"] and "claim" not in row, row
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


for op, proven, unknown, unsupported in (("sitofp", 26, 10, 0), ("uitofp", 24, 10, 0),
                                         ("fptosi", 34, 8, 4), ("fptoui", 34, 8, 4)):
    if sys.argv[1] == "prove":
        result = subprocess.run([gm, "pass", source / f"legalize-{op}.mir", "--forward",
                                 "--strict-ci", "--no-cache", "--output", op], capture_output=True)
        assert result.returncode == 6, (result.stdout, result.stderr)
        check(op, json.loads(result.stdout), proven, unknown, unsupported)
    else:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", op]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(op, "report.json").read_bytes())["summary"]
