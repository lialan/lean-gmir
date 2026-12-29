"""Check independent undef lanes and observable extension bits after legalization."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel"


def check_lanes(directory, row, paired):
    binding = json.loads((directory / f"binding-{row['index']}.json").read_bytes())
    old, new = binding["effects"]
    assert len(old["observations"]) == len(new["observations"]) == 3
    assert sum(i[3] == "G_IMPLICIT_DEF" for i in old["insts"]) == 3
    assert sum(i[3] == "G_ANYEXT" for i in old["insts"]) == 3
    claim = (directory / row["claim"]).read_text()
    assert "theorem link : planRule" in claim and "ChoicesSim.planned" in claim
    assert claim.count("some (.anyext v w") == 3
    if paired:
        assert binding["fixChoices"] == "paired"
        # The fourth target lane is padding. It still needs its own choice.
        assert binding["dag"]["inputs"] == [16] * 4
        assert len({i[2] for i in new["insts"] if i[3] == "G_IMPLICIT_DEF"}) == 4
        assert claim.count(".pick 16 ") == 7
    else:
        assert binding["fixChoices"] == "zero" and binding["fixExtensions"] == "return"
        assert binding["dag"]["inputs"] == []
        assert "some (.pick w d (.lit 0))" in claim


def prove(op):
    result = subprocess.run([gm, "pass", source / f"legalize-{op}.mir", "--forward",
                             "--strict-ci", "--output", op], capture_output=True)
    assert result.returncode == 6, (result.stdout, result.stderr)
    report = json.loads(result.stdout)
    assert report["counts"] == {"PROVED": 55, "UNSUPPORTED": 5}
    assert len(report["runs"]) == 5
    for index, run in enumerate(report["runs"]):
        rows = run["functions"]
        assert len(rows) == 12
        for name, row in rows.items():
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            if name == f"test_{op}_f64":
                # Only VGPR0 is live on entry, but the COPY reads VGPR0_VGPR1.
                assert row["status"] == "UNSUPPORTED" and row["reason"] == "unbound GPU register"
                continue
            assert row["scope"] == "Function" and row["status"] == "PROVED", row
            assert row["theorem"] == "programVerified"
        check_lanes(Path(op) / f"run-{index}", rows[f"test_{op}_v3f16"], index >= 2)


def reject_missing_coin():
    directory = Path("fneg/run-2")
    row = json.loads((directory / "report.json").read_bytes())["runs"][0]["functions"]["test_fneg_v3f16"]
    path = directory / f"binding-{row['index']}.json"
    original = path.read_bytes()
    binding = json.loads(original)
    assert binding["dag"]["inputs"].pop() == 16
    try:
        path.write_text(json.dumps(binding, separators=(",", ":"), sort_keys=True) + "\n")
        bad = subprocess.run([gm, "replay", "--strict", "--evidence", directory],
                             text=True, capture_output=True)
        assert bad.returncode and f"mismatched {path.name}" in bad.stderr, bad
    finally:
        path.write_bytes(original)


if sys.argv[1] == "prove":
    for op in ("fabs", "fneg"):
        prove(op)
else:
    reject_missing_coin()
    for op in ("fabs", "fneg"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", op]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"]["proven"] == 55 and result["summary"]["unsupported"] == 5
