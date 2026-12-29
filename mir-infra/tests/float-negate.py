"""Check signed zero after folding a negation into a flagged operation."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_cases
import region_fixtures

gm = ".lake/build/bin/gmir"
source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/combine-foldable-fneg.mir"


def verify(directory, *args):
    result = subprocess.run([gm, *args, "--forward", "--strict-ci", "--no-cache",
                             "--output", directory], capture_output=True)
    assert result.returncode == 4, (result.stdout, result.stderr)
    return json.loads(result.stdout)["runs"]


def check_pass():
    runs = verify("negate", "pass", source)
    assert len(runs) == 2
    one, minus = 0x3f800000, 0xbf800000
    for index, run in enumerate(runs):
        rows = run["functions"]
        assert len(rows) == 27
        for name, values in (("test_fadd", [one, minus]), ("test_fsub", [one, one]),
                             ("test_fma", [one, one, minus])):
            row = rows[name]
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            assert row["status"] == "REFUTED" and row["scope"] == "Function", row
            assert row["theorem"] == "programVerified" and row["environment"] == "ieee-preserve"
            claim = Path("negate", f"run-{index}", row["claim"]).read_text()
            assert "def regs := entries" in claim and "find?" not in claim
            inputs, (old, new) = row["witness"]
            assert [x[1][1] for x in inputs] == values
            assert old == ["returns", "fallthrough", [1 << 31]] and new == ["returns", "fallthrough", [0]]
        # The flags on the intermediate product of a non-fused MAD are unresolved.
        assert rows["test_fmad"]["status"] == "UNSUPPORTED"
        # The s16 source of the extension does not specify half or bfloat.
        assert rows["test_fpext"]["status"] == "UNSUPPORTED"
        assert rows["test_fpext"]["reason"] == "requires typed floating-point operand"


def check_formats():
    paths = []
    for i, flag in enumerate(("", "nsz ")):
        bodies = {}
        for ty in ("bf16", "s16"):
            bodies[ty] = float_cases.narrow(ty, f"%2:_({ty}) = {flag}G_FNEG %1", result="%2")
        bodies["s64"] = ["%0:_(s64) = COPY $vgpr0_vgpr1", f"%1:_(s64) = {flag}G_FNEG %0",
                         "$vgpr0_vgpr1 = COPY %1(s64)"]
        path = Path(f"formats-{i}.mir")
        path.write_text(float_cases.declared(region_fixtures.module(bodies)))
        paths.append(path)
    run, = verify("negate-formats", "diff", *paths)
    rows = run["functions"]
    for ty in ("bf16", "s16"):
        assert rows[ty]["status"] == "UNSUPPORTED" and "IEEE" in rows[ty]["reason"], rows[ty]
    assert rows["s64"]["status"] == "REFUTED", rows["s64"]
    assert [e[2] for e in rows["s64"]["witness"][1]] == [[1 << 63], [0]]


if sys.argv[1] == "prove":
    check_formats()
    check_pass()
else:
    for directory in ("negate-formats", "negate"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(directory, "report.json").read_bytes())["summary"]

    # A forged assignment must fail even with a matching claim and digest.
    report = Path("negate-formats/report.json")
    original = report.read_bytes()
    data = json.loads(original)
    row = data["runs"][0]["functions"]["s64"]
    path = report.parent / row["claim"]
    source = path.read_text()
    forged = source.replace("(64,1048576,0)", "(64,1048576,1)")
    assert source != forged
    row["witness"][0][0][1][1] = 1
    row["digest"] = hashlib.sha256(forged.encode()).hexdigest()
    try:
        path.write_text(forged)
        report.write_text(json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n")
        result = subprocess.run([gm, "replay", "--strict", "--evidence", report.parent], capture_output=True)
        assert result.returncode == 2 and b"claim rejected" in result.stderr, result.stderr
    finally:
        path.write_text(source)
        report.write_bytes(original)
