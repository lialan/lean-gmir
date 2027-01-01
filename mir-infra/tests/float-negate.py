"""Check signed zero after folding a negation into a flagged operation."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tests"))
import float_cases
import region_fixtures

gm = ".lake/build/bin/gmir"
source = root / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/combine-foldable-fneg.mir"


def verify(directory, *args, codes=(4,)):
    result = subprocess.run([gm, *args, "--forward", "--strict-ci", "--no-cache",
                             "--output", directory], capture_output=True)
    assert result.returncode in codes, (result.stdout, result.stderr)
    return json.loads(result.stdout)["runs"]


def check_pass():
    # No function has a verdict. A slow computer can also stop a proof at its time limit.
    runs = verify("negate", "pass", source, codes=(5, 9))
    assert len(runs) == 2
    for run in runs:
        rows = run["functions"]
        assert len(rows) == 27
        # The two sides differ only in the sign of a zero result of an operation with nsz. LLVM permits each sign there, so
        # this is no counterexample. The tool has no proof for the folded negation.
        for name in ("test_fadd", "test_fsub", "test_fma"):
            row = rows[name]
            assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"
            assert row["status"] == "UNKNOWN" and row["environment"] == "ieee-preserve", row
            assert "that is independent of the sign of a zero result with nsz: G_F" in row["reason"], row
        # The flags on the intermediate product of a non-fused MAD are unresolved.
        assert rows["test_fmad"]["status"] == "UNSUPPORTED"
        # The s16 source of the extension has the format IEEE half. The tool has no proof for the folded negation.
        assert rows["test_fpext"]["status"] == "UNKNOWN", rows["test_fpext"]
        assert rows["test_fpext"]["reason"] == "kernel did not discharge the complete claim", rows["test_fpext"]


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
    assert rows["bf16"]["status"] == "UNSUPPORTED" and "IEEE" in rows["bf16"]["reason"], rows["bf16"]
    # Only the sign of a zero can change. An operation on s16 has the format IEEE half.
    for ty, width in (("s16", 16), ("s64", 64)):
        pair, = counterexample(rows[ty], [max(width, 32)], 1)
        assert sorted(pair) == [0, 1 << (width - 1)], rows[ty]


if sys.argv[1] == "prove":
    check_formats()
    check_pass()
else:
    for directory in ("negate-formats", "negate"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", directory]))
        # "negate" has no claim with a verdict, so its replay does not check the library.
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == (directory == "negate-formats")
        assert result["summary"] == json.loads(Path(directory, "report.json").read_bytes())["summary"]

    # A forged assignment must fail even with a matching claim and digest. One is not a zero.
    report = Path("negate-formats/report.json")
    original = report.read_bytes()
    data = json.loads(original)
    row = data["runs"][0]["functions"]["s64"]
    path = report.parent / row["claim"]
    source = path.read_text()
    register = row["witness"][0][0][1]
    forged = source.replace(f"(64,1048576,{register[1]})", "(64,1048576,1)")
    assert source != forged
    register[1] = 1
    row["digest"] = hashlib.sha256(forged.encode()).hexdigest()
    try:
        path.write_text(forged)
        report.write_text(json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n")
        result = subprocess.run([gm, "replay", "--strict", "--evidence", report.parent], capture_output=True)
        assert result.returncode == 2 and b"claim rejected" in result.stderr, result.stderr
    finally:
        path.write_text(source)
        report.write_bytes(original)
