"""Check both AMDGPU register bank passes on a pinned LLVM test."""
import json
from pathlib import Path
import subprocess
import sys

source = (Path(__file__).resolve().parents[2] /
          ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel/regbankselect-smin.mir")
evidence = Path("regbank-smin")


def run(*args, code=0):
    result = subprocess.run([".lake/build/bin/gmir", *args], capture_output=True)
    assert result.returncode == code, (result.returncode, result.stdout, result.stderr)
    return json.loads(result.stdout)


if sys.argv[1] == "prove":
    report = run("pass", source, "--strict-ci", "--no-cache", "--output", evidence, code=6)
    assert report["counts"] == {"PROVED": 21, "UNKNOWN": 1}
    pipeline, = report["runs"]
    functions = pipeline["functions"]
    pairs = json.loads((evidence / "machine.json").read_bytes())["pairs"]
    assert len(functions) == len(pairs) == 22
    for index, pair in enumerate(pairs):
        name = pair["fn"]
        if index % 2:
            assert pair["id"] == "amdgpu-reg-bank-legalize" and pairs[index - 1]["fn"] == name
            name += "@amdgpu-reg-bank-legalize#0"
        else:
            assert pair["id"] == "amdgpu-reg-bank-select"
        row = functions[name]
        assert row["index"] == index and row["pairCheck"] == "pass"
        assert row["direction"] == "new_refines_old"
        if name == "smin_v2s16_ss@amdgpu-reg-bank-legalize#0":
            # Packing the lanes for the scalar shifts propagates low-lane
            # poison into the high lane, but the entry contract excludes a
            # poison live-in. The proof tactic does not close this minimum.
            assert row["status"] == "UNKNOWN" and "witness" not in row, row
            assert row["reason"] == "kernel did not discharge the complete claim"
        else:
            assert row["scope"] == "Function" and row["theorem"] == "programVerified"
            assert row["status"] == "PROVED" and row["basis"] == "function-theorem"
else:
    result = run("replay", "--strict", "--evidence", evidence)
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"]["proven"] == 21 and result["summary"]["unknown"] == 1
