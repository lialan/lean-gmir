"""Check AMDGPU ldexp legalization, choice padding and FP mode guards."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/llvm.ldexp.ll"
evidence = Path("ldexp-pass")
negative = Path("ldexp-wrong")


def check_pass(report):
    assert report["counts"] == {"PROVED": 15}
    run, = report["runs"]
    assert len(run["unchangedFunctions"]) == 6
    assert len(run["functions"]) == 15
    for name, row in run["functions"].items():
        assert row["status"] == "PROVED" and row["scope"] == "Function"
        assert row["direction"] == "new_refines_old" and row["pairCheck"] == "pass"
        claim = (evidence / row["claim"]).read_text()
        assert "theorem programVerified" in claim and ".ldexp " in claim
        if name.startswith("test_ldexp_v3f16_"):
            assert "ChoicesSim.planned" in claim and "some (.pick " in claim


def check_diff(mode, path, code):
    before = Path("ldexp-before.mir")
    after = Path("ldexp-after.mir")
    before.write_text("""--- |
  target triple = "amdgpu11.00"
  define void @scale() { ret void }
...
---
name: scale
machineFunctionInfo:
  mode:
    ieee: true
body: |
  bb.0:
    liveins: $vgpr0
    %0:_(f32) = COPY $vgpr0
    %1:_(i32) = G_CONSTANT i32 1
    %2:_(f32) = G_FLDEXP %0, %1
    $vgpr0 = COPY %2
    SI_RETURN implicit $vgpr0
...
""")
    after.write_text(before.read_text().replace("i32 1", "i32 0").replace("ieee: true", mode))
    result = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci",
                             "--output", path], stdout=subprocess.PIPE)
    assert result.returncode == code, result.stdout
    row = json.loads(result.stdout)["runs"][0]["functions"]["scale"]
    if code == 3:
        assert row["status"] == "UNSUPPORTED"
        assert row["reason"] == "requires IEEE ldexp with preserved denormals"
    else:
        assert row["status"] == "REFUTED" and row["scope"] == "Function"
        assert row["direction"] == "new_refines_old"
        counterexample(row, [32], 1)


if sys.argv[1] == "prove":
    check_pass(json.loads(subprocess.check_output(
        [gm, "pass", source, "--pass", "legalizer", "--run",
         "llc -global-isel=1 -mtriple=amdgpu11.00 -mattr=+real-true16 %s",
         "--strict-ci", "--output", evidence])))
    check_diff("ieee: true", negative, 4)
    check_diff("ieee: false", "ldexp-no-ieee", 3)
    check_diff("fp32-input-denormals: false", "ldexp-flush-input", 3)
    check_diff("fp32-output-denormals: false", "ldexp-flush-output", 3)
else:
    for path in (evidence, negative):
        result = json.loads(subprocess.check_output(
            [gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
