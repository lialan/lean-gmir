"""Check both frexp result slots, extension choices and direction limits."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/llvm.frexp.ll"
evidence = Path("frexp-pass")
negative = Path("frexp-wrong")


def check_pass(report):
    assert report["counts"] == {"PROVED": 21}
    run, = report["runs"]
    assert len(run["functions"]) == 21 and not run["unchangedFunctions"]
    for name, row in run["functions"].items():
        assert row["status"] == "PROVED" and row["scope"] == "Function"
        assert row["direction"] == "new_refines_old" and row["pairCheck"] == "pass"
        assert row["frexp"] == "source-specialization"
        claim = (evidence / row["claim"]).read_text()
        assert "theorem programVerified" in claim and "AMDGCN.frexpSpecialize" in claim
        if name == "test_frexp_f16_i32":
            assert "ChoicesSim.planned" in claim and ".anyext " in claim
            assert ".exponent " in claim and ".frexpExp " in claim
            assert row["structural"]["ports"] == 2


def diff(before, after, path, code, *flags):
    result = subprocess.run([gm, "diff", before, after, *flags, "--strict-ci",
                             "--output", path], stdout=subprocess.PIPE)
    assert result.returncode == code, result.stdout
    return json.loads(result.stdout)["runs"][0]["functions"]["parts"]


def check_diffs():
    exp = Path("frexp-exp.mir")
    split = Path("frexp-pair.mir")
    wrong = Path("frexp-plus-one.mir")
    op = "%1:_(i32) = G_INTRINSIC intrinsic(@llvm.amdgcn.frexp.exp), %0"
    exp.write_text(f"""--- |
  target triple = "amdgpu11.00"
  define void @parts() {{ ret void }}
...
---
name: parts
machineFunctionInfo:
  mode:
    ieee: true
body: |
  bb.0:
    liveins: $vgpr0
    %0:_(f32) = COPY $vgpr0
    {op}
    $vgpr0 = COPY %1
    SI_RETURN implicit $vgpr0
...
""")
    split.write_text(exp.read_text().replace(op, "%2:_(f32), %1:_(i32) = G_FFREXP %0"))
    wrong.write_text(exp.read_text().replace("$vgpr0 = COPY %1", """%2:_(i32) = G_CONSTANT i32 1
    %3:_(i32) = G_ADD %1, %2
    $vgpr0 = COPY %3"""))
    row = diff(exp, wrong, negative, 4, "--forward")
    assert row["status"] == "REFUTED" and row["scope"] == "Function"
    counterexample(row, [32], 1)
    row = diff(split, exp, "frexp-both", 5)
    assert row["status"] == "UNKNOWN" and row["forwardStatus"] == "PROVED"
    assert row["reverse"]["reason"] == "unconstrained target frexp results"
    row = diff(exp, split, "frexp-target", 3, "--forward")
    assert row["status"] == "UNSUPPORTED" and row["reason"] == "unconstrained target frexp results"
    exp.write_text(exp.read_text().replace("ieee: true", "fp32-input-denormals: false"))
    row = diff(split, exp, "frexp-flush", 3, "--forward")
    assert row["reason"] == "requires gfx1100 IEEE frexp with preserved denormals"


if sys.argv[1] == "prove":
    check_pass(json.loads(subprocess.check_output(
        [gm, "pass", source, "--pass", "legalizer", "--run",
         "llc -global-isel=1 -mtriple=amdgpu11.00 -mattr=+real-true16 %s",
         "--strict-ci", "--output", evidence])))
    check_diffs()
else:
    for path in (evidence, negative):
        result = json.loads(subprocess.check_output(
            [gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
