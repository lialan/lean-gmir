"""Check RV64 legalization and refute deletion of RV32 ORC.B."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/RISCV/GlobalISel"
evidence = Path("orc-pass")
negative = Path("orc-deleted")


def check_pass(report):
    assert report["counts"] == {"PROVED": 6} and len(report["runs"]) == 2
    for run in report["runs"]:
        assert run["unchangedFunctions"] == ["orc_b_i64"]
        assert set(run["functions"]) == {"orc_b_i32", "orc_b_i32_zext", "orc_b_i32_anyext"}
        for name, row in run["functions"].items():
            assert row["status"] == "PROVED" and row["scope"] == "Function"
            assert row["direction"] == "new_refines_old" and row["pairCheck"] == "pass"
            claim = (evidence / run["directory"] / row["claim"]).read_text()
            assert "theorem programVerified" in claim and '.ret "PseudoRET" [(64,1048576)]' in claim
            if name.endswith("_anyext"):
                assert ".anyext 32 64" in claim and "ChoicesSim.planned" in claim
            else:
                region, = row["regions"]
                assert region["status"] == "REGION_PROVED"


def check_deleted(report):
    row = report["runs"][0]["functions"]["combine"]
    assert row["status"] == "REFUTED" and row["scope"] == "Function"
    assert row["direction"] == "new_refines_old"
    counterexample(row, [32], 1)
    region, = row["regions"]
    assert region["status"] == "REGION_REFUTED"


if sys.argv[1] == "prove":
    check_pass(json.loads(subprocess.check_output(
        [gm, "pass", source / "orc-b-rv64.ll", "--pass", "legalizer",
         "--strict-ci", "--output", evidence])))
    before = Path("orc-before.mir")
    after = Path("orc-after.mir")
    prefix = """--- |
  target triple = "riscv32"
  define i32 @combine(i32 %x) { ret i32 %x }
...
---
name: combine
body: |
  bb.0:
    liveins: $x10
    %0:_(s32) = COPY $x10
"""
    before.write_text(prefix + """    %1:_(s32) = G_INTRINSIC intrinsic(@llvm.riscv.orc.b), %0
    $x10 = COPY %1
    PseudoRET implicit $x10
...
""")
    after.write_text(prefix + """    $x10 = COPY %0
    PseudoRET implicit $x10
...
""")
    run = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci",
                          "--output", negative], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    check_deleted(json.loads(run.stdout))
else:
    for path in (evidence, negative):
        result = json.loads(subprocess.check_output(
            [gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
