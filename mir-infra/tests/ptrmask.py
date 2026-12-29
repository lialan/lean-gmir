"""Exercise full-index pointer masks in the bridge-only runtime."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel"
evidence = Path("ptrmask-pass")
negative = Path("ptrmask-exposed")


def check_masks(report):
    assert report["counts"] == {"PROVED": 12}
    rows = report["runs"][0]["functions"]
    for space in (0, 1, 3):
        width = 32 if space == 3 else 64
        for bits in (16, 32, 64, 96):
            row = rows[f"ptrmask_p{space}_s{bits}"]
            assert row["status"] == "PROVED" and row["scope"] == "Function"
            assert row["direction"] == "new_refines_old" and row["pairCheck"] == "pass"
            claim = (evidence / row["claim"]).read_text()
            assert "theorem programVerified" in claim
            if bits == 16 and width == 64:
                assert row["composition"] == "choice-extension"
                assert ".anyext 32 64" in claim and "ChoiceValid.of_coins" in claim
            elif bits != width:
                region, = row["regions"]
                assert region["status"] == "REGION_PROVED"
                binding = json.loads((evidence / f"binding-{row['index']}.json").read_text())
                dag = binding["regions"][0]["dag"]
                if bits == 16:
                    assert dag["inputs"] == [32, 32]
                    assert [node[0] for node in dag["nodes"]] == [
                        "G_TRUNC", "G_ZEXT", "G_AND", "G_AND", "G_AND"]
                    continue
                assert dag["inputs"] == [width, bits]
                assert [node[0] for node in dag["nodes"]] == [
                    "G_ZEXT" if bits < width else "G_TRUNC", "G_AND"]


def check_exposed(report):
    row = report["runs"][0]["functions"]["exposed_bit"]
    assert row["status"] == "REFUTED" and row["scope"] == "Function"
    assert row["direction"] == "new_refines_old"
    assert row["witness"][1] == [["returns", "fallthrough", [0]],
                                  ["returns", "fallthrough", [1 << 32]]]


if sys.argv[1] == "prove":
    check_masks(json.loads(subprocess.check_output(
        [gm, "pass", source / "legalize-ptrmask.mir", "--pass", "legalizer",
         "--strict-ci", "--output", evidence])))
    before = Path("mask-before.mir")
    after = Path("mask-after.mir")
    before.write_text("""--- |
  target triple = "amdgpu8.03-mesa-mesa3d"
  define void @exposed_bit() { ret void }
...
---
name: exposed_bit
body: |
  bb.0:
    liveins: $vgpr2
    %0:_(i32) = G_CONSTANT i32 -1
    %1:_(p1) = G_MERGE_VALUES %0, %0
    %2:_(i32) = COPY $vgpr2
    %3:_(i64) = G_ZEXT %2
    %4:_(p1) = G_PTRMASK %1, %3
    $vgpr0_vgpr1 = COPY %4
...
""")
    after.write_text(before.read_text().replace("G_ZEXT", "G_ANYEXT"))
    run = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci",
                          "--output", negative], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    check_exposed(json.loads(run.stdout))
else:
    for path in (evidence, negative):
        result = json.loads(subprocess.check_output(
            [gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
