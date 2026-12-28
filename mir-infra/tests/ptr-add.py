"""Check lane correspondence across AMDGPU pointer legalization."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel"
evidence = Path("ptr-add-pass")
negative = Path("ptr-add-swapped")


def check_adds(report):
    assert report["counts"] == {"PROVED": 10}
    rows = report["runs"][0]["functions"]
    assert "test_gep_p999_i64_idx" in rows
    for name, row in rows.items():
        assert row["status"] == "PROVED" and row["scope"] == "Function"
        assert row["direction"] == "new_refines_old" and row["pairCheck"] == "pass"
        assert "theorem programVerified" in (evidence / row["claim"]).read_text()
        if name.startswith("test_gep_v2"):
            width = {"test_gep_v2p1_v2i64": 64, "test_gep_v2p3_v2s32": 32}[name]
            binding = json.loads((evidence / f"binding-{row['index']}.json").read_text())
            dag = binding["dag"]
            assert dag["inputs"] == [width] * 4
            assert dag["nodes"] == [
                ["G_ADD", [width], [["in", i, width], ["in", i + 2, width]]]
                for i in range(2)]
            assert dag["outputs"] == [[["n", i, 0]] * 2 for i in range(2)]


def check_swapped(report):
    row = report["runs"][0]["functions"]["offset_order"]
    assert row["status"] == "REFUTED" and row["scope"] == "Function"
    assert row["direction"] == "new_refines_old"
    old, new = row["witness"][1]
    assert old != new and old == new[::-1]


if sys.argv[1] == "prove":
    check_adds(json.loads(subprocess.check_output(
        [gm, "pass", source / "legalize-ptr-add.mir", "--pass", "legalizer",
         "--strict-ci", "--output", evidence])))
    before = Path("add-before.mir")
    after = Path("add-after.mir")
    prefix = """--- |
  target triple = "amdgpu8.03-mesa-mesa3d"
  define void @offset_order() { ret void }
...
---
name: offset_order
body: |
  bb.0:
    liveins: $vgpr0_vgpr1, $vgpr2_vgpr3
    %0:_(<2 x p3>) = COPY $vgpr0_vgpr1
    %1:_(<2 x s32>) = COPY $vgpr2_vgpr3
"""
    before.write_text(prefix + """    %2:_(<2 x p3>) = G_PTR_ADD %0, %1
    $vgpr0_vgpr1 = COPY %2
...
""")
    after.write_text(prefix + """    %3:_(p3), %4:_(p3) = G_UNMERGE_VALUES %0
    %5:_(s32), %6:_(s32) = G_UNMERGE_VALUES %1
    %7:_(p3) = G_PTR_ADD %3, %6
    %8:_(p3) = G_PTR_ADD %4, %5
    %2:_(<2 x p3>) = G_BUILD_VECTOR %7, %8
    $vgpr0_vgpr1 = COPY %2
...
""")
    run = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci",
                          "--output", negative], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    check_swapped(json.loads(run.stdout))
else:
    for path in (evidence, negative):
        result = json.loads(subprocess.check_output(
            [gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
