"""Check the computed address and payload of a terminal AMDGPU store."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import changed_bytes, check_inputs

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel"


def fixture(target):
    text = """--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
  target triple = "amdgcn-amd-amdhsa"
  define void @private_address() #0 { ret void }
  define void @moved_store() #0 { ret void }
  define void @changed_payload() #0 { ret void }
  attributes #0 = { "target-cpu"="gfx1100" }
...
"""
    for name, space in (("private_address", 5), ("moved_store", 3), ("changed_payload", 5)):
        text += f"""---
name: {name}
body: |
  bb.0:
    liveins: $vgpr0
    %0:_(i32) = COPY $vgpr0
"""
        if target:
            offset = 4 if name == "moved_store" else 0
            text += f"""    %1:_(i32) = G_CONSTANT i32 {offset}
    %2:_(i32) = G_ADD %0, %1
    %3:_(p{space}) = G_INTTOPTR %2
"""
        else:
            text += f"""    %1:_(p{space}) = G_CONSTANT i32 0
    %3:_(p{space}) = G_PTR_ADD %1, %0
"""
        value = 13 if target and name == "changed_payload" else 7
        text += f"""    %4:_(i32) = G_CONSTANT i32 {value}
    G_STORE %4, %3 :: (store (i32), addrspace {space})
...
"""
    return text


def check_proof(folder, row, space):
    assert row["status"] == "PROVED" and row["scope"] == "Function", row
    binding = json.loads((folder / f"binding-{row['index']}.json").read_text())
    assert binding["memory"]["spaces"] == [space]
    assert len(binding["dag"]["outputs"]) == 2
    claim = (folder / row["claim"]).read_text()
    assert claim.count(f"place := .space {space}, aw := 32") == 2
    assert "(32, beforeStore.addr, afterStore.addr)" in claim
    assert "MemorySim.store" in claim and "theorem programVerified" in claim


if sys.argv[1] == "prove":
    for target, path in enumerate(("address-old.mir", "address-new.mir")):
        Path(path).write_text(fixture(target))
    run = subprocess.run([gm, "diff", "address-old.mir", "address-new.mir", "--forward",
                          "--strict-ci", "--output", "address-diff"], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    rows = json.loads(run.stdout)["runs"][0]["functions"]
    check_proof(Path("address-diff"), rows["private_address"], 5)
    for name in ("moved_store", "changed_payload"):
        row = rows[name]
        assert row["status"] == "REFUTED" and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old"
    # The address can have more than one value. The bytes of the two payloads are constants.
    for name in ("moved_store", "changed_payload"):
        check_inputs(rows[name]["witness"][0], [32])
    moved = changed_bytes(rows["moved_store"]["witness"][1])
    assert moved and all(space == 3 for space, _, _ in moved), rows["moved_store"]
    assert changed_bytes(rows["changed_payload"]["witness"][1]) == [(5, 7, 13)], rows["changed_payload"]

    report = json.loads(subprocess.check_output(
        [gm, "pass", source / "combine-add-nullptr.mir", "--forward", "--strict-ci",
         "--output", "address-pass"]))
    assert report["counts"] == {"PROVED": 8}
    assert len(report["runs"]) == 2
    for run in report["runs"]:
        folder = Path("address-pass", run["directory"])
        check_proof(folder, run["functions"]["store_via_constant_null"], 3)
else:
    for folder in ("address-diff", "address-pass"):
        replay = json.loads(subprocess.check_output(
            [gm, "replay", "--strict", "--evidence", folder]))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
