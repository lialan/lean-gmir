"""Exercise independent extension choices at a memory observation."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import changed_bytes, check_inputs

GMIR = ".lake/build/bin/gmir"


def fixture(target):
    header = """--- |
  target datalayout = "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-n32:64-S32-A5-G1"
  target triple = "amdgcn-amd-amdhsa"
  define void @narrow() #0 { unreachable }
  define void @exposed() #0 { unreachable }
  attributes #0 = { "target-cpu"="gfx1100" }
...
"""
    for name in ("narrow", "exposed"):
        header += f"""---
name: {name}
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $vgpr0_vgpr1, $vgpr2
    %0:_(p1) = COPY $vgpr0_vgpr1
    %1:_(i32) = COPY $vgpr2
    %2:_(i16) = G_TRUNC %1
"""
        if name == "narrow":
            header += "    %3:_(i16) = G_CONSTANT i16 1\n"
            header += ("""    %4:_(i32) = G_ANYEXT %2
    %5:_(i32) = G_ANYEXT %3
    %6:_(i32) = G_ADD %4, %5
    %7:_(i16) = G_TRUNC %6
""" if target else "    %7:_(i16) = G_ADD %2, %3\n")
            header += "    %8:_(i32) = G_ANYEXT %7\n"
            bits = 16
        else:
            op = "G_ANYEXT" if target else "G_ZEXT"
            header += f"    %8:_(i32) = {op} %2\n"
            bits = 32
        header += f"""    G_STORE %8, %0 :: (store (i{bits}), addrspace 1)
    S_ENDPGM 0
...
"""
    return header


if sys.argv[1] == "prove":
    for target, path in enumerate(("old.mir", "new.mir")):
        Path(path).write_text(fixture(target))
    result = subprocess.run([GMIR, "diff", "old.mir", "new.mir", "--forward", "--strict-ci",
                             "--output", "store-choice"], stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows["narrow"]["status"] == "PROVED"
    assert rows["exposed"]["status"] == "REFUTED"
    assert all(row["scope"] == "Function" for row in rows.values())
    inputs, (choices, probes) = rows["exposed"]["witness"]
    check_inputs(inputs, [64, 32])
    # The old side stores zeros in the high half.
    changed = changed_bytes(probes)
    assert choices and changed and all((space, old) == (0, 0) for space, old, _ in changed), rows["exposed"]
    claim = Path("store-choice", rows["narrow"]["claim"]).read_text()
    assert "ChoiceValid.of_coins" in claim and "MemorySim.store" in claim
else:
    replay = json.loads(subprocess.check_output([GMIR, "replay", "--strict", "--evidence", "store-choice"]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
