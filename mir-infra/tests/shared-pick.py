"""Specialize independent source picks to one universally quantified word."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
out = Path("shared-pick")
if sys.argv[1] == "prove":
    header = """--- |
  target triple = "amdgcn-amd-amdhsa"
  define void @joined() #0 { ret void }
  attributes #0 = { "target-cpu"="gfx1100" }
...
---
name: joined
body: |
  bb.0:
    liveins: $vgpr1
    %0:_(i32) = COPY $vgpr1
"""
    tail = """    $vgpr0 = COPY %result(i32)
    $vgpr1 = COPY %0(i32)
    SI_RETURN_TO_EPILOG $vgpr0, $vgpr1
...
"""
    old, new = Path("joined-old.mir"), Path("joined-new.mir")
    old.write_text(header + """    %1:_(<2 x i32>) = G_IMPLICIT_DEF
    %2:_(i32), %3:_(i32) = G_UNMERGE_VALUES %1
    %result:_(i32) = G_OR %2, %3
""" + tail)
    new.write_text(header + "    %result:_(i32) = G_IMPLICIT_DEF\n" + tail)
    cmd = [gm, "diff", old, new, "--forward"]
    result = json.loads(subprocess.check_output(cmd + ["--strict-ci", "--output", out]))
    row = result["runs"][0]["functions"]["joined"]
    assert row["status"] == "PROVED" and row["scope"] == "Function"
    claim = (out / row["claim"]).read_text()
    assert claim.count("=> some (.pick") == 2 and "ChoicesSim.planned" in claim
    # An omitted terminal use cannot hide a second physical write.
    new.write_text(new.read_text().replace("EPILOG $vgpr0, $vgpr1", "EPILOG $vgpr0"))
    subprocess.check_call(cmd + ["--diff-only", "--output", "lost-use"], stdout=subprocess.DEVNULL)
    assert json.loads(Path("lost-use/binding-0.json").read_text())["kind"] == "UNSUPPORTED"
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    path = out / "binding-0.json"
    original = path.read_bytes()
    binding = json.loads(original)
    assert binding["pickWitnesses"] == [["in", 1, 32]] * 2
    try:
        binding["pickWitnesses"][1][1] = 0
        changed = json.dumps(binding, separators=(",", ":")) + "\n"
        assert changed.encode() != original
        path.write_text(changed)
        result = subprocess.run([gm, "replay", "--strict", "--evidence", out],
                                capture_output=True)
        assert result.returncode != 0 and b"mismatched binding-0.json" in result.stderr
    finally:
        path.write_bytes(original)
