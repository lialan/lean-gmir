"""Specialize independent source picks to one universally quantified word."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
out = Path("shared-pick")
THREE = ["%v:_(<3 x i32>) = G_IMPLICIT_DEF", "%a:_(i32), %b:_(i32), %c:_(i32) = G_UNMERGE_VALUES %v(<3 x i32>)"]
TWO = ["%v:_(<2 x i32>) = G_IMPLICIT_DEF", "%a:_(i32), %b:_(i32) = G_UNMERGE_VALUES %v(<2 x i32>)"]
# The old body with its two results, the new body with its two results, and the answer. Each lane of a pick is arbitrary.
RETURNED = {
    # The first old lane has no use, so the numbers of the old and the new lanes differ.
    "unused": ((THREE, "%b", "%c"), (TWO, "%a", "%b"), "PROVED"),
    "exchanged": ((TWO, "%a", "%b"), (TWO, "%b", "%a"), "PROVED"),
    # One old lane gives one word to the two results, and the new words can differ.
    "single": ((THREE, "%b", "%b"), (TWO, "%a", "%b"), "UNKNOWN"),
    "defined": ((THREE, "%b", "%x"), (TWO, "%a", "%b"), "REFUTED"),
}


def module(side):
    text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n' + "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in RETURNED)
    text += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    for name, case in RETURNED.items():
        body, first, second = case[side]
        lines = ["%x:_(i32) = COPY $vgpr1", *body, f"$vgpr0 = COPY {first}(i32)", f"$vgpr1 = COPY {second}(i32)",
                 "SI_RETURN_TO_EPILOG $vgpr0, $vgpr1"]
        text += f"---\nname: {name}\nbody: |\n  bb.0:\n    liveins: $vgpr1\n" + "".join(f"    {line}\n" for line in lines) + "...\n"
    return text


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
    files = Path("returned-old.mir"), Path("returned-new.mir")
    for side, path in enumerate(files):
        path.write_text(module(side))
    done = subprocess.run([gm, "diff", *files, "--forward", "--strict-ci", "--output", "returned"], stdout=subprocess.PIPE)
    assert done.returncode == 4, done
    rows = json.loads(done.stdout)["runs"][0]["functions"]
    assert {name: row["status"] for name, row in rows.items()} == {name: case[2] for name, case in RETURNED.items()}, rows
else:
    replayed = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "returned"]))
    assert replayed["status"] == "ACCEPTED", replayed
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
