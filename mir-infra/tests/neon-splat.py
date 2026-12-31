"""Check masked undef uses and narrow AArch64 vector inserts."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"


def run(path, code, *args):
    result = subprocess.run(
        [gm, *args, "--no-cache", "--strict-ci", "--output", path], stdout=subprocess.PIPE
    )
    assert result.returncode == code, result.stdout
    return json.loads(result.stdout)["runs"][0]["functions"]


def check_splats():
    path = source / "postlegalizer-lowering-shuffle-splat.mir"
    command = next(line[7:] for line in path.read_text().splitlines() if line.startswith("# RUN: "))
    rows = run("splat", 6, "pass", path, "--run", command)
    assert len(rows) == 15
    # The new code uses the result of an insert into an undefined vector two times, and one of its lanes has no value. There is
    # no proof if each use reads another value.
    row = rows.pop("not_all_zeros_with_undefs")
    assert row["status"] == "UNKNOWN" and "in each LLVM reading of an undefined value: new G_INSERT_VECTOR_ELT" in row["reason"], row
    for row in rows.values():
        assert row["scope"] == "Function" and row["status"] == "PROVED", row
        assert row["direction"] == "new_refines_old" and row["pairCheck"] == "pass"
        assert row["composition"] == "choice-value" and row["theorem"] == "programVerified"
    index = rows["splat_8xi8"]["index"]
    binding = json.loads(Path(f"splat/binding-{index}.json").read_bytes())
    before = binding["effects"][0]["insts"]
    assert sum(inst[3] == "G_IMPLICIT_DEF" for inst in before) == 8
    assert [inst[4] for inst in before if inst[3] == "G_TRUNC"] == [[["read", 32, 0]]]
    assert ["G_TRUNC", [8], [["in", 0, 32]]] in binding["dag"]["nodes"]


def check_controls():
    paths = Path("old.mir"), Path("new.mir")
    for after, path in enumerate(paths):
        # The insert and the shuffle read the undefined vector, and each
        # one reads its own value. So the old lane 1 can have each defined
        # value. The proof does not use that $w0 is defined, so it stays open.
        path.write_text(f"""--- |
  target triple = "aarch64"
  define void @selected() {{ ret void }}
  define void @misplaced() {{ ret void }}
...
---
name: selected
body: |
  bb.0:
    liveins: $w0
    %x:_(i32) = COPY $w0
    %u:_(<2 x i32>) = G_IMPLICIT_DEF
    %i:_(i64) = G_CONSTANT i64 0
    %v:_(<2 x i32>) = G_INSERT_VECTOR_ELT %u, %x, %i
    %r:_(<2 x i32>) = G_SHUFFLE_VECTOR %v, %u, shufflemask(0, {0 if after else 2})
    $d0 = COPY %r
    RET_ReallyLR implicit $d0
...
---
name: misplaced
body: |
  bb.0:
    %x:_(i32) = G_CONSTANT i32 305419896
    %z:_(i16) = G_CONSTANT i16 0
    %v:_(<4 x i16>) = G_BUILD_VECTOR %z, %z, %z, %z
    %i:_(i64) = G_CONSTANT i64 {after}
    %r:_(<4 x i16>) = G_INSERT_VECTOR_ELT %v, %x, %i
    $d0 = COPY %r
    RET_ReallyLR implicit $d0
...
""")
    rows = run("controls", 4, "diff", *paths, "--forward")
    assert rows["selected"]["status"] == "UNKNOWN", rows["selected"]
    row = rows["misplaced"]
    assert row["status"] == "REFUTED" and row["scope"] == "Function", row
    assert row["witness"] == [[], [[0x5678, 0], [0, 0x5678], [0, 0], [0, 0]]], row


if sys.argv[1] == "prove":
    check_controls()
    check_splats()
else:
    for name in ("controls", "splat"):
        replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
        if name == "controls":
            assert replay["summary"]["refuted"] == 1 and replay["summary"]["unknown"] == 1
        else:
            assert replay["summary"]["proven"] == 14 and replay["summary"]["unknown"] == 1
