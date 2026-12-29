"""Check AArch64 widened integer comparisons at the physical return."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"


def run(name, code, *args):
    result = subprocess.run(
        [gm, *args, "--no-cache", "--strict-ci", "--output", name], stdout=subprocess.PIPE
    )
    assert result.returncode == code, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    for row in rows.values():
        assert row["scope"] == "Function" and row["direction"] == "new_refines_old", row
        assert row["pairCheck"] == ("pass" if args[0] == "pass" else "not-run"), row
    return rows


def check_swap():
    path = source / "postlegalizer-lowering-swap-compare-operands.mir"
    command = next(line[7:] for line in path.read_text().splitlines() if line.startswith("# RUN: "))
    rows = run("swap", 0, "pass", path, "--run", command)
    assert len(rows) == 10
    for row in rows.values():
        assert row["status"] == "PROVED" and row["theorem"] == "programVerified", row
    index = rows["swap_cmn_lhs"]["index"]
    binding = json.loads(Path(f"swap/binding-{index}.json").read_bytes())
    for program in binding["programs"]:
        cmp, ext = program["insts"][-3:-1]
        assert cmp[1] == 1 and cmp[3] == "G_ICMP:ne"
        assert ext[1] == 32 and ext[3:] == ["G_ZEXT", [["read", 1, cmp[2]]]]


def check_masks():
    paths = Path("before.mir"), Path("after.mir")
    for after, path in enumerate(paths):
        path.write_text(f"""--- |
  target triple = "aarch64"
  define void @scalar_mask() {{ ret void }}
...
---
name: scalar_mask
body: |
  bb.0:
    %x:_(i32) = G_CONSTANT i32 5
    %r:_(i32) = {'G_CONSTANT i32 -1' if after else 'G_ICMP intpred(eq), %x, %x'}
    $w0 = COPY %r
    RET_ReallyLR implicit $w0
...
""")
    rows = run("masks", 4, "diff", *paths, "--forward")
    row = rows["scalar_mask"]
    assert row["status"] == "REFUTED" and row["witness"] == [[], [[1, 0xFFFFFFFF]]], row


if sys.argv[1] == "prove":
    check_masks()
    check_swap()
else:
    for name, verdict, count in (("swap", "proven", 10), ("masks", "refuted", 1)):
        replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
        assert replay["summary"][verdict] == count
