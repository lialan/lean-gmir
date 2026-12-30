"""Check local index values without claiming frame or memory equivalence."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
out = Path("frame-slice")
offsets = ("scaled", "oversized", "changed_stride")
names = ("bound", "mask", "bad_bound", "no_freeze", *offsets)
if sys.argv[1] == "prove":
    paths = Path("frame-old.mir"), Path("frame-new.mir")
    for after, path in enumerate(paths):
        buf = '--- |\n  target triple = "aarch64-none-linux-gnu"\n'
        buf += "".join(f"  define void @{name}() {{ ret void }}\n" for name in names)
        buf += "...\n"
        for name in names:
            op = "G_AND" if name == "mask" else "G_UMIN"
            limit = 6 if after and name in ("bad_bound", "no_freeze") else 7
            insert = after and name != "no_freeze"
            size = 32 if name in offsets and name != "oversized" else 4
            buf += f"""---
name: {name}
stack:
  - {{ id: 0, size: {size}, alignment: 4 }}
body: |
  bb.0:
    liveins: $x0
    %0:_(i64) = COPY $x0
    %1:_(p0) = G_FRAME_INDEX %stack.0
"""
            if insert:
                buf += "    %2:_(i64) = G_FREEZE %0\n"
            buf += f"""    %3:_(i64) = G_CONSTANT i64 {limit}
    %4:_(i64) = {op} %{2 if insert else 0}, %3
"""
            if name in offsets:
                scale = 2 if after and name == "changed_stride" else 4
                buf += f"""    %5:_(i64) = G_CONSTANT i64 {scale}
    %6:_(i64) = G_MUL %4, %5
    %7:_(p0) = G_PTR_ADD %1, %6(i64)
    G_STORE %4(i64), %7(p0) :: (store (i32))
"""
            else:
                buf += "    G_STORE %4(i64), %1(p0) :: (store (i32) into %stack.0)\n"
            buf += """    RET_ReallyLR
...
"""
        path.write_text(buf)
    report = json.loads(subprocess.check_output([gm, "diff", *paths, "--forward", "--output", out]))
    rows = report["runs"][0]["functions"]
    assert report["counts"] == {"UNSUPPORTED": len(names)}, rows
    for name, expected in zip(names[:3], ("PROVED", "PROVED", "REFUTED"), strict=True):
        claim = rows[name]["valueSlice"]
        assert claim["status"] == expected and claim["scope"] == "ValueSlice", claim
    assert "valueSlice" not in rows["no_freeze"]
    scaled = rows["scaled"]["valueSlice"]
    assert scaled["status"] == "PROVED", scaled
    bounds = dict(operation="G_STORE", frameBytes=32, accessBytes=4, maxOffset=28)
    assert scaled["observations"] == ["G_MUL", 64, bounds, bounds], scaled
    assert rows["oversized"]["valueSlice"]["observations"] == ["G_UMIN", 64]
    assert rows["changed_stride"]["valueSlice"]["status"] == "REFUTED"
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert replay["status"] == "ACCEPTED"
