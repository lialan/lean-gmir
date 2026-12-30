"""The RISC-V thread pointer is an independent architectural input."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
for width in (32, 64):
    out = f"tp-{width}"
    if sys.argv[1] == "replay":
        result = subprocess.check_output([gm, "replay", "--strict", "--evidence", out])
        assert json.loads(result)["status"] == "ACCEPTED"
        continue
    paths = [Path(f"{out}-{side}.mir") for side in ("before", "after")]
    for after, path in enumerate(paths):
        text = f'--- |\n  target triple = "riscv{width}-unknown-linux-gnu"\n'
        text += "  define void @read_tp() { ret void }\n  define void @wrong() { ret void }\n...\n"
        for name, source in (("read_tp", "$x4"), ("wrong", "$x11")):
            op = f"COPY {source}" if after else "G_INTRINSIC intrinsic(@llvm.thread.pointer)"
            text += f"""---
name: {name}
body: |
  bb.0:
    liveins: $x11
    %0:_(p0) = {op}
    $x10 = COPY %0(p0)
    PseudoRET implicit $x10
...
"""
        path.write_text(text)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--output", out],
                            capture_output=True, text=True)
    assert result.returncode == 4, result
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows["read_tp"]["status"] == "PROVED", rows
    assert rows["wrong"]["status"] == "REFUTED", rows
