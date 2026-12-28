"""Exercise per-lane VCC conditions and reject a varying SGPR result."""
import json
from pathlib import Path
import subprocess
import sys


def body(name, after):
    lines = ["liveins: $vgpr0, $sgpr0", "%0:vgpr(i32) = COPY $vgpr0",
             "%1:sgpr(i32) = COPY $sgpr0"]
    if after:
        lines.append("%6:vgpr(i32) = COPY %1(i32)")
    rhs = "%6" if after else "%1"
    op = "G_OR" if after and name == "changed" else "G_XOR"
    bank = "sgpr" if after and name == "scalar" else "vcc"
    lines += [f"%2:vcc(i1) = G_ICMP intpred(slt), %0(i32), {rhs}",
              f"%3:vcc(i1) = G_ICMP intpred(ult), %0(i32), {rhs}",
              f"%4:{bank}(i1) = {op} %2, %3",
              "%5:vgpr(i32) = G_SELECT %4(i1), %0, %1",
              "$vgpr0 = COPY %5(i32)", "SI_RETURN implicit $vgpr0"]
    return f"---\nname: {name}\nbody: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


gm = ".lake/build/bin/gmir"
out = Path("vcc")
if sys.argv[1] == "prove":
    names = ("copied", "changed", "scalar")
    header = '--- |\n  target triple = "amdgpu9.00"\n'
    header += "".join(f"  define void @{name}() {{ ret void }}\n" for name in names) + "...\n"
    paths = Path("vcc-old.mir"), Path("vcc-new.mir")
    for after, path in enumerate(paths):
        path.write_text(header + "".join(body(name, after) for name in names))
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", out],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    for name, status in (("copied", "PROVED"), ("changed", "REFUTED")):
        row = rows[name]
        assert row["status"] == status and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
    (scalar, vector), outputs = rows["changed"]["witness"]
    assert vector < scalar and outputs == [[scalar, vector]]
    assert rows["scalar"]["status"] == "UNSUPPORTED"
    assert rows["scalar"]["reason"] == "lane-varying input to scalar bank"
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    assert replay["summary"]["proven"] == replay["summary"]["refuted"] == 1
