"""Check the sign bit in the upper word of a split sign extension."""
import json
from pathlib import Path
import subprocess
import sys


def body(name, after):
    code = ["liveins: $vgpr0, $vgpr1",
            "%0:vgpr(i32) = COPY $vgpr0", "%1:vgpr(i32) = COPY $vgpr1"]
    if after:
        width = 9 if name == "split" else 8
        code += [f"%2:vgpr(i32) = G_SEXT_INREG %1, {width}",
                 "%3:vgpr(i64) = G_MERGE_VALUES %0(i32), %2(i32)"]
    else:
        code += ["%2:vgpr(i64) = G_MERGE_VALUES %0(i32), %1(i32)",
                 "%3:vgpr(i64) = G_SEXT_INREG %2, 41"]
    code += ["%4:vgpr(i32), %5:vgpr(i32) = G_UNMERGE_VALUES %3(i64)",
             "$vgpr0 = COPY %4(i32)", "$vgpr1 = COPY %5(i32)",
             "SI_RETURN implicit $vgpr0, implicit $vgpr1"]
    return f"---\nname: {name}\nbody: |\n  bb.0:\n    " + "\n    ".join(code) + "\n...\n"


gm = ".lake/build/bin/gmir"
out = Path("merge-sign")
if sys.argv[1] == "prove":
    names = ("split", "wrong")
    header = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    header += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in names)
    header += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    paths = Path("merge-old.mir"), Path("merge-new.mir")
    for after, path in enumerate(paths):
        path.write_text(header + "".join(body(name, after) for name in names))
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", out],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    for name, status in zip(names, ("PROVED", "REFUTED")):
        row = rows[name]
        assert row["status"] == status and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
    low, high = rows["wrong"]["witness"][1]
    assert low[0] == low[1] and high[0] != high[1]
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    assert replay["summary"]["proven"] == 1 and replay["summary"]["refuted"] == 1
