"""Check the sign bit in the upper word of a split sign extension."""
import json
from pathlib import Path
import subprocess
import sys


def wide_body(name, after):
    code = ["liveins: $vgpr0", "%0:_(i32) = COPY $vgpr0"]
    if after:
        shift = 63 if name == "wide" else 30
        code += ["%1:_(i64) = G_SEXT %0(i32)",
                 f"%2:_(i64) = G_CONSTANT i64 {shift}",
                 "%3:_(i64) = G_ASHR %1, %2(i64)",
                 "%4:_(i256) = G_MERGE_VALUES %1(i64), %3(i64), %3(i64), %3(i64)"]
    else:
        code += ["%1:_(i32) = G_CONSTANT i32 31",
                 "%2:_(i32) = G_ASHR %0, %1(i32)",
                 "%3:_(i64) = G_MERGE_VALUES %0(i32), %2(i32)",
                 "%5:_(i64) = G_MERGE_VALUES %2(i32), %2(i32)",
                 "%4:_(i256) = G_MERGE_VALUES %3(i64), %5(i64), %5(i64), %5(i64)"]
    return code + ["S_ENDPGM 0, implicit %4(i256)"]


def body(name, after):
    if name.startswith("wide"):
        return wide_body(name, after)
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
    return code


def document(name, after):
    code = body(name, after)
    return f"---\nname: {name}\nbody: |\n  bb.0:\n    " + "\n    ".join(code) + "\n...\n"


gm = ".lake/build/bin/gmir"
out = Path("merge-sign")
if sys.argv[1] == "prove":
    names = ("split", "wrong", "wide", "wide_wrong")
    header = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    header += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in names)
    header += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    paths = Path("merge-old.mir"), Path("merge-new.mir")
    for after, path in enumerate(paths):
        path.write_text(header + "".join(document(name, after) for name in names))
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", out],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    for name, status in zip(names, ("PROVED", "REFUTED") * 2):
        row = rows[name]
        assert row["status"] == status and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
    low, high = rows["wrong"]["witness"][1]
    assert low[0] == low[1] and high[0] != high[1]
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    assert replay["summary"]["proven"] == 2 and replay["summary"]["refuted"] == 2
