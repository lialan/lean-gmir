"""Widen a signed minimum and subtraction with independent ANYEXT choices."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample


def body(name, after):
    code = ["liveins: $vgpr0"]
    if name == "packed":
        code += ["%12:vgpr(<2 x i16>) = COPY $vgpr0",
                 "%0:vgpr(i32) = G_BITCAST %12(<2 x i16>)"]
    else:
        code += ["%0:vgpr(i32) = COPY $vgpr0"]
    code += ["%1:vgpr(i16) = G_TRUNC %0(i32)", "%2:vgpr(i16) = G_CONSTANT i16 -1"]
    if after:
        extend = "G_SEXT" if name != "wrong" else "G_ZEXT"
        code += ["%3:vgpr(i32) = G_SEXT %1(i16)",
                 f"%4:vgpr(i32) = {extend} %2(i16)",
                 "%5:vgpr(i32) = G_SMIN %3, %4",
                 "%6:vgpr(i16) = G_TRUNC %5(i32)",
                 "%7:vgpr(i32) = G_ANYEXT %1(i16)",
                 "%8:vgpr(i32) = G_ANYEXT %6(i16)",
                 "%9:vgpr(i32) = G_SUB %7, %8",
                 "%10:vgpr(i16) = G_TRUNC %9(i32)"]
    else:
        code += ["%3:vgpr(i16) = G_SMIN %1, %2", "%10:vgpr(i16) = G_SUB %1, %3"]
    code += ["%11:vgpr(i32) = G_ZEXT %10(i16)", "$vgpr0 = COPY %11(i32)",
             "SI_RETURN implicit $vgpr0"]
    return f"---\nname: {name}\nbody: |\n  bb.0:\n    " + "\n    ".join(code) + "\n...\n"


gm = ".lake/build/bin/gmir"
out = Path("widen-min")
if sys.argv[1] == "prove":
    names = ("signed", "packed", "wrong")
    header = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    header += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in names)
    header += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    paths = Path("min-old.mir"), Path("min-new.mir")
    for after, path in enumerate(paths):
        path.write_text(header + "".join(body(name, after) for name in names))
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", out],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    for name, status in zip(names, ("PROVED", "PROVED", "REFUTED")):
        row = rows[name]
        assert row["status"] == status and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
        assert row["composition"] == "choice-extension"
    counterexample(rows["wrong"], [32], 1)
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    assert replay["summary"]["proven"] == 2 and replay["summary"]["refuted"] == 1
