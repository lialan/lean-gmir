"""Check scalar bitfield controls and the implicit SCC output on banked MIR."""
import json
from pathlib import Path
import subprocess
import sys


def body(name, after):
    signed = name != "unsigned_field"
    lines = ["liveins: $sgpr0", "%0:sgpr(i32) = COPY $sgpr0"]
    if after or name == "live_scc":
        op = "S_BFE_I32" if signed else "S_BFE_U32"
        offset = {"shifted": 0, "overflow": 31, "reserved": 65}.get(name, 1)
        control = 1 if name == "empty" else (3 << 16) | offset
        if not after:
            control -= 1
        arg = "%0" if name == "dynamic" else "%1"
        lines += [f"%1:sgpr(i32) = G_CONSTANT i32 {control}",
                  "%2:sreg_32(i32) = COPY %0(i32)",
                  f"%3:sreg_32(i32) = COPY {arg}(i32)",
                  f"%4:sreg_32(i32) = {op} %2(i32), %3(i32), implicit-def $scc",
                  "%5:sgpr(i32) = COPY %4(i32)"]
    else:
        op = "G_SBFX" if signed else "G_UBFX"
        lines += ["%1:sgpr(i32) = G_CONSTANT i32 1", "%2:sgpr(i32) = G_CONSTANT i32 3",
                  f"%5:sgpr(i32) = {op} %0, %1, %2"]
    lines += ["%6:vgpr(i32) = COPY %5(i32)",
              "%7:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %6(i32)",
              "$sgpr0 = COPY %7(i32)", "SI_RETURN_TO_EPILOG implicit $sgpr0"]
    if name == "live_scc":
        lines[-1] += ", implicit $scc"
    props = "legalized: true\nregBankSelected: true\n"
    return f"---\nname: {name}\n{props}body: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


gm = ".lake/build/bin/gmir"
out = Path("scalar-bfe")
if sys.argv[1] == "prove":
    names = ("signed_field", "unsigned_field", "shifted", "empty", "overflow",
             "reserved", "dynamic", "live_scc")
    header = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    header += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in names)
    header += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    before, after = Path("bfe-before.mir"), Path("bfe-after.mir")
    for path in (before, after):
        path.write_text(header + "".join(body(name, path == after) for name in names))
    result = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci",
                             "--no-cache", "--output", out], stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert set(rows) == set(names)
    for name in names[:3]:
        row = rows[name]
        assert row["status"] == ("REFUTED" if name == "shifted" else "PROVED"), row
        assert row["scope"] == "Function" and row["direction"] == "new_refines_old"
        assert row["theorem"] == "programVerified"
    (x,), outputs = rows["shifted"]["witness"]

    def extract(value):
        return (((value & 7) ^ 4) - 4) % 2**32

    assert outputs == [[extract(x >> 1), extract(x)]]
    for name in names[3:]:
        reason = {"dynamic": "requires constant scalar bitfield control",
                  "live_scc": "observable SCC"}.get(name, "scalar bitfield range")
        assert rows[name]["status"] == "UNSUPPORTED" and rows[name]["reason"] == reason, rows[name]
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    summary = result["summary"]
    assert summary["proven"] == 2 and summary["refuted"] == 1 and summary["unsupported"] == 5
