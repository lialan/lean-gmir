"""Check internal ANYEXT choices across a wave read and an observable high bit."""
import json
from pathlib import Path
import subprocess
import sys


def body(name, after):
    extend = "G_ZEXT" if after or name.startswith("target_") else "G_ANYEXT"
    lines = ["liveins: $sgpr0, $sgpr1, $sgpr2",
             "%0:sgpr(i32) = COPY $sgpr0", "%1:sgpr(i32) = COPY $sgpr1",
             "%2:sgpr(i32) = COPY $sgpr2", "%3:sgpr(i1) = G_TRUNC %0(i32)",
             "%4:sgpr(i1) = G_TRUNC %1(i32)", "%5:sgpr(i1) = G_TRUNC %2(i32)",
             f"%6:sgpr(i16) = {extend} %3(i1)", f"%7:sgpr(i16) = {extend} %4(i1)",
             "%8:sgpr(i16) = G_SELECT %5(i1), %6, %7"]
    flag = "%8(i16)"
    if after:
        lines.append("%9:sgpr(i32) = G_ANYEXT %8(i16)")
        flag = "%9(i32)"
        if name.endswith("high_bit"):
            lines += ["%10:sgpr(i32) = G_CONSTANT i32 16",
                      "%11:sgpr(i32) = G_LSHR %9, %10(i32)"]
            flag = "%11(i32)"
    lines += [f"%12:sgpr(i1) = G_TRUNC {flag}",
              "%13:sgpr(i32) = G_SELECT %12(i1), %1, %0",
              "%14:vgpr(i32) = COPY %13(i32)",
              "%15:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %14(i32)",
              "$sgpr0 = COPY %15(i32)", "SI_RETURN_TO_EPILOG implicit $sgpr0"]
    props = "legalized: true\nregBankSelected: true\n"
    return f"---\nname: {name}\n{props}body: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


gm = ".lake/build/bin/gmir"
out = Path("choice-flag")
if sys.argv[1] == "prove":
    names = ("low_bit", "high_bit", "target_low_bit", "target_high_bit")
    header = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    header += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in names)
    header += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    before, after = Path("flag-before.mir"), Path("flag-after.mir")
    for path in (before, after):
        path.write_text(header + "".join(body(name, path == after) for name in names))
    result = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci", "--output", out],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    for prefix, sites in (("", 2), ("target_", 0)):
        row = rows[prefix + "low_bit"]
        assert row["status"] == "PROVED" and row["scope"] == "Function", row
        assert row["theorem"] == "programVerified" and row["direction"] == "new_refines_old"
        binding = json.loads((out / f"binding-{row['index']}.json").read_bytes())
        assert binding["fixExtensions"] == "paired"
        assert [sum(i[3] == "G_ANYEXT" for i in p["insts"]) for p in binding["effects"]] == [sites, 1]
        high = rows[prefix + "high_bit"]
        if not prefix:
            assert high["status"] == "UNKNOWN", high
            continue
        assert high["status"] == "REFUTED" and high["scope"] == "Function", high
        (inputs, coins), returns = high["witness"]
        assert [reg[1][1] for reg in inputs] == [0, 1, 0]
        # The low bits are enough. Each choice is zero, so the row is empty.
        assert coins == [[]]
        assert returns == [["returns", "SI_RETURN_TO_EPILOG", [x]] for x in (1, 0)]
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"]["proven"] == 2 and result["summary"]["unknown"] == 1
    assert result["summary"]["refuted"] == 1
