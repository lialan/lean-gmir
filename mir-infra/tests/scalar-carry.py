"""Check widened SCC flags and uniform VCC comparisons across wave reads."""
import json
from pathlib import Path
import subprocess
import sys


def body(name, after):
    op = "USUB" if name == "borrow" else "UADD"
    flag = "i32" if after else "i1"
    lines = ["liveins: $sgpr0, $sgpr1", "%0:sgpr(i32) = COPY $sgpr0",
             "%1:sgpr(i32) = COPY $sgpr1",
             f"%2:sgpr(i32), %3:sgpr({flag}) = G_{op}O %0, %1"]
    carry = "%3"
    if after:
        mask = 2 if name == "high" else 1
        lines += [f"%4:sgpr(i32) = G_CONSTANT i32 {mask}", "%5:sgpr(i32) = G_AND %3, %4"]
        carry = "%5"
    lines += [f"%6:sgpr(i32), %7:sgpr({flag}) = G_{op}E %0, %1, {carry}",
              "%8:vgpr(i32) = COPY %6(i32)", "%9:vgpr(i32) = COPY %2(i32)"]
    if name == "varying":
        lines[0] += ", $vgpr0"
        lines[-1] = "%9:vgpr(i32) = COPY $vgpr0"
    pred = "uge" if after and name == "wrong" else "ult"
    lines.append(f"%10:vcc(s1) = G_ICMP intpred({pred}), %8(i32), %9")
    if after:
        lines += ["%11:sgpr(i32) = G_AMDGPU_COPY_SCC_VCC %10(s1)",
                  "%12:vgpr(i32) = COPY %11(i32)"]
    else:
        lines.append("%12:vgpr(i32) = G_ZEXT %10(s1)")
    lines += ["%13:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), %12(i32)",
              "$sgpr0 = COPY %13(i32)", "SI_RETURN_TO_EPILOG implicit $sgpr0"]
    props = "legalized: true\nregBankSelected: true\n"
    return f"---\nname: {name}\n{props}body: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


gm = ".lake/build/bin/gmir"
out = Path("scalar-carry")
if sys.argv[1] == "prove":
    names = ("carry", "borrow", "wrong", "high", "varying")
    header = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    header += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in names)
    header += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    before, after = Path("carry-before.mir"), Path("carry-after.mir")
    for path in (before, after):
        path.write_text(header + "".join(body(name, path == after) for name in names))
    result = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci", "--output", out],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    for name, status in (("carry", "PROVED"), ("borrow", "PROVED"), ("wrong", "REFUTED")):
        row = rows[name]
        assert row["status"] == status and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
        assert row["wave"]["selectors"] == [None]
    (x, y), outputs = rows["wrong"]["witness"]
    low = (x + y) % 2**32
    high = (low + ((x + y) >> 32)) % 2**32
    assert outputs == [[int(high < low), int(high >= low)]]
    for name, reason in (("high", "paired operand shape"),
                         ("varying", "requires uniform VCC comparison before wave read")):
        row = rows[name]
        assert row["status"] == "UNSUPPORTED" and row["reason"] == reason, row
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"]["proven"] == 2 and result["summary"]["refuted"] == 1
