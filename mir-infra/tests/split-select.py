"""Check select legalization with a shared freeze and a split sign extension."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample


def body(name, after):
    code = ["liveins: $vgpr0, $vgpr1",
            "%0:vgpr(i32) = COPY $vgpr0", "%1:vgpr(i32) = COPY $vgpr1",
            "%2:vgpr(i64) = G_MERGE_VALUES %0(i32), %1(i32)",
            "%3:vgpr(i64) = G_MERGE_VALUES %1(i32), %0(i32)",
            "%4:vcc(i1) = G_ICMP intpred(ult), %0(i32), %1"]
    predicate = 4
    if name in ("masked", "wrong_mask"):
        # Both halves reuse this predicate. Expanding the shared adds in
        # the split word exceeds the worker's 256-term expression budget.
        code += ["%19:vgpr(i16) = G_CONSTANT i16 0", "%20:vgpr(i16) = G_CONSTANT i16 1"]
        if after:
            code.append("%21:vgpr(i16) = G_SELECT %4(i1), %20, %19")
        else:
            code.append("%21:vgpr(i16) = G_ZEXT %4(i1)")
        code += ["%22:vgpr(i16) = G_TRUNC %0(i32)"]
        for i in range(23, 29):
            code.append(f"%{i}:vgpr(i16) = G_ADD %{i-1}, %{i-1}")
        code.append("%29:vgpr(i16) = G_XOR %21, %28")
        if after:
            mask = 1 if name == "masked" else 2
            code += [f"%30:vgpr(i16) = G_CONSTANT i16 {mask}",
                     "%31:vgpr(i16) = G_AND %29, %30",
                     "%32:vcc(i1) = G_ICMP intpred(ne), %31(i16), %19"]
        else:
            code.append("%32:vcc(i1) = G_TRUNC %29(i16)")
        predicate = 32
    if after:
        high = "%12, %10" if name == "reversed" else "%10, %12"
        code += ["%5:vgpr(i32), %6:vgpr(i32) = G_UNMERGE_VALUES %2(i64)",
                 "%7:vgpr(i32) = G_SEXT_INREG %6, 9",
                 "%8:vgpr(i64) = G_MERGE_VALUES %5(i32), %7(i32)",
                 "%9:vgpr(i32), %10:vgpr(i32) = G_UNMERGE_VALUES %8(i64)",
                 "%11:vgpr(i32), %12:vgpr(i32) = G_UNMERGE_VALUES %3(i64)",
                 f"%13:vcc(i1) = G_FREEZE %{predicate}",
                 "%14:vgpr(i32) = G_SELECT %13(i1), %9, %11",
                 f"%15:vgpr(i32) = G_SELECT %13(i1), {high}",
                 "%16:vgpr(i64) = G_MERGE_VALUES %14(i32), %15(i32)"]
    else:
        code += ["%8:vgpr(i64) = G_SEXT_INREG %2, 41",
                 f"%16:vgpr(i64) = G_SELECT %{predicate}(i1), %8, %3"]
    code += ["%17:vgpr(i32), %18:vgpr(i32) = G_UNMERGE_VALUES %16(i64)",
             "$vgpr0 = COPY %17(i32)", "$vgpr1 = COPY %18(i32)",
             "SI_RETURN implicit $vgpr0, implicit $vgpr1"]
    return f"---\nname: {name}\nbody: |\n  bb.0:\n    " + "\n    ".join(code) + "\n...\n"


gm = ".lake/build/bin/gmir"
out = Path("split-select")
if sys.argv[1] == "prove":
    names = ("split", "reversed", "masked", "wrong_mask")
    header = '--- |\n  target triple = "amdgpu9.00"\n'
    header += "".join(f"  define void @{name}() {{ ret void }}\n" for name in names) + "...\n"
    paths = Path("select-old.mir"), Path("select-new.mir")
    for after, path in enumerate(paths):
        path.write_text(header + "".join(body(name, after) for name in names))
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", out],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    for name, status in zip(names, ("PROVED", "REFUTED") * 2, strict=True):
        row = rows[name]
        assert row["status"] == status and row["composition"] == "choice-freeze", row
        assert row["scope"] == "Function" and row["theorem"] == "programVerified"
        assert row["direction"] == "new_refines_old"
    counterexample(rows["wrong_mask"], [32] * 2, 2)
    before, after = rows["reversed"]["witness"][1]
    assert before[:2] == after[:2] == ["returns", "SI_RETURN"]
    assert before[2][0] == after[2][0] and before[2][1] != after[2][1]
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    assert replay["summary"]["proven"] == replay["summary"]["refuted"] == 2
