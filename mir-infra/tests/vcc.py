"""Exercise per-lane VCC conditions and reject a varying SGPR result."""
import json
from pathlib import Path
import subprocess
import sys


def scalar_condition(name, after):
    lines = ["liveins: $sgpr0, $sgpr1", "%0:sgpr(i32) = COPY $sgpr0",
             "%1:sgpr(i32) = COPY $sgpr1"]
    if after:
        pred = "ugt" if name == "scc_wrong" else "ult"
        mask = 2 if name == "scc_high" else 1
        src = "%0" if name == "scc_high" else "%2"
        lines += [f"%2:sgpr(i32) = G_ICMP intpred({pred}), %0(i32), %1",
                  f"%3:sgpr(i32) = G_CONSTANT i32 {mask}",
                  f"%4:sgpr(i32) = G_AND {src}, %3",
                  "%5:sgpr(i32) = G_SELECT %4(i32), %0, %1"]
    else:
        lines += ["%2:sgpr(i1) = G_ICMP intpred(ult), %0(i32), %1",
                  "%5:sgpr(i32) = G_SELECT %2(i1), %0, %1"]
    lines += ["$sgpr0 = COPY %5(i32)", "SI_RETURN implicit $sgpr0"]
    props = "legalized: true\nregBankSelected: true\n"
    return f"---\nname: {name}\n{props}body: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


def broadcast(name, after):
    lines = ["liveins: $sgpr0, $vgpr0", "%0:sgpr(i32) = COPY $sgpr0",
             "%1:vgpr(i32) = COPY $vgpr0", "%2:sgpr(i32) = G_CONSTANT i32 0"]
    if after:
        pred = "ne" if name == "broadcast_wrong" else "eq"
        src = "%1" if name == "broadcast_varying" else "%3"
        mask = 2 if name == "broadcast_high" else 1
        lines += ["%3:vgpr(i32) = COPY %0(i32)", "%4:vgpr(i32) = COPY %2(i32)",
                  f"%5:vcc(i1) = G_ICMP intpred({pred}), {src}(i32), %4",
                  "%6:sgpr(i32) = G_AMDGPU_COPY_SCC_VCC %5(i1)",
                  f"%7:sgpr(i32) = G_CONSTANT i32 {mask}",
                  "%8:sgpr(i32) = G_AND %6, %7",
                  "%9:vcc(i1) = G_AMDGPU_COPY_VCC_SCC %8(i32)"]
    else:
        lines += ["%9:sgpr(i1) = G_ICMP intpred(eq), %0(i32), %2",
                  "%6:sgpr(i32) = G_ZEXT %9(i1)"]
    lines += ["%10:vgpr(i32) = G_SELECT %9(i1), %1, %2", "$vgpr0 = COPY %10(i32)"]
    if name == "broadcast_scalar":
        lines += ["$sgpr0 = COPY %6(i32)", "SI_RETURN implicit $vgpr0, implicit $sgpr0"]
    else:
        lines.append("SI_RETURN implicit $vgpr0")
    props = "legalized: true\nregBankSelected: true\n"
    return f"---\nname: {name}\n{props}body: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


def body(name, after):
    if name.startswith("broadcast"):
        return broadcast(name, after)
    if name.startswith("scc_"):
        return scalar_condition(name, after)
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
    names = ("copied", "changed", "scalar", "scc_mask", "scc_wrong", "scc_high",
             "broadcast", "broadcast_wrong", "broadcast_high", "broadcast_varying",
             "broadcast_scalar")
    header = '--- |\n  target triple = "amdgpu9.00"\n'
    header += "".join(f"  define void @{name}() {{ ret void }}\n" for name in names) + "...\n"
    paths = Path("vcc-old.mir"), Path("vcc-new.mir")
    for after, path in enumerate(paths):
        path.write_text(header + "".join(body(name, after) for name in names))
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", out],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    for name, status in (("copied", "PROVED"), ("changed", "REFUTED"),
                         ("scc_mask", "PROVED"), ("scc_wrong", "REFUTED"),
                         ("broadcast", "PROVED"), ("broadcast_wrong", "REFUTED")):
        row = rows[name]
        assert row["status"] == status and row["scope"] == "Function", row
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"
    for name, reason in (("broadcast_high", "requires masked uniform SCC predicate"),
                         ("broadcast_varying", "requires uniform VCC comparison"),
                         ("broadcast_scalar", "requires active VGPR observations")):
        assert rows[name]["status"] == "UNSUPPORTED" and rows[name]["reason"] == reason, rows[name]
    (x, y), outputs = rows["broadcast_wrong"]["witness"]
    assert y != 0 and outputs == [[y if x == 0 else 0, y if x != 0 else 0]]
    (x, y), outputs = rows["scc_wrong"]["witness"]
    assert x != y and outputs == [[min(x, y), max(x, y)]]
    assert rows["scc_high"]["status"] == "UNSUPPORTED", rows["scc_high"]
    assert rows["scc_high"]["reason"] == "width or use"
    (scalar, vector), outputs = rows["changed"]["witness"]
    assert vector < scalar and outputs == [[scalar, vector]]
    assert rows["scalar"]["status"] == "UNSUPPORTED"
    assert rows["scalar"]["reason"] == "lane-varying input to scalar bank"
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    assert replay["summary"]["proven"] == replay["summary"]["refuted"] == 3
