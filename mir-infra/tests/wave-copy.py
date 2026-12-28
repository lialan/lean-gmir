"""Check interleaved VGPR copies, converged reads and SGPR writes."""
import json
from pathlib import Path
import subprocess
import sys


def body(name, copy=False, last="%0"):
    lines = ["liveins: $vgpr0, $vgpr1", "%0:vgpr(i32) = COPY $vgpr0",
             "%1:vgpr(i32) = COPY $vgpr1"]
    if name == "clobbered":
        lines[0] += ", $sgpr0"
    if name == "large":
        for i in range(65):
            src = "%0" if i == 0 else f"%{i + 19}"
            lines.append(f"%{i + 20}:vgpr(i32) = G_ADD {src}, %1")
    for i in range(5):
        src = "%84" if name == "large" and i == 0 else f"%{i % 2}"
        if copy:
            lines.append(f"%{10+i}:vgpr(i32) = COPY {last if i == 4 else src}")
            src = f"%{10+i}"
        lines.append(f"%{2+i}:sgpr(i32) = G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.readfirstlane), {src}(i32)")
        lines.append(f"$sgpr{i} = COPY %{2+i}(i32)")
    lines.append("SI_RETURN_TO_EPILOG " + ", ".join(f"implicit $sgpr{i}" for i in range(5)))
    return f"---\nname: {name}\nbody: |\n  bb.0:\n    " + "\n    ".join(lines) + "\n...\n"


gm = ".lake/build/bin/gmir"
out = Path("wave-copy")
if sys.argv[1] == "prove":
    cases = {"interleaved": "%0", "wrong_last": "%1", "clobbered": "$sgpr0", "broadcast": "%2",
             "large": "%0"}
    header = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    header += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in cases)
    header += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    before, after = Path("wave-before.mir"), Path("wave-after.mir")
    before.write_text(header + "".join(body(name) for name in cases))
    after.write_text(header + "".join(body(name, True, last) for name, last in cases.items()))
    result = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci", "--output", out],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    good = rows["interleaved"]
    assert good["status"] == "PROVED" and good["theorem"] == "programVerified"
    assert good["wave"]["selectors"] == [None] * 5
    binding = json.loads((out / f"binding-{good['index']}.json").read_bytes())
    assert all(len(p["observations"]) == 5 for p in binding["programs"])
    large = rows["large"]
    assert large["status"] == "PROVED" and large["theorem"] == "programVerified"
    binding = json.loads((out / f"binding-{large['index']}.json").read_bytes())
    assert len(binding["dag"]["nodes"]) == 65
    bad = rows["wrong_last"]
    assert bad["status"] == "REFUTED" and bad["scope"] == "Function"
    (x, y), outputs = bad["witness"]
    assert x != y and outputs == [[x, x], [y, y], [x, x], [y, y], [x, y]]
    for name, reason in (("clobbered", "nonterminal physical write"), ("broadcast", "wave source")):
        assert rows[name]["status"] == "UNSUPPORTED" and rows[name]["reason"] == reason, rows[name]
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"]["proven"] == 2 and result["summary"]["refuted"] == 1
