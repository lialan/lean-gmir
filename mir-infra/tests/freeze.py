"""Keep inserted freezes nondeterministic and check all returned words."""
import json
from pathlib import Path
import subprocess
import sys


def wide_body(name, after):
    # Eight independent outputs, with more than 128 scalar instructions.
    regs = [f"$vgpr{i}" for i in range(8)]
    code = ["liveins: " + ", ".join(regs), "%0:vgpr(i32) = G_CONSTANT i32 1"]
    writes = []
    for i, reg in enumerate(regs):
        src = 1 + 19 * i
        code.append(f"%{src}:vgpr(i32) = COPY {reg}")
        if after:
            code.append(f"%{src+1}:vgpr(i32) = G_FREEZE %{src}")
            src += 1
        for _ in range(17):
            code.append(f"%{src+1}:vgpr(i32) = G_ADD %{src}, %0")
            src += 1
        if after and i == 7 and name == "wrong_last":
            src -= 1
        writes.append(f"{reg} = COPY %{src}(i32)")
    code.extend(writes)
    code.append("SI_RETURN " + ", ".join("implicit " + reg for reg in regs))
    return f"---\nname: {name}\nbody: |\n  bb.0:\n    " + "\n    ".join(code) + "\n...\n"


def body(name, after):
    if name in ("wide", "wrong_last"):
        return wide_body(name, after)
    code = ["liveins: $vgpr0", "%0:vgpr(i32) = COPY $vgpr0"]
    value = "%0"
    if after:
        code.append("%1:vgpr(i32) = G_FREEZE %0")
        value = "%1"
    if name == "signed":
        code.append(f"%4:vgpr(i8) = G_TRUNC {value}(i32)")
        if not after:
            code.append("%5:vgpr(i16) = G_ANYEXT %4(i8)")
        src = "%4(i8)" if after else "%5(i16)"
        code.append(f"%6:vgpr(i32) = G_SEXT {src}")
        value = "%6"
    # Zero and one agree on both bounds. A larger input must distinguish them.
    bound = name == "wrong_bound"
    opcode = "G_UMIN" if bound else "G_ADD"
    constant = (6 if after else 7) if bound else 1
    code += [f"%2:vgpr(i32) = G_CONSTANT i32 {constant}",
             f"%3:vgpr(i32) = {opcode} {value}, %2",
             f"$vgpr0 = COPY {value}(i32)",
             "$vgpr1 = COPY " + (value if after and name == "wrong" else "%3") + "(i32)",
             "SI_RETURN implicit $vgpr0, implicit $vgpr1"]
    return f"---\nname: {name}\nbody: |\n  bb.0:\n    " + "\n    ".join(code) + "\n...\n"


gm = ".lake/build/bin/gmir"
out = Path("freeze")
if sys.argv[1] == "prove":
    names = ("shared", "signed", "wrong", "wide", "wrong_last", "wrong_bound")
    header = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    header += "".join(f"  define void @{name}() #0 {{ ret void }}\n" for name in names)
    header += '  attributes #0 = { "target-cpu"="gfx1100" }\n...\n'
    paths = Path("freeze-old.mir"), Path("freeze-new.mir")
    for after, path in enumerate(paths):
        path.write_text(header + "".join(body(name, after) for name in names))
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--output", out],
                            stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    statuses = ("PROVED", "PROVED", "REFUTED", "PROVED", "REFUTED", "REFUTED")
    for name, status in zip(names, statuses, strict=True):
        row = rows[name]
        assert row["composition"] == "choice-freeze" and row["status"] == status, row
        assert row["scope"] == "Function" and row["theorem"] == "programVerified"
    assert "ChoicesSim.insertFreezes" in (out / rows["shared"]["claim"]).read_text()
    assert "Fix.extend true" in (out / rows["signed"]["claim"]).read_text()
    before, after = rows["wrong_last"]["witness"][1]
    assert before[2] == [17] * 8 and after[2] == [17] * 7 + [16]
    before, after = rows["wrong_bound"]["witness"][1]
    assert before[2][1] == 7 and after[2][1] == 6
    assert rows["wrong"]["witness"][1] == [
        ["returns", "SI_RETURN", [0, 1]], ["returns", "SI_RETURN", [0, 0]]]
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
    assert replay["summary"]["proven"] == 3 and replay["summary"]["refuted"] == 3
