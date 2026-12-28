"""Check floating constants, conversion choices and all physical outputs."""
import json
from pathlib import Path
import runpy
import subprocess
import sys

gm = ".lake/build/bin/gmir"
fixtures = runpy.run_path(str(Path(__file__).resolve().parents[2] / "tests/float_cases.py"))
# The undef operand is invalid MIR. Exercise valid straight-line pairs here.
cases = {k: v for k, v in fixtures["build"]().items()
         if k != "undef_operand" and "branch" not in k}


def module(side):
    text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    for name in cases:
        text += f'  define void @{name}() "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" {{ ret void }}\n'
    for name, case in cases.items():
        text += f"...\n---\nname: {name}\nbody: |\n"
        lines = case[side]
        if not lines[0].startswith("bb."):
            lines = ["bb.0:", *lines]
        text += "".join(("  " if line.startswith("bb.") else "    ") + line + "\n" for line in lines)
    path = Path(f"import-{side}.mir")
    path.write_text(fixtures["declared"](text + "...\n"))
    return path


if sys.argv[1] == "prove":
    p = subprocess.run([gm, "diff", module(1), module(2), "--forward", "--strict-ci",
                        "--output", "float-import"], text=True, capture_output=True)
    assert p.returncode == 4, (p.stdout, p.stderr)
    rows = json.loads(p.stdout)["runs"][0]["functions"]
    assert rows.keys() == cases.keys()
    for name, row in rows.items():
        want = cases[name][-1]
        if name == "neg_s16":
            # Negating the sign bit twice works for either 16-bit format.
            want = "PROVED"
        if want not in ("PROVED", "REFUTED"):
            assert row["status"] == ("UNKNOWN" if want is None else "UNSUPPORTED"), row
            continue
        assert row["scope"] == "Function" and row["status"] == want, row
        assert row["direction"] == "new_refines_old"
        if name.startswith("import_quieted_"):
            ty = name.split("_")[-1]
            bits = fixtures["boundary"](ty)
            quiet = 1 << (fixtures["FRACTION"][ty] - 1)
            pairs = [[x, x | quiet if i == 14 else x] for i, x in enumerate(bits)]
            assert row["witness"] == [[], pairs], row
    assert rows["vector_f16"]["exit"] == "VGPR0[0:2xi16],VGPR0[1:2xi16]"
    assert rows["fused"]["profile"] == "amdgpu-fp-choice/v1"
    before, after = rows["split"]["witness"][1]
    assert before[2][0] == before[2][1] and after[2][0] != after[2][1]
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "float-import"]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
