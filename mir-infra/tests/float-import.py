"""Check all seventeen physical outputs, including signaling NaN payloads."""
import json
from pathlib import Path
import runpy
import subprocess
import sys

gm = ".lake/build/bin/gmir"
fixtures = runpy.run_path(str(Path(__file__).resolve().parents[2] / "tests/float_cases.py"))
cases = {k: v for k, v in fixtures["build"]().items() if k.startswith("import_")}


def module(side):
    text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
    for name in cases:
        text += f'  define void @{name}() "target-cpu"="gfx1250" "target-features"="+wavefrontsize32" {{ ret void }}\n'
    for name, case in cases.items():
        text += f"...\n---\nname: {name}\nbody: |\n  bb.0:\n"
        text += "".join(f"    {line}\n" for line in case[side])
    path = Path(f"import-{side}.mir")
    path.write_text(text + "...\n")
    return path


if sys.argv[1] == "prove":
    p = subprocess.run([gm, "diff", module(1), module(2), "--forward", "--strict-ci",
                        "--output", "float-import"], text=True, capture_output=True)
    assert p.returncode == 4, (p.stdout, p.stderr)
    rows = json.loads(p.stdout)["runs"][0]["functions"]
    assert rows.keys() == cases.keys()
    for name, row in rows.items():
        assert row["scope"] == "Function" and row["status"] == cases[name][-1], row
        if row["status"] == "REFUTED":
            ty = name.split("_")[-1]
            bits = fixtures["boundary"](ty)
            quiet = 1 << (fixtures["FRACTION"][ty] - 1)
            pairs = [[x, x | quiet if i == 14 else x] for i, x in enumerate(bits)]
            assert row["witness"] == [[], pairs], row
else:
    replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", "float-import"]))
    assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
