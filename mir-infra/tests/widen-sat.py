"""Check widened scalar and packed saturation across AMDGPU bank legalization."""
import json
from pathlib import Path
import subprocess
import sys


gm = ".lake/build/bin/gmir"
out = Path("widen-sat")
if sys.argv[1] == "prove":
    src = Path("widen-sat.ll")
    src.write_text("""
declare i7 @llvm.sadd.sat.i7(i7, i7)
declare <2 x i8> @llvm.sadd.sat.v2i8(<2 x i8>, <2 x i8>)

define amdgpu_ps i7 @narrow(i7 inreg %a, i7 inreg %b) {
  %sum = call i7 @llvm.sadd.sat.i7(i7 %a, i7 %b)
  ret i7 %sum
}

define amdgpu_ps i16 @packed(i16 inreg %a, i16 inreg %b) {
  %x = bitcast i16 %a to <2 x i8>
  %y = bitcast i16 %b to <2 x i8>
  %sum = call <2 x i8> @llvm.sadd.sat.v2i8(<2 x i8> %x, <2 x i8> %y)
  %bits = bitcast <2 x i8> %sum to i16
  ret i16 %bits
}
""")
    paths = []
    for stop in ("before", "after"):
        path = Path(f"widen-sat-{stop}.mir")
        subprocess.run([".build/mir/mir-llc", "-global-isel", "-mtriple=amdgpu8.03-amd-amdpal",
                        f"-stop-{stop}=amdgpu-reg-bank-legalize", src, "-o", path], check=True)
        paths.append(path)
    result = json.loads(subprocess.check_output(
        [gm, "diff", *paths, "--forward", "--strict-ci", "--output", out]))
    rows = result["runs"][0]["functions"]
    for name, choices in (("narrow", 9), ("packed", 16)):
        row = rows[name]
        assert row["status"] == "PROVED" and row["scope"] == "Function", row
        assert row["theorem"] == "programVerified" and row["direction"] == "new_refines_old"
        binding = json.loads((out / f"binding-{row['index']}.json").read_bytes())
        assert binding["fixExtensions"] == "paired"
        assert [sum(i[3] == "G_ANYEXT" for i in p["insts"]) for p in binding["effects"]] == [1, choices]
else:
    result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", out]))
    assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
    assert result["summary"]["proven"] == 2
