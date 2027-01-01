"""Check regrouped lanes, floating immediate bits and high SIMD registers."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"
name = "combine-unmerge"

if sys.argv[1] == "prove":
    path = source / (name + ".mir")
    command, = [line[7:] for line in path.read_text().splitlines() if line.startswith("# RUN: ")]
    result = subprocess.run([gm, "pass", path, "--run", command, "--strict-ci", "--no-cache",
                             "--output", name], stdout=subprocess.PIPE)
    assert result.returncode == 6, result.stdout
    report = json.loads(result.stdout)
    assert report["counts"] == {"PROVED": 16, "UNSUPPORTED": 4}
    rows = report["runs"][0]["functions"]
    for suffix in ("cst", "fpcst", "merge_incompatible_types_but_same_size", "zext_to_zext",
                   # These return undefined values, and each of them has one use.
                   "merge", "merge_3ops", "build_vector", "buildvector_3ops", "bitcast_merge"):
        row = rows["test_combine_unmerge_" + suffix]
        assert row["status"] == "PROVED" and row["pairCheck"] == "pass", row
        assert row["scope"] == "Function" and row["theorem"] == "programVerified"
        assert row["direction"] == "new_refines_old"
    index = rows["test_combine_unmerge_cst"]["index"]
    binding = json.loads(Path(name, f"binding-{index}.json").read_bytes())
    assert binding["exit"].split(",") == [f"B{i}" for i in range(16)]
    assert all(len(program["observations"]) == 16 for program in binding["programs"])

    paths = Path("old.mir"), Path("new.mir")
    for after, path in enumerate(paths):
        path.write_text(f"""--- |
  target triple = "aarch64"
  define void @high() {{ ret void }}
  define void @alias() {{ ret void }}
...
---
name: high
body: |
  bb.0:
    %c:_(i64) = G_FCONSTANT double 0x000{5 if after else 4}000300020001
    %a:_(i16), %b:_(i16), %d:_(i16), %e:_(i16) = G_UNMERGE_VALUES %c
    $h0 = COPY %a
    $h31 = COPY %e
    RET_ReallyLR implicit $h0
...
---
name: alias
body: |
  bb.0:
    %a:_(i16) = G_CONSTANT i16 {after}
    %b:_(i8) = G_TRUNC %a
    $h15 = COPY %a
    $b15 = COPY %b
    RET_ReallyLR implicit $b15
...
""")
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                             "--output", "high"], stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows["high"]["status"] == "REFUTED" and rows["high"]["scope"] == "Function"
    assert rows["high"]["witness"] == [[], [[1, 1], [4, 5]]], rows
    assert rows["alias"]["status"] == "UNSUPPORTED"
    assert rows["alias"]["reason"] == "overlapping output registers"
else:
    for evidence in (name, "high"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", evidence]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(evidence, "report.json").read_bytes())["summary"]
