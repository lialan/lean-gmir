"""Check AArch64 vector element operations and physical result views."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"
insert = "legalize-insert-vector-elt"
extract = "combine-extract-vec-elt"
legalize = "legalize-extract-vector-elt"
negative = "element-errors"


def run(name, code, *args):
    result = subprocess.run([gm, *args, "--strict-ci", "--no-cache", "--output", name],
                            stdout=subprocess.PIPE)
    assert result.returncode == code, result.stdout
    return json.loads(result.stdout)


if sys.argv[1] == "prove":
    paths = Path("elements-old.mir"), Path("elements-new.mir")
    for after, path in enumerate(paths):
        path.write_text(f"""--- |
  target triple = "aarch64"
  define void @pointer_lane() {{ ret void }}
  define void @word_return() {{ ret void }}
...
---
name: pointer_lane
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $q0
    %0:_(<2 x p0>) = COPY $q0
    %1:_(i64) = G_CONSTANT i64 {after}
    %2:_(p0) = G_EXTRACT_VECTOR_ELT %0, %1
    $x0 = COPY %2
    RET_ReallyLR
...
---
name: word_return
body: |
  bb.0:
    %0:_(i32) = G_CONSTANT i32 {after - 1}
    $w0 = COPY %0
    RET_ReallyLR implicit $x0
...
""")
    report = run(negative, 4, "diff", *paths, "--forward")
    assert report["counts"] == {"REFUTED": 2}
    rows = report["runs"][0]["functions"]
    for row in rows.values():
        assert row["scope"] == "Function" and row["direction"] == "new_refines_old"
    inputs, outputs = rows["pointer_lane"]["witness"]
    assert outputs == [inputs] and inputs[0] is not None and inputs[0] != inputs[1]
    assert rows["word_return"]["witness"] == [[], [[2**32 - 1, 0]] * 2]

    report = run(insert, 6, "pass", source / (insert + ".mir"))
    assert report["counts"] == {"PROVED": 10, "UNSUPPORTED": 1}
    rows = report["runs"][0]["functions"]
    assert rows["v3s8_crash"]["status"] == "UNSUPPORTED"
    index = rows["v8s8"]["index"]
    binding = json.loads(Path(insert, f"binding-{index}.json").read_bytes())
    assert binding["entry"] == [[f"D0[{i}:8xi8]", i] for i in range(8)]
    for program in binding["programs"]:
        assert program["observations"] == [[8, 1048576 + i] for i in range(8)]

    report = run(extract, 0, "pass", source / (extract + ".mir"))
    assert report["counts"] == {"PROVED": 22}
    rows = report["runs"][0]["functions"]
    for row in rows.values():
        assert row["status"] == "PROVED" and row["scope"] == "Function"
        assert row["theorem"] == "programVerified" and row["pairCheck"] == "pass"
        assert row["direction"] == "new_refines_old"
    row = rows["extract_from_index_undef"]
    binding = json.loads(Path(extract, f"binding-{row['index']}.json").read_bytes())
    assert binding["pickWitnesses"] == [["lit", 64, "f" * 16]]
    assert binding["dag"]["inputs"] == [64, 64, 64]
    claim = Path(extract, row["claim"]).read_text()
    assert "(.lit 0xffffffffffffffff)" in claim and "ChoicesSim.planned" in claim
    index = rows["extract_from_build_vector_trunc_const2"]["index"]
    binding = json.loads(Path(extract, f"binding-{index}.json").read_bytes())
    assert binding["exit"] == "W0,X0"
    for program in binding["programs"]:
        assert [w for w, _ in program["observations"]] == [32, 64]
        assert program["insts"][-1][3] == "G_ZEXT"

    report = run(legalize, 6, "pass", source / (legalize + ".mir"))
    assert report["counts"] == {"PROVED": 10, "UNSUPPORTED": 10}
    rows = report["runs"][0]["functions"]
    for name in ("test_eve_v2s1", "test_eve_v4s1", "test_eve_v8s1", "test_eve_v16s1",
                 "test_eve_v4p0"):
        row = rows[name]
        assert row["status"] == "PROVED" and row["scope"] == "Function"
        assert row["theorem"] == "programVerified" and row["pairCheck"] == "pass"
    index = rows["test_eve_v16s1"]["index"]
    binding = json.loads(Path(legalize, f"binding-{index}.json").read_bytes())
    assert binding["widths"] == [8] * 32 and binding["fixExtensions"] == "paired"
    assert binding["dag"]["inputs"] == [8] * 32 + [64]
    for program, low in zip(binding["effects"], [1, 8], strict=True):
        choices = [i for i in program["insts"] if i[3] == "G_ANYEXT"]
        assert len(choices) == 1 and choices[0][4][0][1] == low
    row = rows["test_eve_v4p0"]
    binding = json.loads(Path(legalize, f"binding-{row['index']}.json").read_bytes())
    assert binding["widths"] == [64] and binding["dag"]["inputs"] == [64] * 3
    assert binding["pickWitnesses"] == [["in", 1, 64], ["in", 2, 64]] * 2
    for program, count in zip(binding["effects"], [4, 2], strict=True):
        assert sum(i[3] == "G_IMPLICIT_DEF" for i in program["insts"]) == count
else:
    for name, count in [(negative, 2), (insert, 10), (extract, 22), (legalize, 10)]:
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"]["refuted" if name == negative else "proven"] == count
