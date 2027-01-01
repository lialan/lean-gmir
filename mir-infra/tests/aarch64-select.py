"""Check mixed AArch64 GPR constraints without losing select conditions."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = (Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen"
          / "AArch64/GlobalISel/prelegalizercombiner-select.mir")
output = "aarch64-select"

if sys.argv[1] == "prove":
    # Keep the upstream controls. In the extra case the two arms differ,
    # so replacing the select with its true arm is observable.
    text = source.read_text()
    start = text.index("---\nname:")
    first = text[start:text.index("...", start)]
    assert first.count("= G_SELECT") == 1
    first = first.replace("self", "different").replace(", %a, %a", ", %a, %cond_wide")
    text = text.replace("\n...", "\n  define void @different() { ret void }\n...", 1)
    test = Path("select.mir")
    test.write_text(text + "\n" + first + "...\n")
    run = subprocess.run([gm, "verify", "--mir-checks", test, "--strict-ci",
                          "--output", output], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    report = json.loads(run.stdout)
    assert report["counts"] == {"PROVED": 4, "REFUTED": 1}
    assert report["runs"][0]["unchangedFunctions"] == [
        "self_not_equivalent_overwrite_w0", "self_not_equivalent_overwrite_w0_implicit"]
    rows = report["runs"][0]["functions"]
    assert rows["different"]["basis"] == "function-refutation"
    # Each witness that Lean accepts is correct. Strict replay checks it again.
    (old, new), = rows["different"]["witness"][1]
    assert old != new and rows["different"]["witnessSearch"]
    # Keep the first counterexample. It has a nonzero input, so the search is open.
    run = subprocess.run([gm, "verify", "--mir-checks", test, "--strict-ci", "--no-cache",
                          "--witness-queries", "0", "--output", "select-first"], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    row = json.loads(run.stdout)["runs"][0]["functions"]["different"]
    assert row["status"] == "REFUTED" and row["witnessSearch"] == "not proved least: query limit", row
    for name in ("self", "self_with_copy", "self_not_equivalent_different_copies",
                 "self_with_assert_zext"):
        assert rows[name]["theorem"] == "programVerified"
        assert rows[name]["scope"] == "Function"
    test.write_text(test.read_text().replace(":gpr(i32)", ":fpr(i32)"))
    report = json.loads(subprocess.check_output([gm, "verify", "--mir-checks", test, "--diff-only", "--output", "select-fpr"]))
    # The register bank FPR has a model for a value of at most 128 bits.
    rows = report["runs"][0]["functions"]
    assert len(rows) == 5
    for row in rows.values():
        assert json.loads(Path(f"select-fpr/binding-{row['index']}.json").read_text())["kind"] == "Rule", row
    path = source.with_name("combine-select-zero.mir")
    command, = [line[7:] for line in path.read_text().splitlines() if line.startswith("# RUN: ")]
    report = json.loads(subprocess.check_output(
        [gm, "pass", path, "--run", command, "--strict-ci", "--no-cache", "--output", "zero"]))
    assert report["counts"] == {"PROVED": 3}
    for row in report["runs"][0]["functions"].values():
        assert row["pairCheck"] == "pass" and row["scope"] == "Function"
        assert row["direction"] == "new_refines_old" and row["theorem"] == "programVerified"

    # A nonzero lane with bit zero clear still selects the true arm.
    paths = Path("before.mir"), Path("after.mir")
    for after, path in enumerate(paths):
        path.write_text(f"""--- |
  target triple = "aarch64"
  define void @nonzero() {{ ret void }}
  define void @wide_scalar() {{ ret void }}
  define void @wide_exact() {{ ret void }}
  define void @extra_flag() {{ ret void }}
...
---
name: nonzero
body: |
  bb.0:
    %zero:_(i32) = G_CONSTANT i32 0
    %two:_(i32) = G_CONSTANT i32 2
    %mask:_(<2 x i32>) = G_BUILD_VECTOR %zero, %two
    %true:_(<2 x i32>) = G_SPLAT_VECTOR %two
    %false:_(<2 x i32>) = G_SPLAT_VECTOR %zero
    %r:_(<2 x i32>) = {'COPY %false' if after else 'G_SELECT %mask, %true, %false'}
    $d0 = COPY %r
    RET_ReallyLR implicit $d0
...
---
name: wide_scalar
body: |
  bb.0:
    %c:_(i8) = G_CONSTANT i8 2
    %t:_(i32) = G_CONSTANT i32 7
    %f:_(i32) = G_CONSTANT i32 3
    %r:_(i32) = {'COPY %f' if after else 'G_SELECT %c, %t, %f'}
    $w0 = COPY %r
    RET_ReallyLR implicit $w0
...
---
name: wide_exact
body: |
  bb.0:
    %c:_(i8) = G_CONSTANT i8 2
    %t:_(i32) = G_CONSTANT i32 7
    %f:_(i32) = G_CONSTANT i32 3
    %r:_(i32) = {'COPY %f' if after else 'exact G_SELECT %c, %t, %f'}
    $w0 = COPY %r
    RET_ReallyLR implicit $w0
...
---
name: extra_flag
body: |
  bb.0:
    %c:_(i8) = G_CONSTANT i8 2
    %t:_(i32) = G_CONSTANT i32 7
    %f:_(i32) = G_CONSTANT i32 3
    %r:_(i32) = {'COPY %t' if after else 'nsw exact G_SELECT %c, %t, %f'}
    $w0 = COPY %r
    RET_ReallyLR implicit $w0
...
""")
    run = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci", "--no-cache",
                          "--output", "nonzero"], stdout=subprocess.PIPE)
    assert run.returncode == 4, run.stdout
    rows = json.loads(run.stdout)["runs"][0]["functions"]
    row = rows["wide_scalar"]
    assert row["scope"] == "Function" and row["status"] == "REFUTED", row
    assert row["witness"] == [[], [[7, 3]]], row
    # No model reads exact on a select, so the old result can be poison.
    row = rows["wide_exact"]
    assert row["status"] == "UNKNOWN" and row["ignoredFlag"] == "exact on G_SELECT", row
    assert row["reason"] == ("no proof, and no counterexample because the tool has no model of a flag of the old side that can make the "
                             "result poison: exact on G_SELECT"), row
    row = rows["extra_flag"]
    assert row["status"] == "UNSUPPORTED" and row["reason"] == "unsupported G_SELECT: instruction flags", row
    row = rows["nonzero"]
    assert row["status"] == "REFUTED" and row["witness"] == [[], [[0, 0], [2, 0]]], row
else:
    for name in (output, "select-first", "zero", "nonzero"):
        result = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
        assert result["summary"] == json.loads(Path(name, "report.json").read_bytes())["summary"]
