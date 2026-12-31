"""Check actual select folds and the contracts of their operands."""
import json
from pathlib import Path
import subprocess
import sys

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/GlobalISel"
folder = Path("select-folds")
REPEATED = "depends on a register without a value, and it has more than one use"


def check_pass():
    result = subprocess.run(
        [gm, "pass", source / "combine-fold-binop-into-select.mir",
         "--forward", "--strict-ci", "--no-cache", "--output", folder], stdout=subprocess.PIPE)
    assert result.returncode == 6, result.stdout
    report = json.loads(result.stdout)
    assert report["counts"] == {"PROVED": 44, "UNSUPPORTED": 1}
    run, = report["runs"]
    assert len(run["unchangedFunctions"]) == 10
    rows = run["functions"]
    # LLVM can give each use of the undefined lane another value.
    undef = rows.pop("fold_add_into_select_v2s32_nonsplat_undef")
    assert undef["status"] == "UNSUPPORTED" and "claim" not in undef
    assert undef["reason"].endswith(REPEATED), undef
    for row in rows.values():
        assert row["scope"] == "Function" and row["theorem"] == "programVerified"
        assert row["pairCheck"] == "pass" and row["direction"] == "new_refines_old"

    def binding(name):
        return json.loads((folder / f"binding-{rows[name]['index']}.json").read_bytes())

    assert binding("fold_ptr_add_into_select_p3_0")["exit"] == "virtual0.p3"
    rem = rows["fold_frem_into_select_s32_0"]
    assert ".arith .rem .single" in (folder / rem["claim"]).read_text()


def compare(name, old, new, code):
    paths = []
    for side, body in enumerate((old, new)):
        path = Path(f"{name}-{side}.mir")
        path.write_text(f"""--- |
  target triple = "amdgcn-amd-amdhsa"
  define void @{name}() #0 {{ ret void }}
  attributes #0 = {{ "target-cpu"="gfx1100" }}
...
---
name: {name}
body: |
  bb.0:
{body}
...
""")
        paths.append(path)
    result = subprocess.run([gm, "diff", *paths, "--forward", "--strict-ci",
                             "--output", name], capture_output=True)
    assert result.returncode == code, (result.stdout, result.stderr)
    return json.loads(result.stdout)["runs"][0]["functions"][name]


def check_controls():
    rem = """    %0:_(f32) = G_FCONSTANT float -4.0
    %1:_(f32) = G_FCONSTANT float 2.0
    %2:_(f32) = G_FREM %0, %1
    $vgpr0 = COPY %2(f32)"""
    row = compare("zero_sign", rem, rem.replace("G_FREM %0, %1", "G_FCONSTANT float 0.0"), 4)
    assert row["status"] == "REFUTED" and row["scope"] == "Function"
    # The function has no input, so there is only one witness.
    assert [end[2] for end in row["witness"][1]] == [[0x80000000], [0]]

    # Two uses of one undefined register can have two values, so the model with one value has no answer.
    shared = """    %x:_(i32) = G_IMPLICIT_DEF
    %r:_(<2 x i32>) = G_BUILD_VECTOR %x, %x
    S_ENDPGM 0, implicit %r"""
    split = shared.replace("    %r:", "    %y:_(i32) = G_IMPLICIT_DEF\n    %r:")
    row = compare("split_pick", shared, split.replace("%x, %x", "%x, %y"), 3)
    assert row["status"] == "UNSUPPORTED" and "claim" not in row
    assert row["reason"].endswith(REPEATED), row

    pointer = """    %p:_(p3) = G_CONSTANT i32 7
    S_ENDPGM 0, implicit %p"""
    row = compare("space", pointer, pointer.replace("p3", "p5"), 3)
    assert row["status"] == "UNSUPPORTED" and row["reason"] == "incomplete coverage", row
    assert row["structural"]["gaps"] == [["old", 1, "unpaired-event"], ["new", 1, "unpaired-event"]]


if sys.argv[1] == "prove":
    check_controls()
    check_pass()
else:
    for path in ("zero_sign", folder):
        replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", path]))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
