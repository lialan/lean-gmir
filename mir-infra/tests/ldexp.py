"""Check AMDGPU ldexp legalization, choice padding and FP mode guards."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AMDGPU/llvm.ldexp.ll"
evidence = Path("ldexp-pass")
negative = Path("ldexp-wrong")


def check_pass(report):
    assert report["counts"] == {"PROVED": 15}
    run, = report["runs"]
    assert len(run["unchangedFunctions"]) == 6
    assert len(run["functions"]) == 15
    for name, row in run["functions"].items():
        assert row["status"] == "PROVED" and row["scope"] == "Function"
        assert row["direction"] == "new_refines_old" and row["pairCheck"] == "pass"
        claim = (evidence / row["claim"]).read_text()
        assert "theorem programVerified" in claim and ".ldexp " in claim
        if name.startswith("test_ldexp_v3f16_"):
            assert "ChoicesSim.planned" in claim and "some (.pick " in claim


def check_diff(mode, path, code):
    before = Path("ldexp-before.mir")
    after = Path("ldexp-after.mir")
    before.write_text("""--- |
  target triple = "amdgpu11.00"
  define void @scale() { ret void }
...
---
name: scale
machineFunctionInfo:
  mode:
    ieee: true
body: |
  bb.0:
    liveins: $vgpr0
    %0:_(f32) = COPY $vgpr0
    %1:_(i32) = G_CONSTANT i32 1
    %2:_(f32) = G_FLDEXP %0, %1
    $vgpr0 = COPY %2
    SI_RETURN implicit $vgpr0
...
""")
    after.write_text(before.read_text().replace("i32 1", "i32 0").replace("ieee: true", mode))
    result = subprocess.run([gm, "diff", before, after, "--forward", "--strict-ci",
                             "--output", path], stdout=subprocess.PIPE)
    assert result.returncode == code, result.stdout
    row = json.loads(result.stdout)["runs"][0]["functions"]["scale"]
    if code == 3:
        assert row["status"] == "UNSUPPORTED"
        assert row["reason"] == "requires IEEE ldexp with preserved denormals"
    else:
        assert row["status"] == "REFUTED" and row["scope"] == "Function"
        assert row["direction"] == "new_refines_old"
        counterexample(row, [32], 1)


# The machine mode is ieee in each function, and the IR attribute has the same mode or another one. The operand of "up" and "mant" and
# the result of "down" are the least subnormal value. With "equal", both sides have the same call.
ATTRIBUTES = {"same": "", "sign": "denormal_fpenv(preservesign)", "zero": "denormal_fpenv(positivezero)", "dynamic": "denormal_fpenv(dynamic)"}
TINY, ONE = (f"%1:_(f32) = G_FCONSTANT float {x}" for x in ("f0x00000001", "1.0"))
SCALE = "%3:_(f32) = G_FLDEXP %1, %2"
PAIRS = {  # The old code, the new value, the answer if the modes agree, and the answer if they do not.
    "up": ([TINY, "%2:_(i32) = G_CONSTANT i32 149", SCALE], "1.0", "PROVED", "UNKNOWN"),
    "down": ([ONE, "%2:_(i32) = G_CONSTANT i32 -149", SCALE], "0.0", "REFUTED", "UNKNOWN"),
    "mant": ([TINY, "%3:_(f32) = G_INTRINSIC intrinsic(@llvm.amdgcn.frexp.mant), %1"], "0.5", "PROVED", "UNSUPPORTED"),
    "equal": (["%0:_(i32) = COPY $vgpr0", "%1:_(f32) = G_BITCAST %0", "%2:_(i32) = G_CONSTANT i32 3", SCALE], None, "PROVED", "PROVED"),
}


def check_attributes():
    names = [(f"{pair}_{mode}", pair, mode) for pair in PAIRS for mode in ATTRIBUTES]
    paths = Path("ldexp-mode-old.mir"), Path("ldexp-mode-new.mir")
    for side, path in enumerate(paths):
        text = '--- |\n  target triple = "amdgcn-amd-amdhsa"\n'
        for name, _, mode in names:
            text += f'  define void @{name}() {ATTRIBUTES[mode]} "target-cpu"="gfx1100" {{ ret void }}\n'
        for name, pair, _ in names:
            code, value, *_ = PAIRS[pair]
            if side:
                # The new side of "equal" has one more instruction, and nothing uses it.
                code = [f"%3:_(f32) = G_FCONSTANT float {value}"] if value else [*code, "%4:_(i32) = G_ADD %2, %2"]
            text += f"...\n---\nname: {name}\nmachineFunctionInfo:\n  mode:\n    ieee: true\nbody: |\n  bb.0:\n    liveins: $vgpr0\n"
            text += "".join(f"    {line}\n" for line in [*code, "$vgpr0 = COPY %3", "SI_RETURN implicit $vgpr0"])
        path.write_text(text + "...\n")
    result = subprocess.run([gm, "diff", *paths, "--forward", "--output", "ldexp-modes"], stdout=subprocess.PIPE)
    assert result.returncode == 4, result.stdout
    rows = json.loads(result.stdout)["runs"][0]["functions"]
    assert rows.keys() == {name for name, _, _ in names}
    for name, pair, mode in names:
        *_, agree, differ = PAIRS[pair]
        assert rows[name]["status"] == (agree if mode == "same" else differ), (name, rows[name])
        if rows[name]["status"] == "UNSUPPORTED":
            assert rows[name]["reason"] == "unsupported floating-point environment", (name, rows[name])


if sys.argv[1] == "prove":
    check_pass(json.loads(subprocess.check_output(
        [gm, "pass", source, "--pass", "legalizer", "--run",
         "llc -global-isel=1 -mtriple=amdgpu11.00 -mattr=+real-true16 %s",
         "--strict-ci", "--output", evidence])))
    check_diff("ieee: true", negative, 4)
    check_diff("ieee: false", "ldexp-no-ieee", 3)
    check_diff("fp32-input-denormals: false", "ldexp-flush-input", 3)
    check_diff("fp32-output-denormals: false", "ldexp-flush-output", 3)
    check_attributes()
else:
    for path in (evidence, negative, "ldexp-modes"):
        result = json.loads(subprocess.check_output(
            [gm, "replay", "--strict", "--evidence", path]))
        assert result["status"] == "ACCEPTED" and result["libraryChecks"] == 1
