"""Check scalar comparison lowering, NZCV uses and physical writes in isolation."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from refuted import counterexample

gm = ".lake/build/bin/gmir"
source = Path(__file__).resolve().parents[2] / ".build/llvm/src/llvm/test/CodeGen/AArch64/GlobalISel"
cases = {"fold-select": 3, "fold-fp-select": 11, "select-fcmp": 6}


def run(name, code, *args):
    result = subprocess.run([gm, *args, "--strict-ci", "--no-cache", "--output", name],
                            stdout=subprocess.PIPE)
    assert result.returncode == code, result.stdout
    return json.loads(result.stdout)["runs"][0]["functions"]


def check_passes():
    for name, count in cases.items():
        path = source / (name + ".mir")
        command = next(line[7:] for line in path.read_text().splitlines() if line.startswith("# RUN: "))
        partial = name == "fold-fp-select"
        rows = run(name, 6 if partial else 0, "pass", path, "--run", command)
        if partial:
            call = rows.pop("copy_from_physreg")
            assert call["status"] == "UNSUPPORTED" and "frame" in call["reason"]
            assert call["structural"]["gaps"]
            row = rows["fcmp_more_than_one_user_no_fold"]
            assert row["observations"]["physicalWrites"] == ["W1", "S0"]
            assert row["returns"] == ["S0"]
        if name == "select-fcmp":
            row = rows["zero_s64"]
            binding = json.loads(Path(name, f"binding-{row['index']}.json").read_bytes())
            assert row["entry"] == ["D0", "D1", "S0"] and binding["conditions"] == [0, 1, 0]
        assert len(rows) == count
        for row in rows.values():
            assert row["status"] == "PROVED" and row["pairCheck"] == "pass", row
            assert row["scope"] == "Function" and row["theorem"] == "programVerified"
            assert row["direction"] == "new_refines_old"
            assert row["semanticProfile"] == "gmir-to-machine-v1"
            if name == "fold-select" and row["entry"] == ["W0", "W1"]:
                assert "masked FP exceptions" not in row["assumptions"]
    rows = run("conditions-both", 0, "verify", "--mir-checks", source / "fold-select.mir", "--equiv")
    assert len(rows) == 3
    for row in rows.values():
        assert row["basis"] == "two-function-theorems" and row["direction"] == "both"
        assert row["forwardStatus"] == row["reverse"]["status"] == "PROVED"


def check_wrong_condition():
    paths = Path("conditions-old.mir"), Path("conditions-new.mir")
    for selected, path in enumerate(paths):
        text = """--- |
  target triple = "aarch64"
  define void @unordered() { ret void }
  define void @flush() "denormal-fp-math"="preserve-sign" { ret void }
  define void @missing_write() { ret void }
...
"""
        for name in ("unordered", "flush", "missing_write"):
            text += f"""---
name: {name}
legalized: true
regBankSelected: true
selected: {'true' if selected else 'false'}
tracksRegLiveness: true
body: |
  bb.0:
    liveins: $s0
"""
            if selected:
                # AL always selects zero, even for a signaling NaN.
                text += """    %0:fpr32 = COPY $s0
    nofpexcept FCMPSri %0, implicit-def $nzcv, implicit $fpcr
    %2:gpr32 = CSINCWr $wzr, $wzr, 14, implicit $nzcv
"""
            else:
                text += """    %0:fpr(f32) = COPY $s0
    %1:fpr(f32) = G_FCONSTANT float 0.000000e+00
    %2:gpr(i32) = G_FCMP floatpred(uno), %0(f32), %1
"""
            if not selected or name != "missing_write":
                text += "    $w1 = COPY %2\n"
            text += """    $s0 = COPY %0
    RET_ReallyLR implicit $s0
...
"""
        path.write_text(text)
    rows = run("conditions-wrong", 4, "diff", *paths, "--forward")
    row = rows["unordered"]
    assert row["status"] == "REFUTED" and row["basis"] == "function-refutation"
    # The comparison is true only on the old side. $s0 does not change.
    condition, (old, new) = counterexample(row, [32], 2, sides=True)
    assert condition == (1, 0) and old == new, row
    claim = Path("conditions-wrong", row["claim"]).read_text()
    assert "probe" not in claim and "by decide +kernel" in claim
    assert rows["flush"]["status"] == "UNSUPPORTED" and "environment" in rows["flush"]["reason"]
    assert rows["missing_write"]["status"] == "UNSUPPORTED"


if sys.argv[1] == "prove":
    check_wrong_condition()
    check_passes()
else:
    for name, count in {**cases, "conditions-both": 3, "conditions-wrong": 0}.items():
        replay = json.loads(subprocess.check_output([gm, "replay", "--strict", "--evidence", name]))
        assert replay["status"] == "ACCEPTED" and replay["libraryChecks"] == 1
        assert replay["summary"]["proven"] == count
        assert replay["summary"]["refuted"] == (name == "conditions-wrong")
    report = Path("conditions-wrong/report.json")
    original = report.read_bytes()
    changed = json.loads(original)
    # Zero is not a NaN, so it is not a counterexample.
    changed["runs"][0]["functions"]["unordered"]["witness"][0][0] = 0
    try:
        report.write_text(json.dumps(changed, separators=(",", ":")) + "\n")
        result = subprocess.run([gm, "replay", "--strict", "--evidence", "conditions-wrong"],
                                capture_output=True)
        assert result.returncode == 2 and b"claim rejected" in result.stderr, result.stderr
    finally:
        report.write_bytes(original)
